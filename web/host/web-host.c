// Entry point for the browser runtime. `main` runs on a pthread (PROXY_TO_PTHREAD), initializes
// Lean once, and runs Lean's language server on the messages the worker queues. The worker
// starts it before loading the library, so initialization overlaps the download.
// Arguments: the message token, the number of relocation threads, and the number of task threads.
#include <emscripten/emscripten.h>
#include <emscripten/threading.h>
#include <lean/lean.h>
#include <math.h>
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

// The page's messages to the language server, oldest first. `ready` counts them; the server
// sleeps on it while the queue is empty.
struct request {
  struct request *next;
  char *data;
  uint32_t size;
};
static pthread_mutex_t queue_lock = PTHREAD_MUTEX_INITIALIZER;
static struct request *queue_head, *queue_tail;
static _Atomic int32_t ready;

// Called by the worker; `data` must come from malloc.
EMSCRIPTEN_KEEPALIVE void lean_web_post(char *data, uint32_t size) {
  struct request *request = malloc(sizeof *request);
  request->next = NULL;
  request->data = data;
  request->size = size;
  pthread_mutex_lock(&queue_lock);
  if (queue_tail) queue_tail->next = request; else queue_head = request;
  queue_tail = request;
  pthread_mutex_unlock(&queue_lock);
  atomic_fetch_add(&ready, 1);
  emscripten_futex_wake((void *)&ready, 1);
}

// Lean 4.28 IO functions take no world argument in the C ABI.
LEAN_EXPORT lean_obj_res lean_web_next_request(void) {
  while (atomic_load(&ready) == 0) {
    emscripten_futex_wait((void *)&ready, 0, INFINITY);
  }
  atomic_fetch_sub(&ready, 1);
  pthread_mutex_lock(&queue_lock);
  struct request *request = queue_head;
  queue_head = request->next;
  if (!queue_head) queue_tail = NULL;
  pthread_mutex_unlock(&queue_lock);
  lean_object *message = lean_mk_string_from_bytes(request->data, request->size);
  free(request->data);
  free(request);
  return lean_io_result_mk_ok(message);
}

// The worker's message token (see LeanWebServer.marker). Passed as an argument because
// Lean's IO.getEnv reads the calling thread's JS environment, which the worker cannot set.
static const char *token = "";

LEAN_EXPORT lean_obj_res lean_web_token(void) { return lean_io_result_mk_ok(lean_mk_string(token)); }

// Lean 4.28's Emscripten runtime declares these socket primitives but does not define them.
// Checks never open sockets, so each one reports an IO error.
static lean_obj_res lean_web_no_sockets(void) {
  return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string("sockets are not available in the browser")));
}
LEAN_EXPORT lean_obj_res lean_uv_tcp_wait_readable(b_lean_obj_arg socket) { return lean_web_no_sockets(); }
LEAN_EXPORT lean_obj_res lean_uv_tcp_cancel_recv(b_lean_obj_arg socket) { return lean_web_no_sockets(); }
LEAN_EXPORT lean_obj_res lean_uv_tcp_try_accept(b_lean_obj_arg socket) { return lean_web_no_sockets(); }
LEAN_EXPORT lean_obj_res lean_uv_udp_wait_readable(b_lean_obj_arg socket) { return lean_web_no_sockets(); }
LEAN_EXPORT lean_obj_res lean_uv_udp_cancel_recv(b_lean_obj_arg socket) { return lean_web_no_sockets(); }

// `bv_decide` runs the SAT solver CaDiCaL as a separate program, and the browser cannot start
// programs. So CaDiCaL is linked in (cadical-entry.cpp), and a request to start `cadical` runs it
// here, to completion, before the "child" is returned. Lean then reads the solver's answer from
// the child's stdout and waits for its exit code, as it would for a real process. Everything else
// goes to Lean's own functions (renamed in compile-runtime.py), which report that processes are
// not available.
int lean_web_cadical_main(int argc, char **argv);
lean_obj_res lean_web_upstream_process_spawn(lean_obj_arg args);
lean_obj_res lean_web_upstream_process_child_wait(b_lean_obj_arg unit, b_lean_obj_arg child);
lean_obj_res lean_web_upstream_process_child_try_wait(b_lean_obj_arg unit, b_lean_obj_arg child);
lean_obj_res lean_web_upstream_process_child_kill(b_lean_obj_arg unit, b_lean_obj_arg child);
lean_obj_res lean_io_prim_handle_mk(b_lean_obj_arg path, uint8_t mode);

// A finished in-process child: this flag plus its exit code, in place of a process id.
#define SOLVER_CHILD 0x40000000u
// `IO.Process.Stdio` and `IO.FS.Mode` constructors.
enum { STDIO_PIPED = 0 };
enum { MODE_READ = 0, MODE_WRITE = 1 };

static _Atomic uint32_t solver_runs;

static uint32_t child_pid(b_lean_obj_arg child) { return lean_ctor_get_uint32(child, 3 * sizeof(void *)); }

static int is_solver(const char *command) {
  const char *slash = strrchr(command, '/');
  return strcmp(slash ? slash + 1 : command, "cadical") == 0;
}

// A handle on `path`, or `lean_box(0)` (unit) for a stream that is not piped. Sets `*error`.
static lean_object *open_handle(int piped, const char *path, uint8_t mode, lean_object **error) {
  if (!piped || *error) return lean_box(0);
  lean_object *name = lean_mk_string(path);
  lean_object *result = lean_io_prim_handle_mk(name, mode);
  lean_dec_ref(name);
  if (lean_io_result_is_ok(result)) {
    lean_object *handle = lean_io_result_get_value(result);
    lean_inc(handle);
    lean_dec_ref(result);
    return handle;
  }
  *error = result;
  return lean_box(0);
}

LEAN_EXPORT lean_obj_res lean_io_process_spawn(lean_obj_arg args) {
  // SpawnArgs: the stdio configuration, cmd, args, cwd, env, then the inheritEnv and setsid flags.
  if (!is_solver(lean_string_cstr(lean_ctor_get(args, 1)))) return lean_web_upstream_process_spawn(args);
  lean_object *stdio = lean_ctor_get(args, 0);
  lean_object *arguments = lean_ctor_get(args, 2);
  size_t count = lean_array_size(arguments);
  // CaDiCaL writes its answer to this file (`-w`) rather than to the shared stdout.
  char result_path[64];
  snprintf(result_path, sizeof result_path, "/tmp/lean-web-cadical-%u.out", (unsigned)atomic_fetch_add(&solver_runs, 1));
  char **argv = malloc((count + 4) * sizeof(char *));
  argv[0] = strdup("cadical");
  for (size_t i = 0; i < count; i++) argv[i + 1] = strdup(lean_string_cstr(lean_array_get_core(arguments, i)));
  argv[count + 1] = strdup("-w");
  argv[count + 2] = strdup(result_path);
  argv[count + 3] = NULL;
  int code = lean_web_cadical_main((int)count + 3, argv);
  for (size_t i = 0; i < count + 3; i++) free(argv[i]);
  free(argv);

  lean_object *error = NULL;
  lean_object *in = open_handle(lean_ctor_get_uint8(stdio, 0) == STDIO_PIPED, "/dev/null", MODE_WRITE, &error);
  lean_object *out = open_handle(lean_ctor_get_uint8(stdio, 1) == STDIO_PIPED, result_path, MODE_READ, &error);
  lean_object *err = open_handle(lean_ctor_get_uint8(stdio, 2) == STDIO_PIPED, "/dev/null", MODE_READ, &error);
  lean_dec_ref(args);
  // The open handle keeps the file's contents; the name is no longer needed.
  unlink(result_path);
  if (error) {
    lean_dec(in);
    lean_dec(out);
    lean_dec(err);
    return error;
  }
  lean_object *child = lean_alloc_ctor(0, 3, sizeof(uint32_t) + sizeof(uint8_t));
  lean_ctor_set(child, 0, in);
  lean_ctor_set(child, 1, out);
  lean_ctor_set(child, 2, err);
  lean_ctor_set_uint32(child, 3 * sizeof(void *), SOLVER_CHILD | ((uint32_t)code & 0xff));
  lean_ctor_set_uint8(child, 3 * sizeof(void *) + sizeof(uint32_t), 0);
  return lean_io_result_mk_ok(child);
}

LEAN_EXPORT lean_obj_res lean_io_process_child_wait(b_lean_obj_arg unit, b_lean_obj_arg child) {
  uint32_t pid = child_pid(child);
  if (!(pid & SOLVER_CHILD)) return lean_web_upstream_process_child_wait(unit, child);
  return lean_io_result_mk_ok(lean_box_uint32(pid & 0xff));
}

LEAN_EXPORT lean_obj_res lean_io_process_child_try_wait(b_lean_obj_arg unit, b_lean_obj_arg child) {
  uint32_t pid = child_pid(child);
  if (!(pid & SOLVER_CHILD)) return lean_web_upstream_process_child_try_wait(unit, child);
  lean_object *some = lean_alloc_ctor(1, 1, 0);
  lean_ctor_set(some, 0, lean_box_uint32(pid & 0xff));
  return lean_io_result_mk_ok(some);
}

// The solver has already finished.
LEAN_EXPORT lean_obj_res lean_io_process_child_kill(b_lean_obj_arg unit, b_lean_obj_arg child) {
  if (!(child_pid(child) & SOLVER_CHILD)) return lean_web_upstream_process_child_kill(unit, child);
  return lean_io_result_mk_ok(lean_box(0));
}

void lean_web_start_relocation(unsigned threads);
void lean_initialize(void);
lean_object *initialize_LeanWebServer(uint8_t builtin);
lean_object *lean_web_serve(void);
lean_obj_res lean_internal_set_thread_stack_size(size_t size);

int main(int argc, char **argv) {
  if (argc > 1) token = argv[1];
  // Relocate library files on these threads while the worker is still loading them
  // (see lean_web_register_file in library/module.cpp).
  lean_web_start_relocation(argc > 2 ? (unsigned)atoi(argv[2]) : 1);
  lean_initialize();
  lean_set_panic_messages(false);
  lean_object *result = initialize_LeanWebServer(1);
  lean_set_panic_messages(true);
  lean_io_mark_end_initialization();
  if (lean_io_result_is_ok(result)) {
    lean_dec_ref(result);
    // Lean checks proofs on threads it starts, so they need the stack a deep proof takes. The
    // server starts many threads, and each gets this much of the 4 GB a page's Lean can use.
    lean_internal_set_thread_stack_size(16u << 20);
    lean_init_task_manager_using(argc > 3 ? (unsigned)atoi(argv[3]) : 2);
    result = lean_web_serve();
  }
  if (!lean_io_result_is_ok(result)) {
    lean_io_result_show_error(result);
    lean_dec_ref(result);
    return 1;
  }
  lean_dec_ref(result);
  return 0;
}
