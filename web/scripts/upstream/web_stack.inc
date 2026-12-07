// More stack for deep recursion in a browser. (prepare-upstream.py includes this in apply.cpp.)
//
// A browser runs each of Lean's threads in a worker whose stack it fixes: Chromium's holds about
// 2,600 nested calls of Lean's code, a third of what the 8 MB of a native thread hold. A proof
// that recurses deeper (a `simp` on a deeply nested term, a `decide` that unfolds a recursion)
// overflows it, and Lean cannot ask for more, or even measure what is left.
//
// So the recursion can continue on another thread when it is deep. Deep recursion in Lean's
// code passes through closure applications (`lean_apply_N`): one in 26 nested calls in `simp`,
// one in 3 in code that is mostly monadic. Each application counts itself; one that is
// LEAN_WEB_APPLY_SEGMENT applications deep hands its call to a helper, a thread with a stack of
// its own, and waits for the result. The helper takes over what Lean keeps for each thread: the
// heartbeats, the cancel token, the task it runs for, the standard streams, the interpreter.
//
// The helpers are shared: a call takes one that is free, or starts one, and frees it at its
// end. So they are as many as the deepest recursion was segments deep (18 in this project's
// tests). A loop at the depth of a segment hands over every one of its calls, so a helper looks
// for its next call for a moment before it sleeps, and its caller for the result: waking a
// thread that sleeps takes a browser long.
//
// This is off until lean_web_deep_stack turns it on: proofs took one and a half times as long
// with it. The page turns it on in a new runtime after a stack overflow (src/lsp/client.ts).
//
// (The JavaScript engine can count the calls on the stack, through the stack trace of an
// `Error`. That took 1.4 ms for 800 calls: too slow to place the segments by.)

// Applications nested in one thread before the next one continues on a helper: at most 1,250
// calls. Chromium's stack overflowed at 2,470 calls or more; the rest is for recursion that
// passes through no application.
#define LEAN_WEB_APPLY_SEGMENT 48

// The depth at which applications hand over: none while the deeper stack is off.
static unsigned g_web_apply_segment = UINT_MAX;

/* Called before `main`, by the page's worker. */
extern "C" LEAN_EXPORT void lean_web_deep_stack(int on) {
    g_web_apply_segment = on ? LEAN_WEB_APPLY_SEGMENT : UINT_MAX;
}

extern "C" obj * lean_get_stdin();
extern "C" obj * lean_get_stdout();
extern "C" obj * lean_get_stderr();
extern "C" obj * lean_get_set_stdin(obj * h);
extern "C" obj * lean_get_set_stdout(obj * h);
extern "C" obj * lean_get_set_stderr(obj * h);
extern "C" obj * lean_apply_n(obj *, unsigned, obj **);
// What other files keep for each thread (prepare-upstream.py adds these to them).
size_t web_get_heartbeat();
lean_object * web_get_cancel_tk();
void * web_get_current_task();
void web_set_current_task(void * task);
void web_set_next_thread_stack_size(size_t size);

// A value that code outside the runtime keeps for each thread, as its getter and setter: the
// interpreter's state, which is costly to make for each call. (prepare-upstream.py registers it.)
struct web_thread_value { void * (*m_get)(); void (*m_set)(void *); };
static web_thread_value g_web_thread_values[4];
static unsigned g_web_num_thread_values = 0;
LEAN_EXPORT void web_register_thread_value(void * (*get)(), void (*set)(void *)) {
    g_web_thread_values[g_web_num_thread_values++] = { get, set };
}

LEAN_THREAD_VALUE(unsigned, g_web_apply_depth, 0);

struct web_apply_depth {
    web_apply_depth() { g_web_apply_depth++; }
    ~web_apply_depth() { g_web_apply_depth--; }
};

// The linear-memory stack of a helper. A segment needs little of it: the calls themselves are
// on the browser's stack.
#define LEAN_WEB_HELPER_STACK (2u << 20)
// How often a helper looks for its next call, and a caller for the result, before it sleeps:
// a millisecond or two.
#define LEAN_WEB_HELPER_SPINS 1000000
#define LEAN_WEB_CALLER_SPINS 2000000

class web_stack_helper {
    enum state { idle, work, done };
    std::mutex m_mutex;
    std::condition_variable m_changed;
    std::atomic<int> m_state{idle};
    std::unique_ptr<lthread> m_thread;
    // the call, and what the caller's thread keeps
    obj * m_f; unsigned m_n; obj ** m_as;
    obj * m_result; std::exception_ptr m_error;
    size_t m_heartbeat; size_t m_max_heartbeat; uint64_t m_heartbeats;
    lean_object * m_cancel_tk; void * m_task; obj * m_streams[3]; void * m_values[4];

    void set(int value) {
        { std::lock_guard<std::mutex> lock(m_mutex); m_state = value; }
        m_changed.notify_all();
    }

    // Waits until the state is not `value`: looks `spins` times, then sleeps.
    int wait_while(int value, unsigned spins) {
        for (unsigned i = 0; i < spins; i++)
            if (m_state.load(std::memory_order_acquire) != value) return m_state;
        std::unique_lock<std::mutex> lock(m_mutex);
        m_changed.wait(lock, [&]() { return m_state != value; });
        return m_state;
    }

    void call() {
        m_result = nullptr;
        m_error = nullptr;
        try {
            scope_max_heartbeat with_max_heartbeat(m_max_heartbeat);
            scope_heartbeat with_heartbeat(m_heartbeat);
            scope_cancel_tk with_cancel_tk(m_cancel_tk);
            set_heartbeats(m_heartbeats);
            web_set_current_task(m_task);
            // The streams are the caller's objects, lent while it waits.
            obj * own[3] = { lean_get_set_stdin(m_streams[0]), lean_get_set_stdout(m_streams[1]),
                             lean_get_set_stderr(m_streams[2]) };
            void * own_values[4];
            for (unsigned i = 0; i < g_web_num_thread_values; i++) {
                own_values[i] = g_web_thread_values[i].m_get();
                g_web_thread_values[i].m_set(m_values[i]);
            }
            try {
                m_result = lean_apply_n(m_f, m_n, m_as);
            } catch (...) {
                m_error = std::current_exception();
            }
            for (unsigned i = 0; i < g_web_num_thread_values; i++)
                g_web_thread_values[i].m_set(own_values[i]);
            m_streams[0] = lean_get_set_stdin(own[0]);
            m_streams[1] = lean_get_set_stdout(own[1]);
            m_streams[2] = lean_get_set_stderr(own[2]);
            m_heartbeats = get_num_heartbeats();
        } catch (...) {
            m_error = std::current_exception();
        }
        web_set_current_task(nullptr);
    }

public:
    web_stack_helper() {
        web_set_next_thread_stack_size(LEAN_WEB_HELPER_STACK);
        m_thread.reset(new lthread([this]() {
            while (true) {
                if (wait_while(idle, LEAN_WEB_HELPER_SPINS) == work) {
                    call();
                    set(done);
                    wait_while(done, LEAN_WEB_HELPER_SPINS);
                }
            }
        }));
        web_set_next_thread_stack_size(0);
    }

    obj * apply(obj * f, unsigned n, obj ** as) {
        m_f = f; m_n = n; m_as = as;
        m_heartbeat = web_get_heartbeat();
        m_max_heartbeat = get_max_heartbeat();
        m_heartbeats = get_num_heartbeats();
        m_cancel_tk = web_get_cancel_tk();
        m_task = web_get_current_task();
        for (unsigned i = 0; i < g_web_num_thread_values; i++) m_values[i] = g_web_thread_values[i].m_get();
        m_streams[0] = lean_get_stdin(); m_streams[1] = lean_get_stdout(); m_streams[2] = lean_get_stderr();
        set(work);
        wait_while(work, LEAN_WEB_CALLER_SPINS);
        set(idle);
        for (obj * stream : m_streams) lean_dec(stream);
        set_heartbeats(m_heartbeats);
        return m_result;
    }

    std::exception_ptr const & error() const { return m_error; }
};

// The helpers that are free. They live as long as the program.
static std::mutex g_web_helpers_mutex;
static std::vector<web_stack_helper *> g_web_helpers;

static obj * web_apply_on_new_stack(obj * f, unsigned n, obj ** as) {
    web_stack_helper * helper = nullptr;
    {
        std::lock_guard<std::mutex> lock(g_web_helpers_mutex);
        if (!g_web_helpers.empty()) {
            helper = g_web_helpers.back();
            g_web_helpers.pop_back();
        }
    }
    if (!helper) helper = new web_stack_helper();
    obj * result = helper->apply(f, n, as);
    std::exception_ptr error = helper->error();
    {
        std::lock_guard<std::mutex> lock(g_web_helpers_mutex);
        g_web_helpers.push_back(helper);
    }
    if (error) std::rethrow_exception(error);
    return result;
}

#define LEAN_WEB_DEEP_APPLY(n, ...)                                     \
    if (LEAN_UNLIKELY(g_web_apply_depth >= g_web_apply_segment)) {      \
        obj * as[] = { __VA_ARGS__ };                                   \
        return web_apply_on_new_stack(f, n, as);                        \
    }                                                                   \
    web_apply_depth web_depth;
