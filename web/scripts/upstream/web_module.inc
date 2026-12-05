// Included by src/library/module.cpp in the browser build (see web/scripts/prepare-upstream.py).
// The browser worker decompresses library files straight into WASM memory and registers them
// here (see web/src/lean-worker.ts), so imports skip the virtual filesystem and a second copy.
// Each module's parts are laid out at their saved base-address offsets, as Lean's own non-mmap
// reader does, so every part of a module moves by the same offset and can be relocated on its
// own. Relocation threads process files as they arrive; an import relocates any file they have
// not reached. Relocation rewrites the data in place, so each file is read exactly once.
namespace {
struct web_file {
    enum class state { queued, running, done, invalid };
    char * m_data;
    size_t m_size;
    state m_state = state::queued;
    object * m_module = nullptr;
    compacted_region * m_region = nullptr;
};
std::mutex * g_web_mutex = new std::mutex();
std::condition_variable * g_web_changed = new std::condition_variable();
std::unordered_map<std::string, web_file *> * g_web_files = new std::unordered_map<std::string, web_file *>();
std::deque<web_file *> * g_web_queue = new std::deque<web_file *>();
std::unordered_set<std::string> * g_web_dirs = new std::unordered_set<std::string>();
bool g_web_closed = false;
// The worker registers every file under this directory, so the registry answers lookups there.
char const g_web_root[] = "/lib/lean";

// Search paths can join to `//lib/lean/...`, so compare paths with repeated slashes collapsed.
std::string web_file_key(std::string path) {
    path.erase(std::unique(path.begin(), path.end(), [](char a, char b) { return a == '/' && b == '/'; }), path.end());
    return path;
}

olean_header const * web_file_header(web_file const & file) {
    olean_header default_header = {};
    olean_header const * header = reinterpret_cast<olean_header const *>(file.m_data);
    if (file.m_size < sizeof(olean_header) ||
        memcmp(header->marker, default_header.marker, sizeof(header->marker)) != 0 ||
        header->version != default_header.version || header->flags != default_header.flags
#ifdef LEAN_CHECK_OLEAN_VERSION
        || strncmp(header->githash, LEAN_GITHASH, sizeof(header->githash)) != 0
#endif
    )
        return nullptr;
    return header;
}

// Called with the file in the `running` state, without holding the lock.
void relocate_web_file(web_file & file) {
    olean_header const * header = web_file_header(file);
    if (header) {
        file.m_region = new compacted_region(file.m_size - sizeof(olean_header), file.m_data + sizeof(olean_header),
            reinterpret_cast<char *>(header->base_addr) + sizeof(olean_header), false, []() {});
        file.m_module = file.m_region->read();
    }
    std::lock_guard<std::mutex> lock(*g_web_mutex);
    file.m_state = header ? web_file::state::done : web_file::state::invalid;
    g_web_changed->notify_all();
}

void web_relocation_worker() {
    std::unique_lock<std::mutex> lock(*g_web_mutex);
    while (true) {
        g_web_changed->wait(lock, [] { return !g_web_queue->empty() || g_web_closed; });
        if (g_web_queue->empty())
            return;
        web_file * file = g_web_queue->front();
        g_web_queue->pop_front();
        if (file->m_state != web_file::state::queued)
            continue;
        file->m_state = web_file::state::running;
        lock.unlock();
        relocate_web_file(*file);
        lock.lock();
    }
}
}

extern "C" LEAN_EXPORT void lean_web_register_file(char const * path, char * data, size_t size) {
    std::lock_guard<std::mutex> lock(*g_web_mutex);
    web_file * file = new web_file{data, size};
    std::string key = web_file_key(path);
    for (size_t slash = key.rfind('/'); slash != std::string::npos && slash > 0; slash = key.rfind('/', slash - 1)) {
        if (!g_web_dirs->insert(key.substr(0, slash)).second)
            break;
    }
    (*g_web_files)[key] = file;
    g_web_queue->push_back(file);
    g_web_changed->notify_one();
}

/** Start threads that relocate registered files in the background. */
extern "C" LEAN_EXPORT void lean_web_start_relocation(unsigned threads) {
    for (unsigned i = 0; i < threads; i++)
        std::thread(web_relocation_worker).detach();
}

/** All files are registered; idle relocation threads exit. */
extern "C" LEAN_EXPORT void lean_web_files_complete() {
    std::lock_guard<std::mutex> lock(*g_web_mutex);
    g_web_closed = true;
    g_web_changed->notify_all();
}

/** Answer `stat` for the registered library without the proxied filesystem.
    Returns 1 with `st` filled in, 0 if the path does not exist, and -1 outside the library. */
extern "C" LEAN_EXPORT int lean_web_stat(char const * path, struct stat * st) {
    std::string key = web_file_key(path);
    if (key.size() > 1 && key.back() == '/')
        key.pop_back();
    if (key.compare(0, sizeof(g_web_root) - 1, g_web_root) != 0 ||
        (key.size() > sizeof(g_web_root) - 1 && key[sizeof(g_web_root) - 1] != '/'))
        return -1;
    std::lock_guard<std::mutex> lock(*g_web_mutex);
    if (!g_web_closed)
        return -1;
    memset(st, 0, sizeof(*st));
    st->st_nlink = 1;
    auto it = g_web_files->find(key);
    if (it != g_web_files->end()) {
        st->st_mode = S_IFREG | 0444;
        st->st_size = it->second->m_size;
        return 1;
    }
    if (key == g_web_root || g_web_dirs->count(key)) {
        st->st_mode = S_IFDIR | 0555;
        return 1;
    }
    return 0;
}

static optional<object *> read_web_module_data_parts(array_ref<string_ref> const & fnames) {
    std::vector<web_file *> files;
    {
        std::lock_guard<std::mutex> lock(*g_web_mutex);
        for (auto const & fname : fnames) {
            auto it = g_web_files->find(web_file_key(fname.to_std_string()));
            if (it == g_web_files->end())
                return optional<object *>();
            files.push_back(it->second);
        }
    }
    if (files.empty())
        return optional<object *>();
    for (web_file * file : files) {
        std::unique_lock<std::mutex> lock(*g_web_mutex);
        if (file->m_state == web_file::state::queued) {
            file->m_state = web_file::state::running;
            lock.unlock();
            relocate_web_file(*file);
            lock.lock();
        }
        g_web_changed->wait(lock, [&] { return file->m_state == web_file::state::done || file->m_state == web_file::state::invalid; });
        if (file->m_state == web_file::state::invalid)
            return optional<object *>(io_result_mk_error((sstream() << "failed to read file '" << fnames[0].data() << "', invalid header").str()));
    }
    // Pointers may cross parts, so every part must have moved by the same offset.
    char * first_base = reinterpret_cast<char *>(web_file_header(*files[0])->base_addr);
    for (web_file * file : files) {
        char * base = reinterpret_cast<char *>(web_file_header(*file)->base_addr);
        if (base - first_base != file->m_data - files[0]->m_data)
            return optional<object *>(io_result_mk_error((sstream() << "failed to read file '" << fnames[0].data() << "', inconsistent layout").str()));
    }
    std::vector<object_ref> res;
    for (web_file * file : files) {
        object * mod_region = alloc_cnstr(0, 2, 0);
        cnstr_set(mod_region, 0, file->m_module);
        cnstr_set(mod_region, 1, box_size_t(reinterpret_cast<size_t>(file->m_region)));
        res.push_back(object_ref(mod_region));
    }
    return optional<object *>(io_result_mk_ok(to_array(res)));
}
