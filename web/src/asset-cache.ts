// Keep the Lean WASM assets in Cache Storage, so later visits skip the download.
// Each build lives under a folder named by a hash of its content (see scripts/pack-wasm.py), so a
// cached file never goes stale: a new build has new URLs. Only manifest.json is checked with the
// server each time, and it names the current build.

const prefix = 'lean-wasm-'

/** The cache for one asset version. */
export const cacheName = (version: string) => prefix + version

async function open(name: string) {
  try {
    return await caches.open(name)
  } catch {
    return undefined // no Cache Storage, for example outside a secure context
  }
}

/**
 * Fetch `url` from the cache, or from the network. `save()` stores a copy of a downloaded file and
 * settles once it is stored; call it after loading. Writing while loading made Firefox load Lean
 * several times slower, because it streams the copy from the loading thread.
 */
export async function cachedFetch(url: string, name: string) {
  const cache = await open(name)
  const hit = await cache?.match(url)
  if (hit) return { response: hit, save: () => Promise.resolve() }
  const response = await fetch(url)
  if (!response.ok || !response.body || !cache) return { response, save: () => Promise.resolve() }
  const [mine, copy] = response.body.tee()
  // Keep only the content type: the body is already decoded.
  const headers = { 'Content-Type': response.headers.get('Content-Type') ?? 'application/octet-stream' }
  const blob = new Response(copy).blob()
  blob.catch(() => {})
  return {
    response: new Response(mine, { status: response.status, statusText: response.statusText, headers }),
    // A failure, such as a full disk, only means the next visit downloads the file again.
    save: () => blob.then((body) => cache.put(url, new Response(body, { headers }))).catch(() => {}),
  }
}

/** Forget a cached file, for example one that turned out to be damaged. */
export async function forget(url: string, name: string) {
  await (await open(name))?.delete(url).catch(() => false)
}

/** Delete the caches of other asset versions. */
export async function dropOtherVersions(name: string) {
  try {
    for (const key of await caches.keys()) {
      if (key.startsWith(prefix) && key !== name) await caches.delete(key)
    }
  } catch {
    // no Cache Storage
  }
}
