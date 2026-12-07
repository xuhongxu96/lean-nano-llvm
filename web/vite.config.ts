import { readFileSync } from 'node:fs'
import { defineConfig } from 'vite'

// "leanprover/lean4:v4.28.0" gives "4.28.0": the version the browser's Lean server reports.
const leanVersion = readFileSync(new URL('../lean-toolchain', import.meta.url), 'utf8').trim().replace(/^.*:v?/, '')

const headers = {
  'Cross-Origin-Opener-Policy': 'same-origin',
  'Cross-Origin-Embedder-Policy': 'require-corp',
}

export default defineConfig({
  base: './',
  define: { __LEAN_VERSION__: JSON.stringify(leanVersion) },
  server: { headers },
  preview: { headers },
  // infoview.html is the frame of Lean's infoview (src/infoview/frame.ts).
  build: { rollupOptions: { input: ['index.html', 'infoview.html'] } },
})
