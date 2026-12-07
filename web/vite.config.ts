import { fileURLToPath } from 'node:url'
import { readFileSync } from 'node:fs'
import { defineConfig } from 'vite'

// "leanprover/lean4:v4.28.0" gives "4.28.0": the version the browser's Lean server reports.
const leanVersion = readFileSync(new URL('../lean-toolchain', import.meta.url), 'utf8').trim().replace(/^.*:v?/, '')

const headers = {
  'Cross-Origin-Opener-Policy': 'same-origin',
  'Cross-Origin-Embedder-Policy': 'require-corp',
}

// The infoview's style sheet has a rule for Internet Explorer 7, `.cf { *zoom: 1; }`, which is
// not CSS: the build warned about it. Drop that declaration, and keep the warning for our own CSS.
const infoviewCss = {
  name: 'infoview-css',
  enforce: 'pre' as const,
  transform(code: string, id: string) {
    if (!id.split('?')[0].endsWith('@leanprover/infoview/dist/index.css')) return null
    return { code: code.replace(/\*zoom:\s*1;?/g, ''), map: null }
  },
}

export default defineConfig({
  plugins: [infoviewCss],
  base: './',
  // The infoview's package names a development build of its loader, which it does not ship. So
  // `npm run dev` could not resolve it. Its production build is the only one there is.
  resolve: { alias: { '@leanprover/infoview/loader': fileURLToPath(new URL('node_modules/@leanprover/infoview/dist/loader.production.min.js', import.meta.url)) } },
  define: { __LEAN_VERSION__: JSON.stringify(leanVersion) },
  server: { headers },
  preview: { headers },
  // infoview.html is the frame of Lean's infoview (src/infoview/frame.ts).
  build: { rollupOptions: { input: ['index.html', 'infoview.html'] } },
})
