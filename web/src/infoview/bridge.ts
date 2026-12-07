// Messages between the page and the infoview's frame (see frame.ts and Infoview.tsx).
// The infoview is the one VS Code shows. There it runs in a webview and talks to the editor
// through two interfaces of asynchronous methods: it calls `EditorApi`, and the editor calls
// `InfoviewApi`. Here the frame and the page do the same with `postMessage`.

export type FrameMessage =
  /** The infoview is rendered and takes calls. */
  | { kind: 'ready' }
  /** A call of an `EditorApi` method; answered with `result` and the same `id`. */
  | { kind: 'call'; id: number; method: string; args: unknown[] }

export type PageMessage =
  | { kind: 'result'; id: number; value?: unknown; error?: { message: string; code?: unknown; data?: unknown } }
  /** A call of an `InfoviewApi` method. Its result is not used. */
  | { kind: 'api'; method: string; args: unknown[] }
  | { kind: 'theme'; dark: boolean }
