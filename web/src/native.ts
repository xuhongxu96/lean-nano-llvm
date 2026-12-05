import type { CompileResult } from './protocol'

// The helper in scripts/lean-helper.ts. `?helper=http://127.0.0.1:PORT` picks another port.
export const helperUrl = new URLSearchParams(location.search).get('helper') ?? 'http://127.0.0.1:8737'

const TIMEOUT = 310_000

/** Checks files with native Lean through the local helper. */
export class NativeLean {
  private abort: AbortController | null = null

  async compile(code: string): Promise<CompileResult> {
    if (this.abort) throw new Error('Lean is already running.')
    const abort = new AbortController()
    this.abort = abort
    const timer = setTimeout(() => abort.abort(new Error('Native Lean timed out after five minutes.')), TIMEOUT)
    try {
      let response: Response
      try {
        response = await fetch(new URL('/check', helperUrl), {
          method: 'POST', body: code, headers: { 'Content-Type': 'text/plain' }, signal: abort.signal,
        })
      } catch (error) {
        if (abort.signal.aborted) throw abort.signal.reason
        throw new Error(`Could not reach the native Lean helper at ${helperUrl}.\n` +
          'Start it from the web folder with: npm run lean-helper', { cause: error })
      }
      const body = await response.json() as Partial<CompileResult> & { error?: string }
      if (!response.ok || !Array.isArray(body.lines)) throw new Error(body.error ?? `Native Lean helper: HTTP ${response.status}`)
      return { lines: body.lines, exitCode: body.exitCode ?? 1 }
    } finally {
      clearTimeout(timer)
      if (this.abort === abort) this.abort = null
    }
  }

  stop() {
    this.abort?.abort(new Error('Check cancelled.'))
    this.abort = null
  }
}
