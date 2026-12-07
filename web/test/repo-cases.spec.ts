import { mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { expect, test } from '@playwright/test'
import { LinkCodec, type CorpusEntry } from '../src/share/codec.ts'
import { toShared } from '../src/share/inputs.ts'
import { repoCases } from '../scripts/repo-cases.ts'

// Every refinement test of the repository that the page can state (see repo-cases.ts), checked by
// Lean in the browser. Each case is opened as a share link, as a user would open it, and run.
// Slow (minutes), so it runs only when asked: LEAN_WASM_CASES=1, after building the runtime.
// LEAN_WASM_CASES=<text> runs only the cases whose names contain the text.
// A case takes Lean about two seconds, so the cases are dealt to LEAN_WASM_SHARDS pages (4 unless
// set) that run side by side, each with a Lean of its own. Each one takes up to 4 GB of memory.
const filter = process.env.LEAN_WASM_CASES
const shards = Math.max(1, Number(process.env.LEAN_WASM_SHARDS) || 4)
test.describe.configure({ mode: 'parallel' })

for (let shard = 0; shard < shards; shard++) test(`proves and disproves the repository's tests in the browser runtime (part ${shard + 1} of ${shards})`, async ({ page }, info) => {
  test.skip(!filter, 'Set LEAN_WASM_CASES=1 after building the browser runtime.')
  const cases = repoCases().cases.filter(({ name }) => filter === '1' || name.includes(filter!))
    .filter((_, index) => index % shards === shard)
  test.setTimeout(120_000 + cases.length * 60_000)
  const corpus = JSON.parse(readFileSync(new URL('../src/share/corpus-v1.json', import.meta.url), 'utf8')) as CorpusEntry[]
  const codec = new LinkCodec(corpus)
  const pane = page.getByRole('region', { name: 'Lean Infoview' })
  const verdict = pane.locator('.verdict').getByText(/^(Proved|Disproved|Unresolved|Input error|Select functions)$/)
  const report: { name: string; expected: string; verdict: string; seconds: number; notes: string }[] = []

  for (const [index, { name, mode, input, text, pair, proof }] of cases.entries()) {
    const hash = '#2' + codec.encode(toShared({ mode, input, text, proof, source: pair.source, target: pair.target }))
    if (index === 0) {
      // Live checks would start on their own; each case is run once, with Run.
      await page.addInitScript(() => localStorage.setItem('live', 'off'))
      await page.goto('./' + hash)
      // The page's code loads first, which takes a slow machine a while with pages side by side.
      await expect(page.getByLabel('Proof mode')).toHaveValue(mode, { timeout: 60_000 })
    } else {
      await page.evaluate((next) => { location.hash = next }, hash)
      // Opening the link makes the result of the case before out of date.
      await expect(verdict).toBeHidden()
    }
    const started = Date.now()
    await page.getByRole('button', { name: 'Run', exact: true }).click()
    await expect(verdict).toBeVisible({ timeout: 320_000 })
    report.push({
      name, expected: mode === 'prove' ? 'Proved' : 'Disproved', verdict: await verdict.innerText(),
      seconds: (Date.now() - started) / 1000, notes: (await pane.locator('.notes').allInnerTexts()).join(' ').replace(/\s+/g, ' ').slice(0, 400),
    })
  }

  mkdirSync(info.outputDir, { recursive: true })
  writeFileSync(info.outputPath('repo-cases.json'), JSON.stringify(report, null, 1))
  await info.attach('repo-cases.json', { path: info.outputPath('repo-cases.json') })
  const failed = report.filter((result) => result.verdict !== result.expected)
  console.log(`${report.length - failed.length} of ${report.length} cases as expected (${info.project.name}, part ${shard + 1})`)
  expect(failed.map(({ name, verdict: got, notes }) => `${name}: ${got}: ${notes}`)).toEqual([])
})
