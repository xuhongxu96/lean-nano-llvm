// Writes the page's examples: the repository's refinement tests, as the page's inputs
// (scripts/repo-cases.ts). `npm run build` and `npm run dev` run this first, so the examples are
// the tests of this checkout. `npm test` checks with Lean that each of them is certified.
import { writeFileSync } from 'node:fs'
import { repoCases } from './repo-cases.ts'
import type { Example } from '../src/Examples.tsx'

const examples = repoCases().cases.map(({ name, mode, input, text, pair, proof }): Example => {
  const [, file, line, theorem] = /^Tests\/(.*)\.lean:(\d+)(?: (.*))?$/.exec(name)!
  // The list shows a test by its name, so each one has to have one.
  if (!theorem) throw new Error(`Tests/${file}.lean:${line}: name this test (\`theorem some_name\`, not \`example\`)`)
  return { file, title: theorem, mode, input, text, source: pair.source, target: pair.target, proof }
})
writeFileSync(new URL('../src/examples.generated.json', import.meta.url), JSON.stringify(examples))
console.log(`${examples.length} examples from the repository's tests`)
