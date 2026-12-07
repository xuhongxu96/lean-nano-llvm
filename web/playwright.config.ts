import { defineConfig, devices } from '@playwright/test'

const port = 4173
const baseURL = `http://localhost:${port}/lean-nano-llvm/`

export default defineConfig({
  testDir: './test',
  testMatch: '**/*.spec.ts',
  timeout: 60_000,
  use: { baseURL, trace: 'on-first-retry' },
  // CI's machines are slow, and run two pages side by side.
  // CI's machine sometimes stalls for minutes. A test that passes on a second try is reported as
  // flaky, with a trace of the first try in the report.
  retries: process.env.CI ? 1 : 0,
  expect: { timeout: process.env.CI ? 20_000 : 5_000 },
  // In CI, a failure also shows as an annotation on the run.
  reporter: process.env.CI ? [['list'], ['github']] : 'list',
  // Browsers differ in how they run workers, for example their stack sizes, so test both engines.
  projects: [
    {
      name: 'chromium',
      use: {
        ...devices['Desktop Chrome'],
        launchOptions: process.env.CHROMIUM_EXECUTABLE ? { executablePath: process.env.CHROMIUM_EXECUTABLE } : {},
      },
    },
    { name: 'firefox', use: { ...devices['Desktop Firefox'] } },
  ],
  webServer: {
    command: `npm run preview -- --host localhost --port ${port} --strictPort --base /lean-nano-llvm/`,
    url: baseURL,
    reuseExistingServer: !process.env.CI,
  },
})
