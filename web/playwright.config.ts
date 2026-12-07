import { defineConfig, devices } from '@playwright/test'

const port = 4173
const baseURL = `http://localhost:${port}/lean-nano-llvm/`

export default defineConfig({
  testDir: './test',
  testMatch: '**/*.spec.ts',
  timeout: 60_000,
  use: { baseURL },
  // CI's machines are slow, and run two pages side by side.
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
