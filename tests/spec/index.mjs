import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { chromium } from 'playwright';

const indexPath = path.resolve(process.argv[2] ?? path.join(import.meta.dirname, '../../index.html'));
const browser = await chromium.launch({ headless: true });
let failed = false;
const pageErrors = [];
try {
  const page = await browser.newPage();
  page.on('pageerror', (error) => pageErrors.push(error.message));
  await page.goto(pathToFileURL(indexPath).href, { waitUntil: 'load' });
  await page.waitForSelector('#run', { state: 'visible' });
  await page.click('#run');
  await page.waitForFunction(() => {
    const results = document.getElementById('results');
    return Boolean(results && results.textContent.trim().length > 0);
  });
  const text = await page.locator('#results').textContent();
  const lines = text.split('\n').map((line) => line.trim()).filter(Boolean);
  const failures = lines.filter((line) => !line.startsWith('PASS  '));
  if (lines.length === 0) {
    console.error('No regression check results were produced.');
    failed = true;
  }
  for (const line of failures) {
    console.error(line);
  }
  for (const error of pageErrors) {
    console.error(`page error: ${error}`);
  }
  if (failures.length > 0 || pageErrors.length > 0) {
    failed = true;
  } else {
    console.log(`spec regression checks passed: ${lines.length} checks`);
  }
} finally {
  await browser.close();
}
if (failed) {
  process.exitCode = 1;
}
