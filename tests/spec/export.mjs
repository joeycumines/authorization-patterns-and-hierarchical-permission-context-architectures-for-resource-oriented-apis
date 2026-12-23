import { writeFile } from 'node:fs/promises';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { chromium } from 'playwright';

const [indexPath, outputPath] = process.argv.slice(2).map((file) => path.resolve(file));
const browser = await chromium.launch({ headless: true });
try {
  const page = await browser.newPage();
  await page.goto(pathToFileURL(indexPath).href, { waitUntil: 'load' });
  await page.click('#run');
  await page.waitForFunction(() => document.getElementById('results')?.textContent.trim());
  await writeFile(outputPath, await page.evaluate(() => window.AuthzMarkdown.serialize('all')));
} finally {
  await browser.close();
}
