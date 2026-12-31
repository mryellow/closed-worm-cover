// Writes ../images/sharper-search.webp, a short loop of index.html for the README, and a still of its end.
// Needs playwright with Chromium, and python3 with Pillow:  NODE_PATH=<node_modules with playwright> node capture.cjs
const {chromium} = require('playwright'), fs = require('fs'), os = require('os'), path = require('path'), {execFileSync} = require('child_process');
const FPS = 12.5, W = 880, H = 500, OUT = path.join(__dirname, '../images'), dir = fs.mkdtempSync(path.join(os.tmpdir(), 'loop-'));
const parts = [ // step, from and to (as parts of the step), seconds, seconds held at the end, title
  [0, .30, .62, 3.2, 0, 'Each place of the square gives an area'],
  [2, .02, .94, 4.8, .8, 'Fixed slopes: tiny boxes in the valley'],
  [5, .20, .86, 4.0, .9, 'Sharper: average two floors that fail'],
  [6, .02, .92, 3.6, .8, 'The same ground, with the sharper floor'],
  [7, .20, .60, 3.2, .4, '41 boxes in place of 871']];
const shots = parts.flatMap(([s, a, b, t, hold, title]) => { const n = Math.round(t * FPS), k = Math.round(hold * FPS);
  return Array.from({length: n + k}, (_, i) => [s, a + (b - a) * Math.min(1, i / (n - 1)), title]); });
(async () => {
  const browser = await chromium.launch({executablePath: process.env.CHROME || undefined, args: ['--use-gl=angle', '--use-angle=swiftshader', '--enable-unsafe-swiftshader']});
  let next = 0;
  await Promise.all([0, 1, 2, 3].map(async () => {
    const p = await browser.newPage({viewport: {width: W, height: H}}); p.on('pageerror', e => { throw e; });
    await p.goto('file://' + path.join(__dirname, 'index.html')); await p.waitForFunction('window.check && check.go'); await p.evaluate('document.fonts.ready');
    await p.addStyleTag({content: '#panel{display:none!important}h1{font-size:28px!important}header{max-width:64%!important;left:0!important;top:0!important;padding:16px 20px 12px 26px;background:#0f343b;border-radius:0 0 8px 0}#read{font-size:19px!important}.tag{font-size:17px!important}#inset{width:215px!important}'});
    await p.waitForTimeout(300);
    while (next < shots.length) { const i = next++, [s, f, title] = shots[i];
      await p.evaluate(([s, f, title]) => { document.querySelector('h1').textContent = title; check.go(check.start[s] + check.len[s] * f); }, [s, f, title]);
      await p.screenshot({path: path.join(dir, String(i).padStart(4, '0') + '.png')}); }
  }));
  await browser.close();
  console.log(execFileSync('python3', ['-c', `
import sys,glob
from PIL import Image
d,out,ms,want=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4])
f=[Image.open(x).convert('RGB') for x in sorted(glob.glob(d+'/*.png'))]
assert len(f)==want,(len(f),want)
f[0].save(out+'/sharper-search.webp',save_all=True,append_images=f[1:],duration=ms,loop=0,quality=72,method=4)
f[-1].save(out+'/sharper-search-still.webp',quality=85,method=6)
r=Image.open(out+'/sharper-search.webp'); print(r.size,'frames',want,'kept',r.n_frames,'loop',r.info.get('loop'))
`, dir, OUT, String(1000 / FPS), String(shots.length)]).toString().trim(), 'seconds', shots.length / FPS);
  fs.rmSync(dir, {recursive: true});
})().catch(e => { console.error(e); process.exit(1); });
