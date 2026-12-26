const {chromium}=require('playwright');
(async()=>{
const browser=await chromium.launch({executablePath:process.env.PEANLIB_BROWSER||undefined,headless:true,args:['--no-sandbox','--disable-dev-shm-usage']});
const base=process.env.PEANLIB_SITE_URL||'http://127.0.0.1:8791/docs/';
const page=await browser.newPage({viewport:{width:1440,height:1000},deviceScaleFactor:1});
const errors=[];page.on('pageerror',e=>errors.push(String(e)));page.on('response',r=>{if(r.status()>=400) console.log('HTTP',r.status(),r.url());});
await page.goto(base+'index.html'); await page.waitForTimeout(1500);
console.log('headline',await page.locator('#floor').innerText(),'goal',await page.locator('#goalTargetLabel').innerText(),await page.locator('#goalMeter').getAttribute('aria-valuetext'),'counts',await page.locator('#verified').innerText(),'map count',await page.locator('#resultCount').innerText());
await page.screenshot({path:'desktop-home.png',fullPage:true});
console.log('errors',errors);
for (const f of ['scope','landmarks','library','guide','mcp']) {
 await page.goto(base+f+'.html'); await page.waitForTimeout(500);
 console.log(f,'overflow',await page.evaluate(()=>document.documentElement.scrollWidth-window.innerWidth),'h1',await page.locator('h1').innerText(),'errors',errors.slice(-2));
 if(['landmarks','scope','library'].includes(f))await page.screenshot({path:'desktop-'+f+'.png',fullPage:false});
}
await page.goto(base+'index.html');await page.waitForTimeout(600);
const box=await page.locator('#map').boundingBox(); await page.mouse.move(box.x+box.width*.92,box.y+box.height*.3);
await page.waitForTimeout(150);console.log('tooltip',await page.locator('#tooltip').isVisible());
await page.locator('.theme-toggle').click(); console.log('theme',await page.locator('html').getAttribute('data-theme'));await page.screenshot({path:'desktop-light.png',fullPage:false});
await page.locator('.theme-toggle').click(); await page.locator('#proofLegend button[data-filter="matched"]').click();await page.waitForTimeout(500);console.log('legend',await page.locator('#state').inputValue(),await page.locator('#resultCount').innerText());await page.locator('#reset').click();
await page.locator('#rows').click(); await page.waitForTimeout(300); console.log('list',await page.locator('#listView').isVisible());
const mobile=await browser.newPage({viewport:{width:390,height:844},deviceScaleFactor:1,isMobile:true,hasTouch:true});
await mobile.goto(base+'index.html');await mobile.waitForTimeout(700);
console.log('mobile overflow',await mobile.evaluate(()=>document.documentElement.scrollWidth-innerWidth));await mobile.screenshot({path:'mobile-home.png',fullPage:true});
await mobile.goto(base+'landmarks.html');await mobile.waitForTimeout(400);console.log('mobile landmark overflow',await mobile.evaluate(()=>document.documentElement.scrollWidth-innerWidth));await mobile.screenshot({path:'mobile-landmarks.png',fullPage:false});
await browser.close();
})().catch(e=>{console.error(e);process.exit(1)});
