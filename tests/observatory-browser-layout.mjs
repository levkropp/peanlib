import assert from 'node:assert/strict'
import {createServer} from 'node:http'
import {spawn} from 'node:child_process'
import {existsSync, mkdirSync, mkdtempSync, readFileSync, writeFileSync} from 'node:fs'
import {resolve, join, extname, sep} from 'node:path'
import {fileURLToPath} from 'node:url'

const root = fileURLToPath(new URL('../', import.meta.url))
const docs = join(root, 'docs')
const artifacts = resolve(process.env.SITE_ARTIFACTS || join(root, '.work', 'site-layout-browser'))
mkdirSync(artifacts,{recursive:true})
const profile = mkdtempSync(join(artifacts, 'browser-'))
const candidates = [
  process.env.PEANIS_SITE_BROWSER,
  'C:/Program Files/Chromium/Application/chrome.exe',
  'C:/Program Files (x86)/Microsoft/Edge/Application/msedge.exe',
  'C:/Program Files/Google/Chrome/Application/chrome.exe',
  '/usr/bin/chromium', '/usr/bin/google-chrome'
].filter(Boolean)
const browser = candidates.find(f=>existsSync(f))
assert.ok(browser,'Set PEANIS_SITE_BROWSER to a Chromium-family browser executable')
const mime = {'.html':'text/html; charset=utf-8','.css':'text/css; charset=utf-8','.js':'text/javascript; charset=utf-8','.json':'application/json','.svg':'image/svg+xml'}
const server = createServer((req,res)=>{
  const path = resolve(docs,'.'+(new URL(req.url,'http://localhost').pathname || '/index.html'))
  if (!path.startsWith(docs+sep) || !existsSync(path)) {res.writeHead(404);res.end();return}
  try {res.writeHead(200,{'Content-Type':mime[extname(path)]||'application/octet-stream','Cache-Control':'no-store'});res.end(readFileSync(path))}
  catch {res.writeHead(404);res.end()}
})
await new Promise(ready=>server.listen(0,'127.0.0.1',ready))
const origin = 'http://127.0.0.1:'+server.address().port
const child = spawn(browser,[
  '--headless=new','--disable-gpu','--no-first-run','--disable-extensions','--disable-background-networking',
  '--no-default-browser-check','--disable-component-update','--remote-debugging-address=127.0.0.1',
  '--remote-debugging-port=0','--user-data-dir='+profile,'about:blank'
],{stdio:['ignore','ignore','ignore'],windowsHide:true})
const pause = ms=>new Promise(r=>setTimeout(r,ms))
async function until(f,description) {
  for(let t=0;t<200;t++) { const v=await f(); if(v)return v; await pause(100) }
  throw new Error('Timed out: '+description)
}
async function connect(url) {
  const ws=new WebSocket(url)
  await new Promise((yes,no)=>{ws.addEventListener('open',yes,{once:true});ws.addEventListener('error',no,{once:true})})
  let id=0
  const pending=new Map(),handlers=new Map()
  ws.addEventListener('message', e=>{
    const o=JSON.parse(e.data)
    if(o.id && pending.has(o.id)){const [yes,no]=pending.get(o.id);pending.delete(o.id);o.error?no(Error(JSON.stringify(o.error))):yes(o.result)}
    else for(const f of handlers.get(o.method)||[]) f(o.params)
  })
  const call=(method,params={})=>new Promise((yes,no)=>{
    const n=++id;pending.set(n,[yes,no]);ws.send(JSON.stringify({id:n,method,params}))
  })
  return {call,on:(name,f)=>handlers.set(name,[...(handlers.get(name)||[]),f]),close:()=>ws.close()}
}
let cdp, browserCDP
try{
  const active=join(profile,'DevToolsActivePort')
  await until(()=>existsSync(active),'browser debugging port')
  const lines=readFileSync(active,'utf8').trim().split(/\r?\n/)
  const endpoint='http://127.0.0.1:'+lines[0]
  browserCDP=await connect('ws://127.0.0.1:'+lines[0]+lines[1])
  const targets=await (await fetch(endpoint+'/json/list')).json()
  cdp=await connect(targets.find(t=>t.type==='page').webSocketDebuggerUrl)
  const errors=[]
  cdp.on('Runtime.exceptionThrown',e=>errors.push(e.exceptionDetails))
  await cdp.call('Page.enable')
  await cdp.call('Runtime.enable')
  async function evaluate(expression) {
    const r=await cdp.call('Runtime.evaluate',{expression,returnByValue:true,awaitPromise:true})
    if(r.exceptionDetails)throw Error(JSON.stringify(r.exceptionDetails))
    return r.result.value
  }
  async function open(file,width,height,mobile=false) {
    await cdp.call('Emulation.setDeviceMetricsOverride',{width,height,deviceScaleFactor:1,mobile,screenWidth:width,screenHeight:height})
    await cdp.call('Page.navigate',{url:origin+'/'+file})
    await until(async()=>await evaluate('document.readyState==="complete" && location.href===' + JSON.stringify(origin+'/'+file) + ' && document.querySelector("main")!==null').catch(()=>false),'page load '+file)
    if(file.includes('#'))await evaluate('document.getElementById(location.hash.slice(1))?.scrollIntoView({block:"start",behavior:"instant"})')
    await pause(200)
    const fit=await evaluate('({width:innerWidth,scroll:document.documentElement.scrollWidth,title:document.title})')
    assert.ok(fit.scroll<=fit.width+1,'Horizontal overflow: '+file+' '+JSON.stringify(fit))
    assert.match(fit.title,/Peanlib/i)
    console.log('LAYOUT PASS',file,width+'×'+height)
  }
  async function screenshot(file) {
    const shot=await cdp.call('Page.captureScreenshot',{format:'png',fromSurface:true,captureBeyondViewport:false})
    writeFileSync(join(artifacts,file+'.png'),Buffer.from(shot.data,'base64'))
  }

  for(const [width,height] of [[768,1024],[834,1112],[1024,768],[1280,800],[1920,1080],[2560,1440]]){
    await open('index.html',width,height)
    await pause(1200)
    const top=await evaluate('(()=>{const a=document.querySelector(".sublime-hero").getBoundingClientRect(),b=document.querySelector(".quiet-progress").getBoundingClientRect();return {introRight:a.right,coverageLeft:b.left,coverageRight:b.right,viewport:document.documentElement.clientWidth}})()')
    assert.ok(top.coverageLeft>=top.introRight-2&&top.coverageRight<=top.viewport+1,'Top summary must be two columns at '+width)
    assert.equal(await evaluate('document.querySelector("#method")===null'),true)
    await screenshot('home-'+width)
    await evaluate('document.querySelector("#exploreTitle").scrollIntoView({block:"start",behavior:"instant"})')
    await pause(400)
    const g=await evaluate('(()=>{const v=document.querySelector(".visual").getBoundingClientRect(),d=document.querySelector("#detail").getBoundingClientRect(),m=document.querySelector("#map").getBoundingClientRect();return{visual:[v.left,v.right,v.bottom,v.width],detail:[d.left,d.right,d.top,d.width],map:[m.left,m.right,m.width],viewport:document.documentElement.clientWidth}})()')
    assert.ok(g.detail[2]>=g.visual[2]-1,'Inspector is not below source map at '+width+': '+JSON.stringify(g))
    assert.ok(Math.abs(g.visual[0]-g.detail[0])<2&&Math.abs(g.visual[3]-g.detail[3])<2,'Map and inspector are not same width '+width)
    assert.ok(g.map[0]>=0&&g.map[1]<=g.viewport+1,'Canvas clipping '+width)
    console.log('SINGLE COLUMN PASS',width,Math.round(g.map[2]))
    await screenshot('map-'+width)
    await evaluate('document.querySelector("#detailJump").click()')
    await until(async()=>await evaluate('document.activeElement.id==="detail"'),'detail focus '+width)
    await pause(350);await screenshot('detail-'+width)
  }
  await open('index.html',1440,1000)
  await until(async()=>await evaluate('document.querySelector("#floor")?.textContent!=="-" && Number(document.querySelector("#goalMeter")?.max)>1'),'generated progress')
  await pause(1600)
  assert.ok((await evaluate('document.querySelector("#goalTargetLabel").textContent')).includes(String(await evaluate('Peanlib_header.summary.coverageGoalPercent'))+'%'))
  assert.equal(await evaluate('document.querySelector("#goalMeter").max'),await evaluate('Peanlib_header.summary.coverageGoalTarget'))
  assert.equal(await evaluate('document.querySelectorAll("details[open]").length'),0)
  assert.equal(await evaluate('document.documentElement.dataset.theme'),'light','fresh browser defaults to light')
  assert.match(await evaluate('document.querySelector("#heroTitle").textContent'),/Mathlib in Peano arithmetic/)
  await screenshot('home-light')
  await evaluate('document.querySelector(".theme-toggle").click()')
  assert.equal(await evaluate('document.documentElement.dataset.theme'),'dark')
  await pause(200)
  await screenshot('home-dark')
  await open('scope.html',1440,1000)
  assert.equal(await evaluate('document.documentElement.dataset.theme'),'dark','explicit dark preference persists across pages')
  await evaluate('document.querySelector(".theme-toggle").click()')
  await open('index.html',1440,1000)
  assert.equal(await evaluate('document.documentElement.dataset.theme'),'light')

  await evaluate('document.querySelector("#exploreTitle").scrollIntoView({block:"start",behavior:"instant"})')
  await pause(500)
  await screenshot('map-dark')
  const box=await evaluate('(()=>{const r=document.querySelector("#map").getBoundingClientRect();return {x:r.left+r.width*.92,y:r.top+r.height*.28}})()')
  await cdp.call('Input.dispatchMouseEvent',{type:'mouseMoved',x:box.x,y:box.y})
  await pause(250)
  const tip=await evaluate('(()=>{const r=document.querySelector("#tooltip").getBoundingClientRect();return {x:r.left,y:r.top,right:r.right,bottom:r.bottom,visible:!document.querySelector("#tooltip").hidden}})()')
  if(tip.visible)assert.ok(!(box.x>=tip.x&&box.x<=tip.right&&box.y>=tip.y&&box.y<=tip.bottom),'Tooltip covers pointer')
  await screenshot('map-tooltip')
  await evaluate('document.querySelector("#proofLegend").scrollIntoView({block:"center",behavior:"instant"})')
  const legendCounts=await evaluate('Object.fromEntries([...document.querySelectorAll("#proofLegend button")].map(b=>[b.dataset.filter,Number(b.querySelector(".legend-count").textContent.replaceAll(",",""))]))')
  assert.deepEqual(legendCounts,await evaluate('PeanlibProofLegendCounts'));
  for(const [status,count] of Object.entries(legendCounts)){
    await evaluate('document.querySelector("#proofLegend button[data-filter='+status+']").click()');
    await until(async()=>await evaluate('document.querySelector("#resultCount").textContent.startsWith('+JSON.stringify(count.toLocaleString('en-US')+' file')+')'),'legend count agrees with filter '+status);
    await evaluate('document.querySelector("#proofLegend button[data-filter='+status+']").click()');
  }
  for(const status of ['matched','partial','counterpart','ready','nat','outside','other']){
    const box=await evaluate('(()=>{const b=[...document.querySelectorAll("#proofLegend button")].find(x=>x.dataset.filter==='+JSON.stringify(status)+'),r=b.getBoundingClientRect();return {x:r.left+r.width/2,y:r.top+r.height/2,description:b.getAttribute("aria-describedby")}})()')
    assert.ok(box.description,'Missing accessible status description '+status)
    await cdp.call('Input.dispatchMouseEvent',{type:'mouseMoved',x:box.x,y:box.y})
    await until(async()=>await evaluate('!document.querySelector("#legendHelp").hidden&&document.querySelector("#legendHelp").textContent.length>20'),'hover explanation '+status)
    const tip=await evaluate('(()=>{const h=document.querySelector("#legendHelp").getBoundingClientRect(),l=document.querySelector("#proofLegend").getBoundingClientRect();return {top:h.top,left:h.left,right:h.right,bottom:h.bottom,legendBottom:l.bottom,text:document.querySelector("#legendHelp").textContent}})()')
    assert.ok(tip.top>=tip.legendBottom-1,'Explanation overlaps legend '+status)
    assert.ok(!(box.x>=tip.left&&box.x<=tip.right&&box.y>=tip.top&&box.y<=tip.bottom),'Explanation covers hovered key')
    if(status==='nat'){assert.match(tip.text,/not a proof of impossibility/);await screenshot('nat-status-help')}
  }
  await cdp.call('Input.dispatchMouseEvent',{type:'mouseMoved',x:1,y:1})
  await evaluate('document.querySelector("#proofLegend button[data-filter=nat]").focus()')
  await until(async()=>await evaluate('!document.querySelector("#legendHelp").hidden&&document.querySelector("#legendHelp").textContent.includes("not a proof of impossibility")'),'keyboard-accessible Nat status explanation')
  await evaluate('document.activeElement.blur()')
  await screenshot('keyboard-status-help')
  await evaluate('document.querySelector("#proofLegend button[data-filter=matched]").click()')
  assert.equal(await evaluate('document.querySelector("#state").value'),'matched')
  await evaluate('(()=>{let q=document.querySelector("#query");q.value="Nat.bertrand";q.dispatchEvent(new Event("input",{bubbles:true}))})()')
  await pause(1400)
  await screenshot('map-search')
  for(const f of ['scope.html','landmarks.html','library.html','guide.html','mcp.html']){
    await open(f,1440,1000); if(f==='landmarks.html') await screenshot('desktop-landmarks')
  }
  await open('index.html',390,844,true)
  assert.deepEqual(await evaluate('Object.fromEntries([...document.querySelectorAll("#proofLegend button")].map(b=>[b.dataset.filter,Number(b.querySelector(".legend-count").textContent.replaceAll(",",""))]))'),legendCounts);
  await pause(1700)
  const mobileTop=await evaluate('(()=>{const a=document.querySelector(".sublime-hero").getBoundingClientRect(),b=document.querySelector(".quiet-progress").getBoundingClientRect();return {introBottom:a.bottom,coverageTop:b.top}})()')
  assert.ok(mobileTop.coverageTop>=mobileTop.introBottom-1,'Phone summary must stack')
  assert.equal(await evaluate('document.querySelector("#method")===null'),true)
  await screenshot('mobile-home')
  await evaluate('document.querySelector("#exploreTitle").scrollIntoView({block:"start",behavior:"instant"})')
  await pause(500)
  await screenshot('mobile-map')
  await open('landmarks.html',390,844,true)
  await open('scope.html',390,844,true)
  await open('index.html',320,740,true)
  assert.deepEqual(errors,[],'Browser JS errors')
  console.log('Quiet Peanlib browser PASS: goal, two-column summary, no disclosure, light default and persisted dark option, all seven hover and keyboard-help tooltips, legend, search, all six pages, mobile.');
  console.log('Screenshots:',artifacts);
}finally{
  if(cdp)cdp.close()
  if(browserCDP){try{await Promise.race([browserCDP.call('Browser.close'),pause(1500)])}catch{};browserCDP.close()}
  if(child.exitCode===null)child.kill()
  server.close()
}
