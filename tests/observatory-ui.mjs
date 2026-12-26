import assert from 'node:assert/strict'
import fs from 'node:fs'
import vm from 'node:vm'
const src=n=>fs.readFileSync(new URL('../docs/'+n,import.meta.url),'utf8')
const html=src('index.html'),code=src('observatory.js')
class Node {
  constructor(tag='div'){this.tagName=tag.toUpperCase();this.children=[];this.dataset={};this.style={};this.attrs={};this.listeners={};this.textContent='';this.value=''}
  append(...nodes){for(const n of nodes){if(n.parentNode){const parent=n.parentNode;parent.children=parent.children.filter(x=>x!==n)}n.parentNode=this;this.children.push(n)}}
  get firstChild(){return this.children[0]}
  replaceWith(node){const p=this.parentNode;const i=p.children.indexOf(this);p.children[i]=node;node.parentNode=p;this.parentNode=null}
  setAttribute(k,v){this.attrs[k]=String(v)}
  getAttribute(k){return this.attrs[k]??null}
  addEventListener(k,f){(this.listeners[k]??=[]).push(f)}
  dispatchEvent(e){(this.listeners[e.type]??[]).forEach(f=>f(e));return true}
  querySelectorAll(tag){return this.children.filter(n=>n.tagName===tag.toUpperCase())}
}
class Evt{constructor(type,options){this.type=type;Object.assign(this,options)}}
const nodes=new Map([...html.matchAll(/id="([^"]+)"/g)].map(m=>[m[1],new Node()]))
const nav=new Node('nav'),root=new Node('html'),data=new Map(),win=new Node()
const proof=nodes.get('proofLegend')
for(let i=0;i<7;i++){const span=new Node('span');span.append(new Node('i'),new Node('text'));proof.append(span)}
const laneLegend=nodes.get('scopeLegend');for(let i=0;i<2;i++){const span=new Node('span');span.append(new Node('i'),new Node('text'));laneLegend.append(span)}
const statusCtx=vm.createContext({document:{addEventListener(){},getElementById(){}},addEventListener(){}})
vm.runInContext(src('site.js'),statusCtx)
const laneCtx=vm.createContext({PeanlibScopeMap:{lanes:['translated_arithmetic','finite_data_encoding_review']}})
vm.runInContext(src('scope-explorer.js'),laneCtx)
const summary={total:221667,totalVerified:6128,coverageGoalPercent:10,coverageGoalTarget:22167}
const ctx=vm.createContext({document:{documentElement:root,querySelector:s=>s==='header .nav'?nav:null,getElementById:id=>nodes.get(id),createElement:t=>new Node(t)},
 localStorage:{getItem:k=>data.get(k)||null,setItem:(k,v)=>data.set(k,v)},
 window:win,Event:Evt,queueMicrotask,PeanlibUI:statusCtx.PeanlibUI,Peanlib_header:{summary},PeanlibProofLegendCounts:{matched:107,partial:242,counterpart:2,ready:1,nat:97,outside:7579,other:717},
 PeanlibScopeUI:{d:{lanes:['translated_arithmetic','finite_data_encoding_review']},laneDescription:laneCtx.PeanlibScopeUI.laneDescription,coverageGoal:s=>({verified:s.totalVerified,target:s.coverageGoalTarget,percent:s.coverageGoalPercent,progress:s.totalVerified,remaining:s.coverageGoalTarget-s.totalVerified})}})
let themeEvents=0; win.addEventListener('peanlib-theme',()=>themeEvents++)
let detailFocused=0,detailScrolled=0;nodes.get('detail').focus=()=>detailFocused++;nodes.get('detail').scrollIntoView=()=>detailScrolled++;
let changeEvents=0;nodes.get('state').addEventListener('change',()=>changeEvents++)
vm.runInContext(code,ctx)
nodes.get('detailJump').dispatchEvent(new Evt('click'));assert.equal(detailFocused,1);assert.equal(detailScrolled,1);
assert.equal(nodes.get('goalMilestone').textContent,'22,167 verified source slots')
assert.equal(nodes.get('goalHalf').textContent,'11,084')
assert.equal(nodes.get('goalPercent').textContent,'27.6% of milestone')
assert.equal(nodes.get('coverageHistory').children.length,4)
assert.equal(nodes.get('coverageHistory').children.at(-1).children.at(-1).textContent,'6,128')
assert.equal(nav.children.length,1)
const theme=nav.children[0];assert.equal(root.dataset.theme,'light');assert.equal(theme.attrs['aria-label'],'Use dark theme');theme.onclick()
assert.equal(root.dataset.theme,'dark');assert.equal(data.get('peanlib-theme'),'dark');assert.equal(themeEvents,1)
assert.equal(theme.attrs['aria-label'],'Use light theme');theme.onclick()
assert.equal(root.dataset.theme,'light');assert.equal(themeEvents,2)
assert.equal(proof.children.length,7)
assert.deepEqual(proof.children.map(b=>b.children.at(-1).textContent),['107','242','2','1','97','7,579','717']);
assert.equal(proof.children[2].children.at(-1).getAttribute('aria-label'),'2 matching files');
const helpNode=nodes.get('legendHelp'),hintNode=nodes.get('mapHint');
const desc=nodes.get('legendDescriptions')
assert.equal(desc.children.length,9)
for(const button of proof.children){
 const id=button.attrs['aria-describedby'];
 assert.ok(id && desc.children.some(n=>n.id===id && n.textContent.length>35))
 button.dispatchEvent(new Evt('pointerenter'));assert.equal(helpNode.hidden,false);assert.equal(hintNode.hidden,true)
 assert.equal(helpNode.textContent,button.dataset.help)
 button.dispatchEvent(new Evt('pointerleave'));assert.equal(helpNode.hidden,true);assert.equal(hintNode.hidden,false)
 button.dispatchEvent(new Evt('focus'));assert.equal(helpNode.textContent,button.dataset.help)
 button.dispatchEvent(new Evt('blur'));assert.equal(helpNode.hidden,true)
}
assert.match(proof.children[2].dataset.help,/separately verified full PA equivalence/);
assert.match(proof.children[4].dataset.help,/PA encoding may exist/);
assert.match(proof.children[4].dataset.help,/not a proof of impossibility/);

const matched=proof.children[0];assert.equal(matched.dataset.filter,'matched');matched.onclick()
assert.equal(nodes.get('state').value,'matched');assert.equal(matched.attrs['aria-pressed'],'true');assert.equal(changeEvents,1);assert.equal(helpNode.hidden,false);assert.equal(helpNode.textContent,matched.dataset.help)
matched.onclick();assert.equal(nodes.get('state').value,'');assert.equal(matched.attrs['aria-pressed'],'false');assert.equal(helpNode.hidden,true)
nodes.get('state').value='outside';nodes.get('state').dispatchEvent(new Evt('change'));assert.equal(proof.children[5].attrs['aria-pressed'],'true')
laneLegend.children[1].onclick();assert.equal(nodes.get('scopeLane').value,'finite_data_encoding_review');assert.equal(laneLegend.children[1].attrs['aria-pressed'],'true');laneLegend.children[1].onclick();assert.equal(nodes.get('scopeLane').value,'');
assert.match(html,/Broader encoding review/);assert.match(html,/Nat translation needed/);assert.doesNotMatch(html,/Nat grammar gap/);assert.doesNotMatch(html,/Outside Nat fragment/i)
assert.match(html,/separate from exact coverage/);assert.match(html,/goalTargetLabel/);assert.doesNotMatch(html,/class="dashboard-cards"/);assert.match(html,/class="history-disclosure"/);assert.match(html,/Mathlib in Peano arithmetic/);assert.match(html,/class="top-summary"/);assert.doesNotMatch(html,/id="method"|About this coverage figure/);assert.match(src('observatory.css'),/\.top-summary\{grid-template-columns:minmax\(0,1\.25fr\) minmax\(0,\.75fr\)/);assert.match(html,/id="detailJump"/);assert.match(src('observatory.css'),/\.sublime-main \.workspace\{display:grid;grid-template-columns:minmax\(0,1fr\)/);assert.match(src('observatory.css'),/prefers-reduced-motion:no-preference/);assert.match(src('observatory.css'),/quiet-reveal/)
for (const file of ['index','scope','landmarks','library','guide','mcp']) {
 const h=src(file+'.html');assert.match(h,/href="observatory\.css(?:\?v=[a-f0-9]+)?"/);assert.match(h,/src="observatory\.js(?:\?v=[a-f0-9]+)?"/);assert.match(h,/href="scope\.html">Research/);
}
console.log('Observatory theme controls, live 10% goal, proof-count history, accessible legend filters and independent evidence/navigation tiers passed.')
