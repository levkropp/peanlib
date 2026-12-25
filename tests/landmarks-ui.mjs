import fs from "node:fs";
import vm from "node:vm";
import assert from "node:assert/strict";
const src=p=>fs.readFileSync(new URL("../"+p,import.meta.url),"utf8");
const code=src("docs/landmarks-view.js");
const html=src("docs/landmarks.html");
const sample=[
 {id:"rh",group:"top500",title:"Riemann Hypothesis",route:"Mertens growth",formulation:"verified",proof:"not-verified",strength:"not-established",acl2:false,nqthm:false,note:"Analytic equivalence is not a PA proof",mathlibStatus:"indexed",declarations:[{name:"RiemannHypothesis",path:"NumberTheory/LSeries/RiemannZeta",line:100,kind:"def",status:"defined",explorer:"#file=NumberTheory%2FLSeries%2FRiemannZeta&name=RiemannHypothesis",url:"https://example.test/source"}],evidenceLinks:[{label:"Formal bridge",url:"../survey/bridge.lean"}],externalLinks:[]},
 {id:"thm",group:"hundred",title:"Sample prime",route:"Natural numbers",formulation:"candidate",proof:"partial",strength:"not-established",acl2:true,nqthm:false,mathlibStatus:"partial-index",declarations:[{name:"Nat.prime_theorem",path:"Data/Nat/Prime",kind:"theorem",status:"exact"}],evidenceLinks:[],externalLinks:[{label:"external proof",url:"https://example.test/proof"}]},
 {id:"limit",group:"limits",title:"Sample independence",formulation:"mathematically-expressible",proof:"not-verified",strength:"known-unprovable",acl2:false,nqthm:true,mathlibStatus:"not-in-pin",declarations:[],evidenceLinks:[],externalLinks:[{label:"unsafe",url:"javascript:alert(1)"}]}
];
const c=vm.createContext({});
vm.runInContext(code,c);
const ui=c.PeanlibLandmarksUI;
assert.equal(ui.summarise(sample).total,3);
assert.equal(ui.summarise(sample).groups.hundred,1);
assert.equal(sample.filter(r=>ui.matches(r,{formulation:"verified",proof:"not-verified"})).length,1);
assert.equal(sample.filter(r=>ui.matches(r,{formulation:"verified",proof:"verified"})).length,0);
assert.equal(sample.filter(r=>ui.matches(r,{acl2:"yes",nqthm:"no"})).length,1);
assert.equal(sample.filter(r=>ui.matches(r,{acl2:"no",nqthm:"yes"})).length,1);
assert.ok(ui.matches(sample[1],{},"nat.prime_theorem"));
assert.ok(ui.matches(sample[0],{},"riemann mertens"));
assert.ok(ui.matches(sample[2],{strength:"known-unprovable",proof:"unprovable"}));
assert.equal(ui.value(sample[2],"proof"),"unprovable");
assert.equal(ui.category("proof","unprovable"),"limit");
assert.equal(ui.textLabel("proof","unprovable"),"Unprovable in PA");
assert.equal(ui.category("formulation","external-formalized"),"external");
assert.equal(ui.explorer(sample[0].declarations[0]),"index.html#file=NumberTheory%2FLSeries%2FRiemannZeta&name=RiemannHypothesis");
assert.match(ui.explorer(sample[1].declarations[0]),/^index\.html#file=Data%2FNat%2FPrime&name=Nat\.prime_theorem$/);
assert.equal(ui.safeHref("javascript:alert(1)"),null);
assert.equal(ui.safeHref("//example.test"),null);
assert.equal(ui.safeHref("../survey/bridge.lean"),"../survey/bridge.lean");
assert.match(ui.textLabel("formulation","mathematically-expressible"),/not machine-verified/);
assert.match(ui.textLabel("proof","partial"),/Partial proof/);
assert.equal(ui.category("proof","verified"),"verified");
assert.equal(ui.category("formulation","candidate"),"open");
assert.equal(ui.category("strength","known-unprovable"),"limit");
// Minimal DOM harness drives the actual browser entry point and event handlers.
class El{
 constructor(tag="div"){this.tagName=tag;this.children=[];this.listeners={};this.attributes={};this.value="";this.hidden=false;this.open=false;this.disabled=false;this.textContent="";this.classList={contains:c=>String(this.className??"").split(" ").includes(c)};}
 append(...xs){this.children.push(...xs);}
 replaceChildren(...xs){this.children=xs;}
 addEventListener(name,fn){this.listeners[name]=fn;}
 setAttribute(k,v){this.attributes[k]=v;}
 querySelectorAll(tag){return this.children.flatMap(e=>typeof e==="object"&&e instanceof El?[...(e.tagName===tag?[e]:[]),...e.querySelectorAll(tag)]:[]);}
 querySelector(tag){return this.querySelectorAll(tag)[0];}
 scrollIntoView(){}
 fire(k){this.listeners[k]?.();}
}
function mount(data,hash=""){
 const m=new Map([...html.matchAll(/\bid="([^"]+)"/g)].map(r=>[r[1],new El()]));
 const find=(e,k)=>e.id===k?e:e.children.map(c=>c instanceof El?find(c,k):undefined).find(Boolean);
 const doc={getElementById:k=>m.get(k)??find(m.get("landmarkRows"),k),createElement:k=>new El(k),createTextNode:t=>t};
 const b=vm.createContext({document:doc,location:{hash},Peanlib_landmarks:data});
 vm.runInContext(code,b);
 return m;
}
const m=mount({revision:"abcd",sourceUrl:"https://example.test/list",rows:sample});
const $=id=>m.get(id);
assert.equal($("landmarkTotal").textContent,"3");
assert.equal($("landmarkRows").children.length,3);
assert.ok($("landmarkRows").querySelectorAll("span").some(e=>e.textContent==="Unprovable in PA"&&e.className.includes("limit")));
assert.equal($("landmarkCount").textContent,"3 of 3 landmark entries");
assert.equal($("landmarkGroups").children.length,3);
assert.ok($("landmarkRows").querySelectorAll("a").some(e=>e.href==="index.html#file=NumberTheory%2FLSeries%2FRiemannZeta&name=RiemannHypothesis"));
assert.ok($("landmarkRows").querySelectorAll("a").every(e=>!e.href.startsWith("javascript:")));
$("landmarkFormulation").value="verified";$("landmarkFormulation").fire("change");
assert.equal($("landmarkRows").children.length,1);
$("landmarkProof").value="verified";$("landmarkProof").fire("change");assert.equal($("landmarkRows").children.length,0);assert.equal($("landmarkEmpty").hidden,false);
$("landmarkReset").fire("click");assert.equal($("landmarkRows").children.length,3);
$("landmarkSearch").value="Nat.prime_theorem";$("landmarkSearch").fire("input");assert.equal($("landmarkRows").children[0].id,"landmark-thm");
$("landmarkExpand").fire("click");assert.equal($("landmarkRows").querySelector("details").open,true);
$("landmarkExpand").fire("click");assert.equal($("landmarkRows").querySelector("details").open,false);
assert.ok(mount(undefined).get("landmarkUnavailable").hidden===false);
assert.match(src("docs/index.html"),/aria-label="Landmark theorem tracker"/);
assert.match(src("docs/scope.html"),/href="landmarks\.html"/);
assert.match(html,/defer src="landmarks\.js"/);
console.log("landmark UI: independent filters, exact links, safe external links, topic count, reset, search, detail expansion and missing-data fallback passed");


const top=Array.from({length:500},(_,i)=>({id:"top-"+(i+1),group:"top500",title:"Top problem "+(i+1),subject:i===499?"Rare arithmetic subject":"Geometry",rank:i+1,formulation:"unreviewed",proof:"not-verified",strength:"not-established",acl2:false,nqthm:false,externalStatus:i%2===0?"full-claim":"partial-claim",externalVerification:i%2===0?"reported-independent-check":"not-established",externalOutcome:"Reported outcome "+(i+1)}));
const big=mount({rows:[...sample,...top]});
const get=k=>big.get(k);
assert.equal(get("landmarkRows").children.length,50);
assert.equal(get("landmarkTotal").textContent,"503");
assert.equal(get("landmarkPagination").hidden,false);
assert.equal(get("landmarkPrev").disabled,true);
get("landmarkNext").fire("click");
assert.equal(get("landmarkPage").textContent,"Page 2 of 11");
assert.equal(get("landmarkRows").children[0].id,"landmark-top-48");
get("landmarkPrev").fire("click");
assert.equal(get("landmarkPage").textContent,"Page 1 of 11");
get("landmarkGroup").value="top500";get("landmarkGroup").fire("change");
assert.match(get("landmarkCount").textContent,/501 of 503/);
get("landmarkExternalStatus").value="full-claim";get("landmarkExternalStatus").fire("change");
assert.match(get("landmarkCount").textContent,/250 of 503/);
assert.ok(get("landmarkRows").querySelectorAll("span").some(x=>x.textContent==="Independent check reported (external)"));
get("landmarkProof").value="verified";get("landmarkProof").fire("change");
assert.equal(get("landmarkRows").children.length,0);
get("landmarkReset").fire("click");
get("landmarkSearch").value="Rare arithmetic subject";get("landmarkSearch").fire("input");
assert.equal(get("landmarkRows").children[0].id,"landmark-top-500");
assert.equal(get("landmarkPagination").hidden,true);
const deep=mount({rows:[...sample,...top]},"#landmark-top-500");
assert.equal(deep.get("landmarkPage").textContent,"Page 11 of 11");
assert.equal(deep.get("landmarkRows").children.at(-1).querySelector("details").open,true);
const file=new URL("../docs/landmarks.js",import.meta.url);
if(fs.existsSync(file)){
 const ctx=vm.createContext({});vm.runInContext(fs.readFileSync(file,"utf8"),ctx);
 const data=ctx.Peanlib_landmarks;
 assert.equal(data.rows.filter(r=>r.group==="hundred").length,100);
 const actual=mount(data);
 const oldRH=mount(data,"#landmark-RH");
 assert.ok(oldRH.get("landmarkRows").children.some(c=>c.id==="landmark-top500-2"&&c.querySelector("details").open));
 const limits=mount(data,"#landmark-ConPA");
 assert.ok(limits.get("landmarkRows").querySelectorAll("a").some(a=>a.href===data.rows.find(r=>r.id==="ConPA").formulationLink.url));
 assert.equal(actual.get("landmarkRows").children.length,Math.min(50,data.rows.length));
 assert.equal(actual.get("landmarkTotal").textContent,data.rows.length.toLocaleString());
 const search=actual.get("landmarkSearch");search.value="RiemannHypothesis";search.fire("input");
 assert.ok(actual.get("landmarkRows").children.some(x=>x.id==="landmark-top500-2"));
 if(data.rows.some(r=>r.group==="top500")){
  assert.equal(data.rows.filter(r=>r.group==="top500").length,500);
  actual.get("landmarkReset").fire("click");
  actual.get("landmarkGroup").value="top500";actual.get("landmarkGroup").fire("change");
  assert.match(actual.get("landmarkCount").textContent,/500 of/);
 }
 console.log("generated "+data.rows.length+" rows verified with paginated rendering and cross-page search");
}
console.log("Top 500 UI: external result/proof distinction, counts, rank/subject search, pagination and deep links passed");
