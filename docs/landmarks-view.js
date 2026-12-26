(() => {
"use strict";
const GROUP={hundred:"100 famous theorems",top500:"Top 500 problems",limits:"Limits and foundations"};
const LABELS={
 group:GROUP,
 formulation:{verified:"Verified formulation","verified-construction":"Verified arithmetic construction","external-formalized":"First-order formulation (external Lean)",partial:"Partial formulation / bridge",candidate:"Candidate formulation","mathematically-expressible":"Mathematically expressible (not machine-verified)","foundation-schema":"Foundational schema",unreviewed:"Not yet reviewed"},
 proof:{verified:"Verified landmark PA proof","verified-equivalence":"PA proof via verified equivalence","verified-construction":"PA construction and source proof verified",partial:"Partial proof / related evidence","certificate-awaiting-match":"PA certificate awaiting exact match","not-verified":"No verified PA proof",unprovable:"Unprovable in PA","foundation-rule":"Foundation rule","not-applicable":"Not applicable"},
 strength:{"verified-pa":"Verified in PA","verified-pa-equivalent":"PA formulation proved (host equivalence)","verified-pa-construction":"PA construction proved (forward host proof)","not-established":"Not established","known-unprovable":"Known PA unprovability (documented)","not-applicable":"Not applicable"},
 acl2:{"yes":"Listed ACL2 mechanization","no":"Not listed in ACL2"},
 nqthm:{"yes":"Listed NQTHM mechanization","no":"Not listed in NQTHM"},
 externalStatus:{"full-claim":"External full-result claim","partial-claim":"External partial-result claim",unmarked:"Unmarked by external source","not-reported":"Not reported"},
 externalVerification:{"reported-independent-check":"Independent check reported (external)","not-established":"Independent check not established"},
 mathlibStatus:{"archive-unindexed":"Archive source outside v2 index",indexed:"Source declaration indexed","partial-index":"Partial source index",external:"External reference","not-listed-in-pin":"Not listed in pin",core:"Lean core","not-in-pin":"Not in pinned Mathlib"},
 declaration:{exact:"Verified exact source type","semantic-equivalent":"Verified PA semantic equivalence","construction-proof":"Verified original proof from PA construction","pa-only":"PA certificate awaiting exact match",defined:"Checked arithmetic definition bridge","grammar-target":"Recognized grammar target",unreviewed:"Not reviewed"}
};
const axes=["group","formulation","proof","strength","acl2","nqthm","externalStatus"];
const ids={group:"landmarkGroup",formulation:"landmarkFormulation",proof:"landmarkProof",strength:"landmarkStrength",acl2:"landmarkAcl2",nqthm:"landmarkNqthm",externalStatus:"landmarkExternalStatus"};
const value=(row,k)=>k==="proof"&&row.strength==="known-unprovable"?"unprovable":typeof row[k]==="boolean"?(row[k]?"yes":"no"):(row[k]??(k==="externalStatus"?"not-reported":"unknown"));
const textLabel=(k,v)=>LABELS[k]?.[v]??(v==="unknown"?"Not reported":String(v).replace(/[-_]/g," "));
const category=(k,v)=>{
 if((k==="proof"||k==="formulation")&&v==="verified"||k==="strength"&&v==="verified-pa"||k==="declaration"&&v==="exact")return "verified";
 if(["verified-equivalence","verified-pa-equivalent","semantic-equivalent","verified-construction","verified-pa-construction","construction-proof"].includes(v))return "semantic";
 if(k==="strength"&&v==="known-unprovable"||k==="proof"&&v==="unprovable")return "limit";
 if(k==="formulation"&&v==="external-formalized")return "external";
 if(v==="partial"||v==="certificate-awaiting-match"||v==="pa-only")return "partial";
 if(["candidate","mathematically-expressible","not-established","not-verified","grammar-target"].includes(v))return "open";
 return "";
};
const options=(rows,k)=>{
 const values=new Set(rows.map(r=>value(r,k)));
 return [...Object.keys(LABELS[k]??{}).filter(v=>values.delete(v)),...Array.from(values).sort()];
};
const normalized=v=>String(v??"").toLocaleLowerCase();
const searchable=r=>[r.id,r.title,r.route,r.note,r.subject,r.rank,r.externalOutcome,...(r.declarations??[]).flatMap(d=>[d.name,d.path])].map(normalized).join(" ");
function matches(r,filters={},query=""){
 if(!axes.every(k=>!filters[k]||value(r,k)===filters[k]))return false;
 const q=normalized(query).trim().split(/\s+/).filter(Boolean);
 return !q.length||q.every(word=>searchable(r).includes(word));
}
function summarise(rows){
 const out={total:rows.length,groups:{}};
 for(const r of rows){const g=value(r,"group");out.groups[g]=(out.groups[g]??0)+1;}
 return out;
}
// Explicitly disallow active schemes and protocol-relative links. All content is
// rendered through textContent, not innerHTML, including upstream labels.
function safeHref(raw){
 if(typeof raw!=="string"||!raw.trim()||/[\u0000-\u001f\u007f]/.test(raw))return null;
 const s=raw.trim();
 if(/^https?:\/\//i.test(s))return s;
 if(/^[a-z][a-z0-9+.-]*:/i.test(s)||s.startsWith("//")||s.startsWith("\\")||s.startsWith("/"))return null;
 return s;
}
function explorer(d){
 if(d.explorer){const href=safeHref(d.explorer);return href?.startsWith('#file=')?'index.html'+href:href;}
 if(!d.path||!d.name)return null;
 const path=String(d.path).replace(/^Mathlib\//,"").replace(/\.lean$/,"");
 return "index.html#file="+encodeURIComponent(path)+"&name="+encodeURIComponent(d.name);
}
const PAGE_SIZE=50;
function pageRows(rows,page){return rows.slice(page*PAGE_SIZE,(page+1)*PAGE_SIZE);}
globalThis.PeanlibLandmarksUI={PAGE_SIZE,pageRows,axes,value,textLabel,category,options,matches,summarise,safeHref,explorer};
if(typeof document==="undefined")return;
const $=id=>document.getElementById(id);
const mk=(tag,cl,content)=>{const e=document.createElement(tag);if(cl)e.className=cl;if(content!==undefined)e.textContent=String(content);return e;};
const link=(label,url)=>{const href=safeHref(url);if(!href)return null;const a=mk("a",null,label);a.href=href;return a;};
const data=globalThis.Peanlib_landmarks;
if(!data||!Array.isArray(data.rows)){
 $("landmarkUnavailable").hidden=false;
 $("landmarkCount").textContent="Unavailable";
 $("landmarkExpand").disabled=true;
 $("landmarkReset").disabled=true;
 for(const id of Object.values(ids))$(id).disabled=true;
 $("landmarkSearch").disabled=true;
 return;
}
const rows=data.rows;
const summary=summarise(rows);
$("landmarkTotal").textContent=summary.total.toLocaleString();
if(data.top500ExternalCounts){const x=data.top500ExternalCounts;const el=$("landmarkBasis");if(el)el.textContent="Top 500 snapshot "+data.top500Updated+": "+x.full+" reported full claims; "+x.partial+" partial claims; "+x.independentlyReported+" independent checks reported. Not PA proof credit."; }
for(const g of Object.keys(GROUP)){
 const box=mk("div");box.append(mk("span",null,GROUP[g]),mk("b",null,(summary.groups[g]??0).toLocaleString()));$("landmarkGroups").append(box);
}
if(data.revision)$("landmarkRevision").textContent="Pinned Mathlib "+String(data.revision).slice(0,12);
const sourceHref=safeHref(data.sourceUrl);
if(sourceHref){$("landmarkSource").href=sourceHref;$("landmarkSource").hidden=false;}
for(const k of axes){
 const sel=$(ids[k]);const all=mk("option",null,"All");all.value="";sel.append(all);
 for(const v of options(rows,k)){const op=mk("option",null,textLabel(k,v));op.value=v;sel.append(op);}
}
let expanded=false;
let page=0;
let pageCount=0;
function pill(k,v){
 return mk("span",["landmark-pill",category(k,v)].filter(Boolean).join(" "),textLabel(k,v));
}
function detailBlock(parent,title){
 const b=mk("section","landmark-detailblock");b.append(mk("h4",null,title));parent.append(b);return b;
}
function addLinks(parent,title,items){
 const valid=(Array.isArray(items)?items:[]).map(x=>link(x.label??"Reference",x.url)).filter(Boolean);
 if(!valid.length)return;
 const b=detailBlock(parent,title);const ul=mk("ul","landmark-linklist");
 for(const a of valid){const li=mk("li");li.append(a);ul.append(li);}
 b.append(ul);
}
function card(row){
 const article=mk("article","paper landmark-card");
 // Stable direct links to topic IDs. Numeric IDs and spaces are permitted;
 // URL encoding is applied only when writing links.
 article.id="landmark-"+String(row.id);
 const heading=mk("div","landmark-cardhead");
 const titlebox=mk("div");titlebox.append(mk("div","landmark-group",textLabel("group",value(row,"group"))));
 titlebox.append(mk("h3",null,row.title));
 if(row.subject||row.rank!=null)titlebox.append(mk("p","landmark-subject",[row.rank!=null?"Rank "+row.rank:null,row.subject].filter(Boolean).join(" · ")));
 heading.append(titlebox);
 const permalink=link("#"+row.id,"#"+encodeURIComponent(article.id));
 if(permalink){permalink.className="landmark-pin";permalink.setAttribute("aria-label","Link to "+row.title);heading.append(permalink);}
 article.append(heading);
 const grid=mk("dl","landmark-statusgrid");
 for(const [k,caption] of [["formulation","Formulation"],["proof","PA proof"],["strength","Logical strength"],["acl2","ACL2"],["nqthm","NQTHM"]]){
  const block=mk("div");const dd=mk("dd");const badge=pill(k,value(row,k));
  const a=k==="formulation"&&row.formulationLink?link("",row.formulationLink.url):null;
  if(a){a.setAttribute("aria-label",row.formulationLink.label);a.append(badge);dd.append(a);}else dd.append(badge);
  block.append(mk("dt",null,caption),dd);grid.append(block);
 }
 article.append(grid);
 if(row.group==="top500"||row.externalStatus){
  const box=mk("section","landmark-external");
  box.append(mk("h4",null,"Reported result (external)"),pill("externalStatus",value(row,"externalStatus")));
  box.append(pill("externalVerification",row.externalVerification??"not-established"));
  if(row.externalOutcome)box.append(mk("p",null,row.externalOutcome));
  article.append(box);
 }

 if(row.note)article.append(mk("p","landmark-cardnote",row.note));
 if(row.relatedLandmark){const target=rows.find(r=>r.id===row.relatedLandmark);const a=target&&link('Related landmark: '+target.title,'landmarks.html?focus='+encodeURIComponent(target.id)+'#landmark-'+encodeURIComponent(target.id));if(a){const p=mk('p','landmark-cardnote');p.append(a);article.append(p);}}
 const detail=mk("details","landmark-detail");detail.open=expanded;
 detail.append(mk("summary",null,"Inspect route, Mathlib declarations and evidence"));
 if(row.route){const b=detailBlock(detail,"Arithmetic route");b.append(mk("p","landmark-route",row.route));}
 const source=detailBlock(detail,"Mathlib source status");
 source.append(mk("p","landmark-route",textLabel("mathlibStatus",value(row,"mathlibStatus"))));
 const decls=Array.isArray(row.declarations)?row.declarations:[];
 if(decls.length){
  const ul=mk("ul","landmark-declarations");
  for(const d of decls){
   const li=mk("li");li.append(mk("code",null,d.name??"Unnamed declaration"));
   const meta=[d.kind,d.path,d.line?":"+d.line:null].filter(Boolean).join(" ");
   if(meta)li.append(mk("span","landmark-declaration-meta",meta));
   if(d.status==="semantic-equivalent"&&Array.isArray(d.semanticEquivalenceAxioms))li.append(mk("span","landmark-declaration-meta","Host equivalence axioms: "+(d.semanticEquivalenceAxioms.join(", ")||"None")));
   if(d.status==="construction-proof"&&Array.isArray(d.sourceProofAxioms))li.append(mk("span","landmark-declaration-meta","Host source-proof axioms: "+(d.sourceProofAxioms.join(", ")||"None")));
   li.append(pill("declaration",value(d,"status")));
   const links=mk("span","landmark-declaration-links");
   const inspect=link("Inspect in source explorer ↗",explorer(d));
   const original=link("Pinned source ↗",d.url);
   if(inspect)links.append(inspect);if(original)links.append(original);
   if(inspect||original)li.append(document.createTextNode(" "),links);
   ul.append(li);
  }
  source.append(ul);
 }else source.append(mk("p","empty-note","No pinned Mathlib declaration has been assigned to this landmark in this tracker."));
 if(row.formulationLink)addLinks(detail,"First-order formulation",[row.formulationLink]);
 addLinks(detail,"PA / formulation evidence",row.evidenceLinks);
 addLinks(detail,"External references",row.externalLinks);
 article.append(detail);return article;
}
function render(){
 const filters={};for(const k of axes)filters[k]=$(ids[k]).value;
 const shown=rows.filter(r=>matches(r,filters,$("landmarkSearch").value));
 pageCount=Math.ceil(shown.length/PAGE_SIZE);page=Math.max(0,Math.min(page,Math.max(0,pageCount-1)));
 const root=$("landmarkRows");root.replaceChildren(...pageRows(shown,page).map(card));
 $("landmarkCount").textContent=shown.length.toLocaleString()+" of "+rows.length.toLocaleString()+" landmark entries"+(pageCount>1?" · showing "+(page*PAGE_SIZE+1)+"–"+Math.min((page+1)*PAGE_SIZE,shown.length):"");
 $("landmarkPagination").hidden=pageCount<=1;
 $("landmarkPage").textContent=pageCount?"Page "+(page+1)+" of "+pageCount:"";
 $("landmarkPrev").disabled=page===0;$("landmarkNext").disabled=page+1>=pageCount;
 $("landmarkEmpty").hidden=shown.length!==0;
 $("landmarkExpand").disabled=shown.length===0;
 $("landmarkExpand").textContent=expanded?"Collapse page details":"Expand page details";
 $("landmarkExpand").setAttribute("aria-expanded",String(expanded));
}
$("landmarkSearch").addEventListener("input",()=>{page=0;render();});
for(const k of axes)$(ids[k]).addEventListener("change",()=>{page=0;render();});
$("landmarkReset").addEventListener("click",()=>{$("landmarkSearch").value="";for(const k of axes)$(ids[k]).value="";page=0;render();});
$("landmarkExpand").addEventListener("click",()=>{expanded=!expanded;for(const d of $("landmarkRows").querySelectorAll("details"))d.open=expanded;$("landmarkExpand").textContent=expanded?"Collapse page details":"Expand page details";$("landmarkExpand").setAttribute("aria-expanded",String(expanded));});
$("landmarkPrev").addEventListener("click",()=>{if(page>0){page--;render();$("landmarkCount").scrollIntoView({block:"start"});}});
$("landmarkNext").addEventListener("click",()=>{if(page+1<pageCount){page++;render();$("landmarkCount").scrollIntoView({block:"start"});}});
if(location.hash){
 let id;try{id=decodeURIComponent(location.hash.slice(1));}catch{}
 const alias=rows.find(row=>(row.legacyIds??[]).some(legacy=>"landmark-"+legacy===id));
 if(alias)id="landmark-"+alias.id;
 const i=rows.findIndex(row=>"landmark-"+String(row.id)===id);if(i>=0)page=Math.floor(i/PAGE_SIZE);
 render();
 const target=id&&$(id);if(target?.classList.contains("landmark-card")){target.querySelector("details").open=true;target.scrollIntoView({block:"start"});}
}else render();
})();


