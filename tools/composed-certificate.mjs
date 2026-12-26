// Composed certificates retain a complete first-order PA derivation, not just
// the terminal conditional receipt. All constituent receipts and exact formulas
// are checked at the recorded bytes before any exact source credit is granted.
import assert from 'node:assert/strict'
import {basename,dirname,join,resolve,sep} from 'node:path'
import {mkdtempSync,mkdirSync,writeFileSync,rmSync} from 'node:fs'
import {read,sha,here,runAsync} from './environment.mjs'
import {assertReceiptRevision,reportReplay,expectedLog} from './records.mjs'

const safe=p=>typeof p==='string'&&/^survey\/(?:[A-Za-z0-9_-]+\/)+[A-Za-z0-9_.-]+$/.test(p)&&p.split('/').every(x=>x!=='.'&&x!=='..')
const isHash=h=>typeof h==='string'&&/^[a-f0-9]{64}$/.test(h)
const id=s=>typeof s==='string'&&/^[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+$/.test(s)
const normalize=v=>JSON.stringify(v)
const markerFields=['component_index_path','component_index_sha256','composedArithmeticStatement','formal_derivation_file','formal_derivation_sha256','formal_derivation','formal_negative_export','formal_derivation_report_path','formal_derivation_report_sha256','formal_support_files','compositionPrelude']
// Narrow mixed v0.0.1/v0.0.3 replay compatibility for the same exact
// stock PA kernel. These are three observed pinned emitter prefixes, not
// caller-selected source text: no arbitrary prefix or helper is accepted.
const STOCK_CORE_SHA='b346ecd4fee5fb0135b2b53a899c42d7b95799ab23938b42dd4b5115538da71e'
const LEGACY_BLOCK_TAIL_SHA='760402b1f7411caef8176c7314ab80e9ada4f74b1b2f25fc5456223512c1f186'
const STOCK_PRELUDES=new Map([
 ['327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15','checked'],
 ['515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19','legacy-block'],
 ['41d63c8a5983667fa4ac313f08ca7589d32233af054705ffc0f8b1d09dcb583f','legacy-plain']
])
const CORE_START='/- Two independent de Bruijn indices.'
const CORE_END='end Peanis.Export\n'
export function classifyStockPrelude(prelude){
 const preludeSha256=sha(prelude),kind=STOCK_PRELUDES.get(preludeSha256)
 assert.ok(kind,'Unsupported mixed-stock replay prelude')
 const start=prelude.indexOf(CORE_START),end=prelude.indexOf(CORE_END)
 assert.ok(start>0&&end>start,'Missing exact shared PA core')
 const core=prelude.slice(start,end+CORE_END.length),tail=prelude.slice(end+CORE_END.length)
 assert.equal(sha(core),STOCK_CORE_SHA,'Changed mixed-stock PA core')
 if(kind==='legacy-block')assert.equal(sha(tail),LEGACY_BLOCK_TAIL_SHA,'Changed pinned legacy block helper')
 return {kind,preludeSha256,core,tail}
}
const BLOCK_AUDIT_NAMES=['Peanis.ReplayBlock.exactness','Peanis.ReplayBlock.link','Peanis.ReplayBlock.finish']
const LEGACY_OFFICIAL_SHA='03e3379c04b0ab1b14dbce6705eb627713b33499bd933fdcf3072075b5b3eb21'
const mixedBlockSource=tail=>'import Replay\n\n'+tail+BLOCK_AUDIT_NAMES.map(n=>'#print axioms '+n).join('\n')+'\n'
export const isComposed=c=>Boolean(c&&markerFields.some(k=>Object.hasOwn(c,k)))
// Compare the independent Lean core syntax table to the actual discharged
// request formula, expanding exactly the supported first-order PA abbreviations.
// Intern both syntax trees in one structural table (no formula-hash-only match).
export function validateTargetRendering(source,target){
 const found=source.match(/def expectedFullTarget : Form :=\s*peanis_table% "([\s\S]*?)"\s*theorem fullTargetExact/)
 assert.ok(found,'Missing independent core expected target rendering')
 const intern=new Map(),node=(op,...xs)=>{const key=JSON.stringify([op,...xs]);if(!intern.has(key))intern.set(key,intern.size);return intern.get(key)}
 const rows=[],child=(i,type)=>{assert.match(i,/^(0|[1-9][0-9]*)$/);const n=Number(i);assert.ok(Number.isSafeInteger(n)&&n<rows.length&&rows[n].type===type,'Invalid target syntax table reference');return rows[n].id}
 const add=(type,op,...xs)=>rows.push({type,id:node(op,...xs)})
 for(const row of found[1].split('\n')){
  const [op,...a]=row.split(' ')
  if(op==='z'){assert.equal(a.length,0);add('term','z')}
  else if(op==='v'){assert.equal(a.length,1);assert.match(a[0],/^n(?:0|[1-9][0-9]*)$/);const n=Number(a[0].slice(1));assert.ok(Number.isSafeInteger(n));add('term','v',n)}
  else if(op==='s'){assert.equal(a.length,1);add('term','s',child(a[0],'term'))}
  else if(op==='+'||op==='*'){assert.equal(a.length,2);add('term',op,child(a[0],'term'),child(a[1],'term'))}
  else if(op==='='){assert.equal(a.length,2);add('form','=',child(a[0],'term'),child(a[1],'term'))}
  else if(op==='bot'){assert.equal(a.length,0);add('form','bot')}
  else if(op==='imp'){assert.equal(a.length,2);add('form','imp',child(a[0],'form'),child(a[1],'form'))}
  else if(op==='all'){assert.equal(a.length,1);add('form','all',child(a[0],'form'))}
  else assert.fail('Unsupported independent core target row '+op)
 }
 const tm=t=>{if(Number.isSafeInteger(t)&&t>=0&&t<=255){let n=node('z');for(let i=0;i<t;i++)n=node('s',n);return n}assert.ok(Array.isArray(t));const [op,...a]=t;if(op==='v'){assert.ok(a.length===1&&Number.isSafeInteger(a[0])&&a[0]>=0);return node('v',a[0])}if(op==='s'){assert.equal(a.length,1);return node('s',tm(a[0]))}if(op==='pair'){assert.equal(a.length,2);const x=tm(a[0]),y=tm(a[1]),sum=node('+',x,y);return node('+',node('*',sum,sum),x)}assert.ok((op==='+'||op==='*')&&a.length===2,'Unsupported expected target term');return node(op,tm(a[0]),tm(a[1]))}
 const shift=t=>Number.isSafeInteger(t)?t:t[0]==='v'?['v',t[1]+1]:[t[0],...t.slice(1).map(shift)]
 const fm=f=>{if(f==='bot')return node('bot');assert.ok(Array.isArray(f),'Invalid expected target formula');const [op,...a]=f
  if(op==='='){assert.equal(a.length,2);return node('=',tm(a[0]),tm(a[1]))}
  if(op==='imp'){assert.equal(a.length,2);return node('imp',fm(a[0]),fm(a[1]))}
  if(op==='all'){assert.equal(a.length,1);return node('all',fm(a[0]))}
  if(op==='not'){assert.equal(a.length,1);return fm(['imp',a[0],'bot'])}
  if(op==='and'){assert.equal(a.length,2);return fm(['not',['imp',a[0],['not',a[1]]]])}
  if(op==='iff'){assert.equal(a.length,2);return fm(['and',['imp',a[0],a[1]],['imp',a[1],a[0]]])}
  if(op==='ex'){assert.equal(a.length,1);return fm(['not',['all',['not',a[0]]]])}
  if(op==='le'||op==='lt'){assert.equal(a.length,2);const l=shift(a[0]),r=shift(a[1]);return fm(['ex',['=',['+',op==='lt'?['s',l]:l,['v',0]],r]])}
  assert.fail('Unsupported independent expected target formula '+op)
 }
 assert.ok(rows.length&&rows.at(-1).type==='form');assert.equal(rows.at(-1).id,fm(target),'Formal core target rendering does not match the discharged PA request formula')
}

export function validateComposedCertificate(c,{readText=read,cache=new Map()}={}){
 if(!isComposed(c))return null
 const label='Composed PA certificate',files=new Map()
 const get=(p,h)=>{assert.ok(safe(p),label+' unsafe artifact path '+p);if(h!==undefined)assert.ok(isHash(h),label+' invalid hash '+p);let v=files.get(p);if(!v){const text=readText(p);v={path:p,sha256:sha(text),text};files.set(p,v)}if(h!==undefined)assert.equal(v.sha256,h,label+' artifact hash mismatch '+p);return v.text}
 for(const k of markerFields.slice(0,9))assert.ok(Object.hasOwn(c,k),label+' missing '+k)
 const target=typeof c.composedArithmeticStatement==='string'?JSON.parse(c.composedArithmeticStatement):c.composedArithmeticStatement
 assert.ok(Array.isArray(target),label+' missing unconditional target')
 assert.ok(id(c.formal_derivation)&&id(c.formal_negative_export),label+' invalid theorem name')
 if(Object.hasOwn(c,'compositionPrelude'))assert.ok(c.compositionPrelude&&typeof c.compositionPrelude==='object'&&!Array.isArray(c.compositionPrelude),label+' invalid mixed-stock composition prelude')
 const key=JSON.stringify([c.component_index_path,c.component_index_sha256,c.formal_derivation_file,c.formal_derivation_sha256,c.formal_derivation,c.formal_negative_export,c.formal_derivation_report_path,c.formal_derivation_report_sha256,c.formal_support_files??[],c.compositionPrelude??null,target])
 const primaryCheck=terminal=>{
  for(const [k,rc] of [['task_sha256','task_sha256'],['proof_sha256','proof_sha256'],['replay_sha256','replay_sha256']])assert.equal(c[k],terminal[rc],label+' terminal receipt mismatch '+k)
  assert.deepEqual(target,terminal.dischargedFormula,label+' unconditional formula mismatch')
 }
 if(cache.has(key)){const r=cache.get(key);primaryCheck(r.index.terminal);return r}
 const index=JSON.parse(get(c.component_index_path,c.component_index_sha256))
 assert.ok(index&&typeof index==='object'&&!Array.isArray(index)&&Object.hasOwn(index,'terminal'),label+' missing terminal')
 const ks=Object.keys(index);assert.ok(ks.length>1&&ks.every(k=>/^[A-Za-z0-9_-]+$/.test(k)),label+' invalid component keys')
 const anchors=ks.filter(k=>index[k].linked_path===index[k].replay_path)
 assert.equal(anchors.length,1,label+' needs exactly one self-linked canonical Replay anchor')
 const anchor=index[anchors[0]],anchorReplay=get(anchor.replay_path,anchor.replay_sha256),split=anchorReplay.indexOf('namespace Replay')
 assert.ok(split>0,label+' missing shared PA prelude');const prelude=anchorReplay.slice(0,split),preludeSHA=sha(prelude)
 const mixed=c.compositionPrelude
 let mixedAnchor
 if(mixed!==undefined){
  assert.deepEqual(Object.keys(mixed).sort(),['coreSha256','kind','legacyBlock'])
  assert.equal(mixed.kind,'stock-core-v1');assert.equal(mixed.coreSha256,STOCK_CORE_SHA)
  mixedAnchor=classifyStockPrelude(prelude);assert.equal(mixedAnchor.kind,'checked')
  const h=mixed.legacyBlock
  assert.deepEqual(Object.keys(h).sort(),['audit_report_path','audit_report_sha256','path','pinned_source_path','pinned_source_sha256','sha256','sourceKey'])
  assert.ok(Object.hasOwn(index,h.sourceKey)&&basename(h.path)==='LegacyBlockSupport.lean')
  const src=index[h.sourceKey],raw=get(src.replay_path,src.replay_sha256),off=raw.indexOf('namespace Replay')
  assert.ok(off>0);const cls=classifyStockPrelude(raw.slice(0,off));assert.equal(cls.kind,'legacy-block');assert.equal(cls.core,mixedAnchor.core)
  const helper=get(h.path,h.sha256)
  assert.equal(helper,mixedBlockSource(cls.tail),'Mixed-stock legacy support must be the exact emitted helper plus fixed audit commands')
  assert.equal(h.pinned_source_sha256,LEGACY_OFFICIAL_SHA)
  const official=get(h.pinned_source_path,h.pinned_source_sha256)
  assert.ok(official.startsWith('import Peanis.Kernel\n'))
  assert.equal(cls.tail.trim(),official.slice('import Peanis.Kernel\n'.length).trim(),'Mixed-stock helper differs from exact official pinned source')
  assert.equal(get(h.audit_report_path,h.audit_report_sha256),expectedLog(BLOCK_AUDIT_NAMES),'Mixed-stock helper audit log mismatch')
 }
 const seen=new Set(),active=new Set(),modules=new Set(),ordered=[]
 function visit(k){if(seen.has(k))return;assert.ok(Object.hasOwn(index,k)&&!active.has(k),label+' missing/cyclic dependency '+k);active.add(k);const d=index[k]
  assert.ok(Array.isArray(d.dependencyKeys)&&new Set(d.dependencyKeys).size===d.dependencyKeys.length,label+' invalid dependency keys '+k);for(const a of d.dependencyKeys)visit(a)
  const task=get(d.task_path,d.task_sha256),proof=get(d.proof_path,d.proof_sha256),replay=get(d.replay_path,d.replay_sha256),receipt=JSON.parse(get(d.evidence_path))
  assertReceiptRevision(receipt,label+' component '+k);assert.equal(receipt.theory,'pa');assert.equal(receipt.receiptSchema??null,d.receiptSchema??null);assert.equal(receipt.peanis,d.checkerRevision);assert.equal(receipt.verification.producerCommand??null,d.producerCommand??null)
  const end=replay.indexOf('\nend Replay\n');assert.ok(end>0,label+' missing Replay terminator '+k)
  assert.deepEqual(reportReplay(receipt.id,task,proof,receipt.receiptSchema?replay:replay.slice(0,end+'\nend Replay\n'.length),replay,receipt.verification,receipt.standalone),receipt,label+' receipt reconstruction '+k)
  assert.deepEqual(receipt.zeroAxiomDeclarations,d.zero_axiom_declarations,label+' zero axiom mismatch '+k)
  assert.deepEqual([receipt.sha256.task,receipt.sha256.proof,receipt.sha256.replay],[d.task_sha256,d.proof_sha256,d.replay_sha256],label+' component hashes '+k)
  const off=replay.indexOf('namespace Replay');assert.ok(off>0,label+' missing Replay block '+k)
  const ownPrelude=replay.slice(0,off),ownSHA=sha(ownPrelude);assert.equal(d.sharedPreludeSha256,ownSHA,label+' PA prelude hash mismatch '+k)
  let cls
  if(mixedAnchor){
   assert.ok(!d.preludeCompatibility,label+' mixed and historical compatibility cannot be combined '+k)
   cls=classifyStockPrelude(ownPrelude);assert.equal(cls.core,mixedAnchor.core,label+' changed exact shared PA core '+k)
   assert.equal(d.sharedCoreSha256,STOCK_CORE_SHA);assert.equal(d.receiptPreludeSha256,ownSHA)
   if(cls.kind==='checked'){assert.equal(receipt.receiptSchema,'peanis/checked-pa/v1');assert.equal(receipt.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a')}
   else{assert.ok(!receipt.receiptSchema);assert.equal(receipt.peanis,'eeb77c79c5cb80abfa709301af9cc02f0c346081')}
  }else if(ownPrelude!==prelude){
   // The sole allowed historical compatibility is the exact official
   // ReplayBlock helper added to a byte-identical legacy PA core. Pin both
   // full prelude hashes and the verbatim official helper source; arbitrary
   // prefix/suffix claims are not accepted.
   const q=d.preludeCompatibility;assert.ok(q,label+' changed PA prelude '+k)
   assert.equal(q.mode,'pinned-legacy-replayblock-prefix');assert.equal(q.anchorKey,anchors[0]);assert.equal(q.anchorPreludeSha256,preludeSHA);assert.equal(q.componentPreludeSha256,ownSHA)
   assert.equal(receipt.peanis,'eeb77c79c5cb80abfa709301af9cc02f0c346081');assert.equal(q.pinned_checker_revision,receipt.peanis)
   assert.equal(preludeSHA,'515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19');assert.equal(ownSHA,'41d63c8a5983667fa4ac313f08ca7589d32233af054705ffc0f8b1d09dcb583f')
   assert.ok(prelude.startsWith(ownPrelude)&&prelude.length>ownPrelude.length,label+' prelude is not exact strict prefix '+k)
   assert.equal(q.suffix_sha256,'8159a8094400ac35c9370789d10eb8c2687edba11c62d7859f66f45abea8f31f');const suffix=get(q.suffix_path,q.suffix_sha256);assert.equal(prelude.slice(ownPrelude.length),suffix,label+' exact helper suffix mismatch')
   assert.equal(q.pinned_source_sha256,'03e3379c04b0ab1b14dbce6705eb627713b33499bd933fdcf3072075b5b3eb21');const stock=get(q.pinned_source_path,q.pinned_source_sha256);assert.ok(stock.startsWith('import Peanis.Kernel\n'));assert.equal(suffix.trim(),stock.slice('import Peanis.Kernel\n'.length).trim(),label+' helper differs from official pinned code')
   const audit=get(q.suffix_audit_file,q.suffix_audit_sha256),log=get(q.suffix_audit_report_path,q.suffix_audit_report_sha256),names=['Peanis.ReplayBlock.exactness','Peanis.ReplayBlock.link','Peanis.ReplayBlock.finish']
   const body='import Replay\n\n'+suffix.trim();assert.ok(audit.startsWith(body));assert.equal(audit.slice(body.length).trim(),names.map(n=>'#print axioms '+n).join('\n'),label+' helper audit source mismatch');assert.equal(log,expectedLog(names),label+' helper audit dependencies')
  }else assert.ok(!d.preludeCompatibility,label+' unexpected compatibility claim for equal prelude '+k)
  const linked=get(d.linked_path,d.linked_sha256),module=basename(d.linked_path,'.lean');assert.match(module,/^[A-Za-z_][A-Za-z0-9_]*$/);assert.ok(!modules.has(module),label+' duplicate module '+module);modules.add(module)
  if(d.linked_path!==d.replay_path){
   const imports='import Replay\n'+(cls?.kind==='legacy-block'?'import LegacyBlockSupport\n':'')+'\n'
   assert.equal(linked,imports+replay.slice(off).replace(/\bReplay\b/g,module),label+' changed linked declaration '+k)
  }
  else assert.equal(linked,replay)
  let f=JSON.parse(task)[1];assert.deepEqual(f,d.conditionalFormula,label+' conditional formula mismatch '+k)
  const n=d.leadingUniversalsBeforePremises;assert.ok(Number.isSafeInteger(n)&&n>=0&&n<=4096,label+' bad universal count '+k)
  for(let i=0;i<n;i++){assert.equal(f[0],'all',label+' invalid leading universal '+k);f=f[1]}
  for(const dep of d.dependencyKeys){assert.equal(f[0],'imp',label+' missing explicit PA premise '+k);assert.deepEqual(f[1],index[dep].dischargedFormula,label+' PA antecedent mismatch '+k);f=f[2]}
  for(let i=0;i<n;i++)f=['all',f];assert.deepEqual(f,d.dischargedFormula,label+' discharged formula mismatch '+k)
  active.delete(k);seen.add(k);ordered.push(k)
 }
 visit('terminal');assert.equal(seen.size,ks.length,label+' unconnected component')
 primaryCheck(index.terminal)
 const source=get(c.formal_derivation_file,c.formal_derivation_sha256),report=get(c.formal_derivation_report_path,c.formal_derivation_report_sha256)
 validateTargetRendering(source,target)
 const formalLeaf=c.formal_derivation.split('.').at(-1),negativeLeaf=c.formal_negative_export.split('.').at(-1)
 assert.ok(source.includes('theorem '+formalLeaf+' : Derives .pa [] fullTarget')&&source.includes('theorem fullTargetExact : fullTarget = expectedFullTarget')&&source.includes('theorem fullPA :')&&source.includes('theorem '+negativeLeaf+' :'),label+' missing unconditional formal derivation and target binding')
 for(const n of [c.formal_derivation,c.formal_negative_export,c.formal_derivation.replace(/\.[^.]+$/,'.fullPA'),c.formal_derivation.replace(/\.[^.]+$/,'.fullTargetExact')]){
  assert.ok(source.includes('#print axioms '+n),label+' missing formal axiom command '+n)
  assert.ok(report.split('\n').includes(expectedLog([n]).trim()),label+' missing zero-axiom formal audit '+n)
 }
 assert.doesNotMatch(report,/depends on axioms:/,label+' nonzero formal axiom dependency')
 assert.doesNotMatch(source,/\b(?:sorry|admit|native_decide|sorryAx|Classical\.choice)\b|^\s*axiom\s/m,label+' forbidden formal proof shortcut')
 const support=c.formal_support_files??[];assert.ok(Array.isArray(support),label+' invalid formal support')
 for(const x of support){assert.ok(x.path.endsWith('.lean'),label+' invalid support module');get(x.path,x.sha256)}
 const result={index,ordered,anchor:anchors[0],target,formalDerivation:c.formal_derivation,formalNegativeExport:c.formal_negative_export,formalDerivationPath:c.formal_derivation_file,formalAuditPath:c.formal_derivation_report_path,componentIndexPath:c.component_index_path,formalSupportFiles:support,compositionPrelude:mixed??undefined,files:[...files.values()]}
 cache.set(key,result);return result
}
export function composedMetadata(r){return {kind:'formal-derivation-dag-v1',terminalReceiptIsConditional:true,unconditionalPAFormula:r.target,formalDerivation:r.formalDerivation,formalNegativeExport:r.formalNegativeExport,formalDerivationPath:r.formalDerivationPath,formalAuditPath:r.formalAuditPath,componentIndexPath:r.componentIndexPath,componentCount:r.ordered.length,anchor:r.anchor,formalSupportFiles:r.formalSupportFiles,compositionPrelude:r.compositionPrelude,components:r.ordered.map(k=>({key:k,...r.index[k],conditionalFormula:undefined,dischargedFormula:undefined})),files:r.files.map(({path,sha256})=>({path,sha256}))}}

// Rebuild the complete composition from exact source texts, not merely the
// conditional terminal receipt. The anchor is the one self-contained Replay;
// all other linked blocks share its very same PA syntax and derivation types.
export async function replayComposedProof(metadata,artifacts){
 assert.equal(metadata.kind,'formal-derivation-dag-v1')
 assert.match(await runAsync('lean',['--version']),/version 4\.33\.1,/)
 const texts=new Map(artifacts.map(a=>[a.path,a.text]))
 for(const f of metadata.files){assert.ok(texts.has(f.path),'Missing composition artifact '+f.path);assert.equal(sha(texts.get(f.path)),f.sha256,'Composition artifact changed '+f.path)}
 const parent=resolve(here('.work'));mkdirSync(parent,{recursive:true});const work=mkdtempSync(join(parent,'composed-pa-replay-'))
 const names=new Set(),checks=[]
 const compile=async(path,axioms=[],isAnchor=false,expectedReport=null)=>{
  const name=basename(path);assert.match(name,/^[A-Za-z_][A-Za-z0-9_]*\.lean$/);assert.ok(!names.has(name),'Repeated composition module '+name);names.add(name)
  writeFileSync(join(work,name),texts.get(path),{flag:'wx'})
  const out=await runAsync('lean',['--root=.','-o',name.replace(/\.lean$/,'.olean'),name],{cwd:work,env:{...process.env,LEAN_PATH:isAnchor?'':work,LEAN_SRC_PATH:''},timeout:1800000})
  assert.doesNotMatch(out,/depends on axioms:/,'Nonzero dependencies in '+name)
  for(const n of axioms)assert.ok(out.includes(expectedLog([n]).trim()),'Missing stock zero-axiom proof '+n)
  if(expectedReport!==null){for(const ln of expectedReport.trim().split('\n'))assert.ok(out.includes(ln),'Formal audit output missing '+ln)}
  return {module:name,zeroAxiomDeclarations:axioms,ok:true}
 }
 try{
  const anchor=metadata.components.find(c=>c.key===metadata.anchor);assert.ok(anchor&&anchor.linked_path===anchor.replay_path)
  for(const c of metadata.components.filter(x=>x.preludeCompatibility)){
   const q=c.preludeCompatibility,d=join(work,'official-prefix-'+c.key);mkdirSync(d)
   writeFileSync(join(d,'Replay.lean'),texts.get(c.replay_path),{flag:'wx'})
   const canonical=await runAsync('lean',['--root=.','-o','Replay.olean','Replay.lean'],{cwd:d,env:{...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},timeout:1800000})
   for(const n of c.zero_axiom_declarations)assert.ok(canonical.includes(expectedLog([n]).trim()),'Legacy prefix replay missing zero audit '+n)
   assert.doesNotMatch(canonical,/depends on axioms:/)
   writeFileSync(join(d,'ReplayBlockSuffix.lean'),texts.get(q.suffix_audit_file),{flag:'wx'})
   const audit=await runAsync('lean',['--root=.','ReplayBlockSuffix.lean'],{cwd:d,env:{...process.env,LEAN_PATH:d,LEAN_SRC_PATH:''},timeout:1800000})
   assert.equal(audit,texts.get(q.suffix_audit_report_path),'Independent pinned legacy helper audit differs')
   checks.push({module:'ReplayBlockSuffix.lean',kind:'pinned-legacy-core-prefix-compatibility',ok:true})
  }
  checks.push(await compile(anchor.linked_path,anchor.zero_axiom_declarations,true))
  if(metadata.compositionPrelude!==undefined){
   assert.equal(metadata.compositionPrelude.kind,'stock-core-v1')
   const h=metadata.compositionPrelude.legacyBlock;assert.equal(basename(h.path),'LegacyBlockSupport.lean')
   const src=metadata.components.find(c=>c.key===h.sourceKey);assert.ok(src)
   const anchorText=texts.get(anchor.replay_path),srcText=texts.get(src.replay_path),anchorOff=anchorText.indexOf('namespace Replay'),srcOff=srcText.indexOf('namespace Replay')
   assert.ok(anchorOff>0&&srcOff>0)
   const ap=classifyStockPrelude(anchorText.slice(0,anchorOff)),lp=classifyStockPrelude(srcText.slice(0,srcOff))
   assert.equal(ap.kind,'checked');assert.equal(lp.kind,'legacy-block');assert.equal(ap.core,lp.core)
   assert.equal(texts.get(h.path),mixedBlockSource(lp.tail))
   const official=texts.get(h.pinned_source_path);assert.equal(sha(official),LEGACY_OFFICIAL_SHA);assert.equal(lp.tail.trim(),official.slice('import Peanis.Kernel\n'.length).trim())
   assert.equal(texts.get(h.audit_report_path),expectedLog(BLOCK_AUDIT_NAMES))
   for(const c of metadata.components){
    const raw=texts.get(c.replay_path),off=raw.indexOf('namespace Replay');assert.ok(off>0)
    const cls=classifyStockPrelude(raw.slice(0,off));assert.equal(cls.core,ap.core)
    if(c.key!==metadata.anchor){
     const m=basename(c.linked_path,'.lean'),imports='import Replay\n'+(cls.kind==='legacy-block'?'import LegacyBlockSupport\n':'')+'\n'
     assert.equal(texts.get(c.linked_path),imports+raw.slice(off).replace(/\bReplay\b/g,m))
    }
   }
   checks.push(await compile(h.path,BLOCK_AUDIT_NAMES,false,texts.get(h.audit_report_path)))
  }
  const linked=metadata.components.filter(c=>c.key!==metadata.anchor),results=new Array(linked.length)
  // Nonanchor blocks are already byte-validated against the canonical replay
  // with its namespace renamed. Only parallelize the strict single-anchor
  // import shape. Formal support and the discharged target remain ordered.
  const prefix='import Replay\n\n',mixedPrefix='import Replay\nimport LegacyBlockSupport\n\n',independent=linked.every(c=>{
   const source=texts.get(c.linked_path)
   const p=metadata.compositionPrelude!==undefined&&source.startsWith(mixedPrefix)?mixedPrefix:prefix
   return source.startsWith(p)&&!/^\s*(?:public\s+)?import\s/m.test(source.slice(p.length))
  })
  const requested=Number(process.env.PEANLIB_COMPOSED_JOBS??1)
  assert.ok(Number.isSafeInteger(requested)&&requested>=1&&requested<=4,'PEANLIB_COMPOSED_JOBS must be 1..4')
  let next=0,firstError=null
  async function lane(){while(!firstError&&next<linked.length){
   const i=next++,c=linked[i],m=basename(c.linked_path,'.lean')
   try{results[i]=await compile(c.linked_path,c.zero_axiom_declarations.map(n=>n.replace(/^Replay\./,m+'.')))}catch(e){firstError??=e}
  }}
  // Settle every started child before rethrowing or cleaning the workdir.
  await Promise.all(Array.from({length:Math.min(linked.length,independent?requested:1)},lane))
  if(firstError)throw firstError
  checks.push(...results)
  for(const s of metadata.formalSupportFiles??[])checks.push(await compile(s.path))
  checks.push(await compile(metadata.formalDerivationPath,[metadata.formalDerivation,metadata.formalNegativeExport],false,texts.get(metadata.formalAuditPath)))
  return {ok:true,newKernelCheck:true,newStandaloneCheck:true,composedDerivation:true,componentCount:metadata.componentCount,checks}
 }finally{assert.ok(resolve(work).startsWith(parent+sep),'Unsafe composed replay cleanup');rmSync(work,{recursive:true,force:true})}
}