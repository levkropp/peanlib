// Supplementary proof evidence is independent of the scanner's canonical port
// ledger. Every source name is checked and de-duplicated against that ledger.
import assert from 'node:assert/strict'
import {dirname} from 'node:path'
import {json,read,sha,pin} from './environment.mjs'
import {reportReplay,expectedLog,assertReceiptRevision} from './records.mjs'
import {sourceName} from '../survey/bridges.mjs'
import {validateComposedCertificate} from './composed-certificate.mjs'
const normalized=p=>p.replaceAll('\\','/')
// Direct exact imports save a theorem at the original axiom-free type.
// A normalized exact import saves an axiom-free definitionally equal theorem,
// then freshly checks a typed assignment at the original type. Its original
// type's axiom-bearing spelling must never be reported as dependency-free.
const namesIn=xs=>Array.isArray(xs)&&xs.every(x=>typeof x==='string'&&x.trim()===x&&x.length>0)&&new Set(xs).size===xs.length
function freshReportPath(e,n){
 const path=Object.hasOwn(e,'fresh_import_report_path'),hash=Object.hasOwn(e,'fresh_import_report_sha256')
 assert.equal(path,hash,n+' fresh import report requires both path and hash')
 if(!path)return null
 assert.ok(typeof e.fresh_import_report_path==='string'&&e.fresh_import_report_path.trim()===e.fresh_import_report_path&&e.fresh_import_report_path.length>0,n+' invalid fresh import report path')
 assert.match(e.fresh_import_report_sha256,/^[a-f0-9]{64}$/,n+' invalid fresh import report hash')
 return e.fresh_import_report_path
}
// Older clean host theorems use declaration binders (e.g. theorem t
// (n : PNat) : ... := ...), rather than spelling the full forall after
// the colon. Recover that exact binder/type header without touching the
// stored theorem, accepting only balanced, explicit declaration binders.
export function normalizedTypeForDeclaration(comparison,theorem){
 const name=theorem.split('.').at(-1)
 const escaped=name.replace(/[.*+?^\${}()|[\]\\]/g,'\\$&')
 const starts=[...comparison.matchAll(new RegExp('^theorem '+escaped+'(?=\\s)','gm'))]
 assert.equal(starts.length,1,'Missing or ambiguous saved theorem declaration '+theorem)
 const tail=comparison.slice(starts[0].index+starts[0][0].length)
 const brackets={'(':')','{':'}','[':']','⦃':'⦄','⟨':'⟩'}
 const close=new Set(Object.values(brackets)),stack=[]
 let colon=-1,end=-1
 for(let i=0;i<Math.min(tail.length,16384);i++){
  const ch=tail[i]
  if(Object.hasOwn(brackets,ch))stack.push(brackets[ch])
  else if(close.has(ch))assert.equal(stack.pop(),ch,'Unbalanced normalized theorem declaration')
  else if(!stack.length&&ch===':'){
   if(tail[i+1]==='='){end=i;break}
   if(colon<0)colon=i
  }
 }
 assert.ok(colon>=0&&end>colon,'No explicit saved theorem type '+theorem)
 const binders=tail.slice(0,colon).trim(),body=tail.slice(colon+1,end).trim()
 assert.ok(body,'Empty saved theorem type')
 if(!binders)return body
 let nesting=[]
 for(const ch of binders){
  if(Object.hasOwn(brackets,ch))nesting.push(brackets[ch])
  else if(close.has(ch))assert.equal(nesting.pop(),ch,'Unbalanced saved theorem binders')
  else if(!nesting.length)assert.match(ch,/\s/,'Unsupported nonexplicit saved theorem binder')
 }
 assert.equal(nesting.length,0)
 return '∀ '+binders+', '+body
}

// Numeric components of private theorem names are Lean.Name.num, not
// string components in a quoted dotted identifier. Check the actual emitted
// constructor, exact runtime spelling guard, and the source/proof lookups in
// the same fresh audit block. Ignore comments rather than accepting a quote
// in a historical diagnostic or comment as proof of the source identity.
function withoutLeanComments(code){
 let out='',depth=0,str=false,escaped=false,lineComment=false
 for(let i=0;i<code.length;i++){
  const c=code[i],d=code[i+1]
  if(lineComment){if(c==='\n'){lineComment=false;out+='\n'}else out+=' ';continue}
  if(depth){
   if(c==='/'&&d==='-'){depth++;out+='  ';i++}
   else if(c==='-'&&d==='/'){depth--;out+='  ';i++}
   else out+=c==='\n'?'\n':' '
   continue
  }
  if(str){out+=c;if(escaped)escaped=false;else if(c==='\\')escaped=true;else if(c==='"')str=false;continue}
  if(c==='"'){str=true;out+=c}
  else if(c==='/'&&d==='-'){depth=1;out+='  ';i++}
  else if(c==='-'&&d==='-'){lineComment=true;out+='  ';i++}
  else out+=c
 }
 assert.equal(depth,0,'Unterminated Lean block comment')
 return out
}
export function explicitNumericSourceReference(fresh,name,theorem){
 const canonical=sourceName(name),parts=name.split('.'),i=parts.findIndex(s=>/^\d+$/.test(s))
 assert.ok(i>0,'Expected numeric source name')
 const expressions=new Set([canonical])
 // Equivalent actual Name constructors with an ordinary ASCII quoted
 // prefix, as emitted by the grouped cloud source checker.
 const prefix=parts.slice(0,i).join('.')
 if(/^[A-Za-z_][A-Za-z0-9_.']*$/.test(prefix)){
  let alt='`'+prefix
  for(const segment of parts.slice(i))alt=/^\d+$/.test(segment)
   ?'(Name.num '+alt+' '+segment+')':'(Name.str '+alt+' '+JSON.stringify(segment)+')'
  expressions.add(alt)
  expressions.add(alt.slice(1,-1))
 }
 const lines=withoutLeanComments(fresh).split('\n').map(s=>s.trim()).filter(Boolean)
 for(let j=0;j<lines.length;j++){
  if(![...expressions].some(x=>lines[j]==='let source := '+x))continue
  const guard=lines[j+1]??''
  const guardStarts=[
   'unless source.toString == '+JSON.stringify(name)+' do throwError ',
   'unless ("\u0060" ++ source.toString) == '+JSON.stringify('`'+name)+' do throwError '
  ]
  if(!guardStarts.some(x=>guard.startsWith(x)))continue
  let k=j+2;while(k<lines.length&&!/^run_cmd\b|^let source :=/.test(lines[k]))k++
  const block=lines.slice(j+2,k)
  if(!block.some(l=>l==='let proof := `'+theorem||l==='let proof := ``'+theorem))continue
  if(!block.some(l=>/\benv\.find\? source\b|\bgetConstInfo source\b/.test(l)))continue
  if(!block.some(l=>/\benv\.find\? proof\b|\bgetConstInfo proof\b/.test(l)))continue
  return true
 }
 return false
}

export function auditExactMode(entry,comparison,fresh,freshReport){
 // This direct-input API always hashes the supplied actual bytes itself.
 return auditExactModeInternal(entry,comparison,fresh,freshReport)
}
function auditExactModeInternal(entry,comparison,fresh,freshReport,comparisonDigest){
 const c=entry.paCertificate,e=c.exact_import,n=entry.source,reportPath=freshReportPath(e,n)
 assert.equal(e.kernel,true,n+' missing exact kernel audit')
 assert.equal(e.fresh_import,true,n+' missing fresh exact import audit')
 assert.deepEqual(e.axioms,[],n+' saved theorem axioms')
 assert.deepEqual(e.additional_premises,[],n+' additional premises')
 assert.equal(comparisonDigest===undefined?sha(comparison):comparisonDigest,e.comparison_sha256,n+' comparison hash mismatch')
 assert.equal(sha(fresh),e.fresh_import_sha256,n+' fresh import hash mismatch')
 const numericSource=n.split('.').some(s=>/^\d+$/.test(s))
 if(numericSource)assert.ok(explicitNumericSourceReference(fresh,n,e.theorem),n+' fresh artifact does not bind exact numeric source and saved theorem')
 // The fresh normalized typed-let artifact cannot be silently relabeled as
 // a legacy raw source declaration merely by removing its metadata fields.
 const typedLet=/\bExpr\.letE\b/.test(fresh)
 const normalized=entry.normalized===true||e.normalized===true||entry.normalizedType!==undefined||e.normalized_type!==undefined||
   e.fresh_check_kind==='kernel_defeq_typed_let'||typedLet||
   (entry.mathlibTypeAxioms?.length??0)>0||(e.source_type_axioms?.length??0)>0
 if(!normalized){
  assert.equal(reportPath,null,n+' normalized fresh import report supplied for a direct record')
  assert.ok(entry.normalized===undefined||entry.normalized===false,n+' invalid direct normalization flag')
  assert.ok(e.normalized===undefined||e.normalized===false,n+' invalid direct normalized flag')
  assert.ok(e.fresh_check_kind===undefined||e.fresh_check_kind==='raw_source_declaration',n+' unknown direct fresh check kind')
  for(const xs of [entry.mathlibTypeAxioms,e.source_type_axioms])if(xs!==undefined)assert.deepEqual(xs,[],n+' unexpected direct source dependencies')
  return
 }
 assert.equal(entry.normalized,true,n+' missing normalized entry flag')
 assert.equal(e.normalized,true,n+' missing normalized exact flag')
 assert.equal(e.fresh_check_kind,'kernel_defeq_typed_let',n+' normalized fresh check kind')
 assert.ok(namesIn(entry.mathlibTypeAxioms)&&entry.mathlibTypeAxioms.length>0,n+' missing source type axiom dependencies')
 assert.ok(namesIn(e.source_type_axioms)&&e.source_type_axioms.length>0,n+' missing exact source type axiom dependencies')
 assert.deepEqual([...entry.mathlibTypeAxioms].sort(),[...e.source_type_axioms].sort(),n+' normalized source dependencies disagree')
 assert.ok(typeof entry.normalizedType==='string'&&entry.normalizedType.trim().length>0,n+' missing normalized type')
 assert.equal(e.normalized_type,entry.normalizedType,n+' normalized type disagrees')
 assert.equal(entry.bridgeKernelChecked,true,n+' normalized bridge kernel audit missing')
 assert.deepEqual(entry.bridgeAxioms,[],n+' normalized bridge axioms')
 assert.deepEqual(c.exact_comparison_test_axioms,[],n+' normalized comparison axioms')
 assert.equal(entry.bridge,e.theorem,n+' normalized bridge theorem disagrees')
 assert.equal(entry.bridgeFile,e.comparison_path,n+' normalized bridge path disagrees')
 assert.equal(entry.bridgeSHA256,e.comparison_sha256,n+' normalized bridge hash disagrees')
 const theorem=e.theorem.split('.').at(-1)
 assert.ok(comparison.includes('theorem '+theorem+' : '+e.normalized_type+' :=')||normalizedTypeForDeclaration(comparison,e.theorem)===e.normalized_type,n+' normalized theorem type not in comparison artifact')
 assert.ok(typedLet&&fresh.includes('Kernel.isDefEq')&&fresh.includes('Kernel.check')&&fresh.includes('collectAxioms')&&fresh.includes('raw.type'),n+' normalized fresh artifact missing kernel typed assignment or dependency audit')
 if(!numericSource)assert.ok(fresh.includes('`'+n)&&fresh.includes('`'+e.theorem),n+' normalized fresh artifact does not reference exact source and saved theorem')
 if(reportPath){
  assert.equal(typeof freshReport,'string',n+' missing fresh import report')
  assert.equal(sha(freshReport),e.fresh_import_report_sha256,n+' fresh import report hash mismatch')
  // The normalized audit prints the complete raw source dependency array,
  // followed by the exact saved theorem's independent zero-axiom report.
  // Match all output bytes, including the final newline: no skipped lines,
  // unrelated theorem names, extra diagnostics, or hidden dependencies.
  assert.equal(freshReport,JSON.stringify(e.source_type_axioms)+'\n'+expectedLog([e.theorem]),n+' fresh import report does not match source dependencies and saved theorem')
 }else assert.equal(freshReport,undefined,n+' unexpected fresh import report without metadata')
}
// Per-invocation only, just like the existing receipt audit cache. Read
// and hash actual shared host files once within a synchronous frozen-tree
// audit. The cached digest is computed from the bytes, never from a row's
// expected digest, and EVERY row still checks its expectation and its own
// fresh type/report artifacts. Unique fresh/report files are not cached.
function sharedHostArtifacts(ledger){
 const comparisons=new Map(),uses=new Map()
 const inc=(m,p)=>{if(typeof p==='string')m.set(p,(m.get(p)??0)+1)}
 for(const entry of ledger.entries){
  const e=entry.paCertificate?.exact_import
  if(entry.sourceKind!=='theorem'||!e)continue
  inc(comparisons,e.comparison_path);inc(uses,e.comparison_path)
  if(e.normalized)for(const d of (Array.isArray(entry.bridgeDependencies)?entry.bridgeDependencies:[]))inc(uses,d?.path)
 }
 const texts=new Map(),digests=new Map(),maxTextBytes=16*1024*1024
 let textBytes=0
 function comparison(p){
  const hit=texts.get(p)
  if(hit){texts.delete(p);texts.set(p,hit);return hit}
  const text=read(p),digest=sha(text),bytes=Buffer.byteLength(text,'utf8')
  const value={text,digest,bytes}
  if((uses.get(p)??0)>1)digests.set(p,digest)
  if((comparisons.get(p)??0)>1&&bytes<=maxTextBytes){
   while(textBytes+bytes>maxTextBytes){const [k,v]=texts.entries().next().value;texts.delete(k);textBytes-=v.bytes}
   texts.set(p,value);textBytes+=bytes
  }
  return value
 }
 function dependencyDigest(p){
  const hit=digests.get(p);if(hit!==undefined)return hit
  const digest=sha(read(p));if((uses.get(p)??0)>1)digests.set(p,digest);return digest
 }
 return {comparison,dependencyDigest}
}
export function supplementalCoverage(catalog,compared,translated,ledger=json('sources/scope-evidence.json')){
  assert.equal(ledger.mathlibRevision,catalog.manifest.revision)
  assert.equal(ledger.leanVersion,'4.33.1')
  const sourceNames=new Map(),ambiguous=new Set()
  for(const {path,decls}of catalog.files.values())for(const [name,line,kind]of decls)if(kind==='t'){
    if(sourceNames.has(name))ambiguous.add(name)
    sourceNames.set(name,{path,line})
  }
  const seen=new Set(),exact=[],pending=[],auditedReceipts=new Map(),compositions=new Map(),host=sharedHostArtifacts(ledger)
  for(const entry of ledger.entries){
    if(entry.sourceKind!=='theorem'||!entry.paCertificate)continue
    const name=entry.source,c=entry.paCertificate
    assert.ok(!seen.has(name)&&sourceNames.has(name)&&!ambiguous.has(name),'Unknown or duplicate supplementary source '+name);seen.add(name)
    const base=normalized(dirname(c.evidence_path)),taskPath=c.task_path??base+'/task.json',proofPath=c.proof_path??base+'/proof.json',replayPath=c.replay_path??base+'/Replay.lean'
    // One exact byte-for-byte artifact reference may serve multiple source
    // types. Audit that receipt once in this invocation, keyed by ALL four
    // artifact paths; still verify each source's claimed hashes and its
    // separate exact-import proof/report below. No persistent cache.
    const key=JSON.stringify([c.evidence_path,taskPath,proofPath,replayPath])
    let receipt=auditedReceipts.get(key)
    if(!receipt){
      receipt=json(c.evidence_path)
      const task=read(taskPath),proof=read(proofPath),replay=read(replayPath)
      const end='\nend Replay\n',pos=replay.indexOf(end);assert.ok(pos>0,name+' missing replay terminator')
      assert.deepEqual(reportReplay(receipt.id,task,proof,replay.slice(0,pos+end.length),replay,receipt.verification,receipt.standalone),receipt,name+' proof receipt mismatch')
      auditedReceipts.set(key,receipt)
    }
    assertReceiptRevision(receipt,name);assert.equal(receipt.theory,'pa');assert.equal(receipt.sha256.task,c.task_sha256);assert.equal(receipt.sha256.proof,c.proof_sha256);assert.equal(receipt.sha256.replay,c.replay_sha256)
    const composition=validateComposedCertificate(c,{cache:compositions})
    const e=c.exact_import
    const row={name,...sourceNames.get(name),task:receipt.sha256.task,taskPath,proofPath,replayPath,evidencePath:c.evidence_path,exact:e??null,...(composition?{composedProof:{componentCount:composition.ordered.length,formalDerivationPath:composition.formalDerivationPath}}:{})}
    if(composition)assert.ok(e,'Composed certificate requires recorded exact source proof '+name)
    if(e){
      const reportPath=freshReportPath(e,name)
      const comparison=host.comparison(e.comparison_path)
      auditExactModeInternal(entry,comparison.text,read(e.fresh_import_path),reportPath?read(reportPath):undefined,comparison.digest)
      if(e.normalized)for(const dependency of entry.bridgeDependencies??[]){
        assert.deepEqual(dependency.axioms,[],name+' normalized bridge support axioms')
        assert.equal(host.dependencyDigest(dependency.path),dependency.sha256,name+' normalized bridge support hash mismatch')
      }
      if(!compared.has(name))exact.push(row)
    }else if(!compared.has(name)&&!translated.has(name))pending.push(row)
  }
  return {exact,pending}
}

// These are source-name sets, not counts of certificates. A supplemental exact
// proof can close a comparison whose older canonical translation stays on record.
export function combinedCoverage(targets,compared,translated,supplemental){
 const exact=new Set([...compared.keys(),...supplemental.exact.map(r=>r.name)])
 const pending=new Set([...translated.keys(),...supplemental.pending.map(r=>r.name)])
 for(const name of exact)pending.delete(name)
 const directOpen=[...targets.keys()].filter(name=>!exact.has(name)&&!pending.has(name))
 return {totalVerified:exact.size,totalAwaitingMatch:pending.size,totalDirectAwaitingProof:directOpen.length}
}
