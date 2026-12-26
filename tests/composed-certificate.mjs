import assert from 'node:assert/strict'
import {mkdtempSync,mkdirSync,readFileSync,rmSync} from 'node:fs'
import {join,resolve,sep} from 'node:path'
import {here,read,sha,json} from '../tools/environment.mjs'
import {validateComposedCertificate,validateTargetRendering} from '../tools/composed-certificate.mjs'
import {sourceCertificate,exportSourceCertificate} from '../tools/source-certificate.mjs'

const name='ZMod.euler_criterion',entry=json('sources/scope-evidence.json').entries.find(e=>e.source===name)
assert.ok(entry,'Expected actual composite certificate source')
const c=entry.paCertificate,r=validateComposedCertificate(c)
assert.throws(()=>validateTargetRendering(read(c.formal_derivation_file),['=',0,0]),/target rendering does not match/);
assert.equal(r.ordered.length,8);assert.equal(r.ordered.at(-1),'terminal');assert.equal(r.formalDerivation,'Peanlib.QuadraticLinks.fullDerivation')
for(const [key,value] of [['component_index_sha256','0'.repeat(64)],['formal_derivation_sha256','0'.repeat(64)],['formal_derivation_report_sha256','0'.repeat(64)],['composedArithmeticStatement','["bot"]']])assert.throws(()=>validateComposedCertificate({...c,[key]:value}),/Composed PA certificate/)
const index=JSON.parse(read(c.component_index_path));index.terminal.dependencyKeys.reverse();const altered=JSON.stringify(index)+'\n'
assert.throws(()=>validateComposedCertificate({...c,component_index_sha256:sha(altered)},{readText:p=>p===c.component_index_path?altered:read(p)}),/PA antecedent mismatch/)
const cyclic=JSON.parse(read(c.component_index_path));cyclic.cutoffproduct.dependencyKeys=['terminal'];const cyc=JSON.stringify(cyclic)+'\n'
assert.throws(()=>validateComposedCertificate({...c,component_index_sha256:sha(cyc)},{readText:p=>p===c.component_index_path?cyc:read(p)}),/cyclic dependency/)
const full=sourceCertificate(name,'full'),summary=sourceCertificate(name)
assert.equal(summary.composedProof.terminalReceiptIsConditional,true)
assert.equal(summary.composedProof.componentCount,8);assert.equal(summary.composedProof.formalDerivation,r.formalDerivation)
assert.deepEqual(summary.composedProof.unconditionalPAFormula,r.target)
assert.notDeepEqual(summary.task[1],r.target,'Terminal receipt must remain identified as conditional')
assert.ok(full.artifactText.composition.some(a=>a.path===c.formal_derivation_file))
for(const a of full.artifactText.composition)assert.equal(sha(a.text),a.sha256)
const parent=resolve(here('.work'));mkdirSync(parent,{recursive:true});const root=mkdtempSync(join(parent,'composed-certificate-test-')),out=join(root,'export')
try{const bundle=exportSourceCertificate(name,out);for(const a of full.artifactText.composition){const rel='composition/'+a.path;assert.ok(bundle.exportedFiles.includes(rel));assert.equal(readFileSync(join(out,rel),'utf8'),a.text)}}finally{assert.ok(root.startsWith(parent+sep));rmSync(root,{recursive:true,force:true})}
console.log('Actual composed PA proof validates all eight canonical receipts, antecedents, shared prelude and zero-axiom formal target; tampering rejected and full export retains every composition artifact.')

const projection=json('sources/scope-evidence.json').entries.find(e=>e.source==='Nat.xgcd_val')
assert.ok(projection,'Expected actual legacy projected proof')
const projected=validateComposedCertificate(projection.paCertificate)
assert.equal(projected.ordered.length,2);assert.equal(projected.anchor,'trace')
assert.equal(projected.index.terminal.preludeCompatibility.mode,'pinned-legacy-replayblock-prefix')
const q=projection.paCertificate,idx=JSON.parse(read(q.component_index_path));idx.terminal.preludeCompatibility.suffix_sha256='0'.repeat(64);const fake=JSON.stringify(idx)+'\n'
assert.throws(()=>validateComposedCertificate({...q,component_index_sha256:sha(fake)},{readText:p=>p===q.component_index_path?fake:read(p)}),/Expected values to be strictly equal/)
const digits=json('sources/scope-evidence.json').entries.find(e=>e.source==='Choose.lucas_theorem_nat')
assert.ok(digits);assert.equal(validateComposedCertificate(digits.paCertificate).ordered.length,2)
const auditOnly=json('survey/lucas-scale-formal-proof/certificate.json');assert.equal(validateComposedCertificate(auditOnly).ordered.length,2)
console.log('Published-prefix compatibility, actual paired target, and linked Lucas consequence proofs passed.')

const bertrand=json('sources/scope-evidence.json').entries.find(e=>e.source==='Nat.exists_prime_lt_and_le_two_mul')
assert.ok(bertrand,'Expected fully discharged mixed-stock Bertrand')
const bc=bertrand.paCertificate,br=validateComposedCertificate(bc),mix=bc.compositionPrelude
assert.equal(br.ordered.length,13);assert.equal(br.anchor,'product')
assert.equal(br.formalDerivation,'BertrandFormal.fullDerivation')
assert.deepEqual(br.target,JSON.parse(read('survey/bertrand-postulate-exact/generator/expected-full-target.json')))
assert.equal(mix.kind,'stock-core-v1')
assert.throws(()=>validateComposedCertificate({compositionPrelude:mix}),/missing/)
const changeMix=(change,readText=read)=>{const m=structuredClone(mix);change(m);return validateComposedCertificate({...bc,compositionPrelude:m},{readText})}
assert.throws(()=>changeMix(m=>m.coreSha256='0'.repeat(64)))
assert.throws(()=>changeMix(m=>m.legacyBlock.sourceKey='product'))
const helper=mix.legacyBlock.path,forgedHelper=read(helper)+'\n-- forged helper\n'
assert.throws(()=>changeMix(m=>m.legacyBlock.sha256=sha(forgedHelper),p=>p===helper?forgedHelper:read(p)),/exact emitted helper/)
const audit=mix.legacyBlock.audit_report_path,forgedAudit=read(audit)+'forged line\n'
assert.throws(()=>changeMix(m=>m.legacyBlock.audit_report_sha256=sha(forgedAudit),p=>p===audit?forgedAudit:read(p)),/helper audit log mismatch/)
assert.throws(()=>changeMix(m=>m.legacyBlock.pinned_source_sha256='0'.repeat(64)))
const bi=JSON.parse(read(bc.component_index_path));bi.case32.dependencyKeys=[];const omitted=JSON.stringify(bi)+'\n'
assert.throws(()=>validateComposedCertificate({...bc,component_index_sha256:sha(omitted)},{readText:p=>p===bc.component_index_path?omitted:read(p)}))
const changed=JSON.parse(read(bc.component_index_path));changed.case33.sharedCoreSha256='0'.repeat(64);const changedText=JSON.stringify(changed)+'\n'
assert.throws(()=>validateComposedCertificate({...bc,component_index_sha256:sha(changedText)},{readText:p=>p===bc.component_index_path?changedText:read(p)}))
const bfull=sourceCertificate(bertrand.source,'full')
assert.equal(bfull.composedProof.componentCount,13)
assert.deepEqual(bfull.composedProof.compositionPrelude,mix)
assert.ok(bfull.artifactText.composition.some(v=>v.path===helper&&v.sha256===mix.legacyBlock.sha256))
assert.ok(bfull.artifactText.composition.some(v=>v.path===audit&&v.sha256===mix.legacyBlock.audit_report_sha256))
assert.ok(bfull.artifactText.composition.some(v=>v.path===mix.legacyBlock.pinned_source_path&&v.sha256===mix.legacyBlock.pinned_source_sha256))
for(const v of bfull.artifactText.composition)assert.equal(sha(v.text),v.sha256)
console.log('All 13 actual mixed-stock Bertrand components and unconditional target validated; altered core, official helper, audit, antecedent and partial markers rejected.')
