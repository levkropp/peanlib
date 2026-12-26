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
