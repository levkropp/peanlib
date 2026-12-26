// The complete range factorization PA certificate is referenced from the
// already independently checked full Bertrand packet; no receipt rewriting.
import fs from 'node:fs'
import assert from 'node:assert/strict'
import {sha} from '../../tools/environment.mjs'
import {normalizedTypeForDeclaration,auditExactMode} from '../../tools/scope-coverage.mjs'
const base='survey/bertrand-support-exact/evidence/',prior='survey/bertrand-postulate-exact/evidence/support/'
const read=p=>fs.readFileSync(p,'utf8'),json=p=>JSON.parse(read(p)),hf=p=>sha(read(p)),dep=p=>({path:p,sha256:hf(p),axioms:[]})
const ledger=json('sources/scope-evidence.json'),task=json(prior+'task.json'),receipt=json(prior+'evidence.json')
const old=ledger.entries.find(e=>e.source==='Nat.prod_pow_factorization_choose');assert.ok(old)
const cmp=read(base+'BertrandSupportExact.lean'),file=base+'FreshBertrand_support.lean',log=base+'FreshBertrand_support.log',fresh=read(file),report=read(log),raw=JSON.parse(report.split('\n')[0])
const source='centralBinom_factorization_small',theorem='Peanlib.BertrandSupportExact.centralBinom_factorization_small'
assert.ok(!ledger.entries.some(e=>e.source===source))
assert.ok(report.includes(`'${theorem}' does not depend on any axioms\n`))
const exactReplay=read(prior+'Replay.lean').replace(/\bPeanis\b/g,'BertrandSupportKernel').replace(/\bPeanisMeta\b/g,'BertrandSupportMeta').replace(/\bReplay\b/g,'BertrandSupportReplay')
assert.equal(read(base+'BertrandSupportReplay.lean'),exactReplay)
const deps=new Map(old.bridgeDependencies.filter(d=>!d.path.endsWith('/FactorizationRangeReplay.lean')&&!d.path.startsWith('survey/nat-factorization-range-product-exact/Replay.lean')).map(d=>[d.path,d]))
for(const p of [prior+'Replay.lean',base+'BertrandSupportReplay.lean',base+'BertrandSupportBase.lean'])deps.set(p,dep(p))
assert.equal(receipt.sha256.task,hf(prior+'task.json'));assert.equal(receipt.sha256.proof,hf(prior+'proof.json'));assert.equal(receipt.sha256.replay,hf(prior+'Replay.lean'))
const ty=normalizedTypeForDeclaration(cmp,theorem)
const e={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:ty,encodingRoute:'complete-PA-central-binomial-small-prime-range-factorization',arithmeticStatement:JSON.stringify(task[1]),bridge:theorem,bridgeFile:base+'BertrandSupportExact.lean',bridgeSHA256:hf(base+'BertrandSupportExact.lean'),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[...deps.values()],paCertificate:{evidence_path:prior+'evidence.json',task_path:prior+'task.json',proof_path:prior+'proof.json',replay_path:prior+'Replay.lean',task_sha256:receipt.sha256.task,proof_sha256:receipt.sha256.proof,replay_sha256:receipt.sha256.replay,zero_axiom_declarations:receipt.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:base+'BertrandSupportExact.lean',comparison_sha256:hf(base+'BertrandSupportExact.lean'),fresh_import_path:file,fresh_import_sha256:hf(file),fresh_import_report_path:log,fresh_import_report_sha256:hf(log),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty}}}
auditExactMode(e,cmp,fresh,report)
fs.writeFileSync(base+'ledger.json',JSON.stringify({...ledger,entries:[e]},null,2)+'\n')
console.log('PASS exact PA bounded central-binomial factorization original source')
