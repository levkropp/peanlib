// Run in the actual Peanlib checkout after all stock linked modules,
// BertrandFormal and fresh original source imports have completed.
// No report or successful verification metadata is fabricated by this script.
import fs from 'node:fs'
import assert from 'node:assert/strict'
import {sha} from '../../tools/environment.mjs'
import {normalizedTypeForDeclaration,auditExactMode} from '../../tools/scope-coverage.mjs'
import {validateComposedCertificate} from '../../tools/composed-certificate.mjs'
const base='survey/bertrand-postulate-exact/evidence/'
const read=p=>fs.readFileSync(p,'utf8'),json=p=>JSON.parse(read(p)),hf=p=>sha(read(p)),dep=p=>({path:p,sha256:hf(p),axioms:[]})
const ledger=json('sources/scope-evidence.json'),index=json(base+'component-index.json'),mixed=json(base+'composition-prelude.json')
const term=index.terminal,receipt=json(term.evidence_path),task=json(term.task_path)
const cmp=read(base+'BertrandExact.lean'),formal=read(base+'BertrandFormal.lean'),formalLog=read(base+'BertrandFormal.log')
for(const n of ['case32Derivation','mainDerivation','mainTargetExact','mainNegative','fullDerivation','fullTargetExact','fullPA','exportedNegative'])
 assert.ok(formalLog.includes(`'BertrandFormal.${n}' does not depend on any axioms\n`))
assert.doesNotMatch(formalLog,/depends on axioms:/)
const prior='survey/nat-kummer-factorization-exact/val/'
const deps=new Map()
for(const p of ['KummerValReplay.lean','KummerValBridge.lean','KummerValExact.lean'])deps.set(prior+p,dep(prior+p))
for(const p of [base+'BertrandConclusionBase.lean',base+'BertrandFormal.lean',mixed.legacyBlock.path])deps.set(p,dep(p))
for(const c of Object.values(index))for(const p of [c.replay_path,c.linked_path])deps.set(p,dep(p))
const entries=[]
for(const [source,suffix,freshName] of [
 ['Nat.exists_prime_lt_and_le_two_mul','exists_prime_lt_and_le_two_mul','full'],
 ['Nat.exists_prime_lt_and_le_two_mul_eventually','exists_prime_lt_and_le_two_mul_eventually','eventually'],
 ['Nat.bertrand','bertrand','alias'],
]){
 const theorem='Peanlib.BertrandExact.'+suffix,file=base+'FreshBertrand_'+freshName+'.lean',log=file.replace(/\.lean$/,'.log'),fresh=read(file),report=read(log),raw=JSON.parse(report.split('\n')[0])
 assert.ok(report.includes(`'${theorem}' does not depend on any axioms\n`))
 assert.ok(!ledger.entries.some(e=>e.source===source),'Already present: '+source)
 const ty=normalizedTypeForDeclaration(cmp,theorem)
 const paCertificate={evidence_path:term.evidence_path,task_path:term.task_path,proof_path:term.proof_path,replay_path:term.replay_path,
  task_sha256:term.task_sha256,proof_sha256:term.proof_sha256,replay_sha256:term.replay_sha256,zero_axiom_declarations:receipt.zeroAxiomDeclarations,
  kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],
  exact_import:{theorem,comparison_path:base+'BertrandExact.lean',comparison_sha256:hf(base+'BertrandExact.lean'),
   fresh_import_path:file,fresh_import_sha256:hf(file),fresh_import_report_path:log,fresh_import_report_sha256:hf(log),
   kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty},
  component_index_path:base+'component-index.json',component_index_sha256:hf(base+'component-index.json'),
  composedArithmeticStatement:JSON.stringify(term.dischargedFormula),formal_derivation_file:base+'BertrandFormal.lean',formal_derivation_sha256:hf(base+'BertrandFormal.lean'),
  formal_derivation:'BertrandFormal.fullDerivation',formal_negative_export:'BertrandFormal.exportedNegative',
  formal_derivation_report_path:base+'BertrandFormal.log',formal_derivation_report_sha256:hf(base+'BertrandFormal.log'),compositionPrelude:mixed}
 const e={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:ty,
  encodingRoute:'complete-PA-Bertrand-integer-prime-product-formal-composition',arithmeticStatement:JSON.stringify(task[1]),
  bridge:theorem,bridgeFile:base+'BertrandExact.lean',bridgeSHA256:hf(base+'BertrandExact.lean'),
  bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[...deps.values()],paCertificate}
 auditExactMode(e,cmp,fresh,report);validateComposedCertificate(paCertificate)
 entries.push(e)
}
fs.writeFileSync(base+'ledger.json',JSON.stringify({...ledger,entries},null,2)+'\n')
console.log('PASS complete formal PA Bertrand and fresh stock original source exact gates',entries.map(e=>e.source))
