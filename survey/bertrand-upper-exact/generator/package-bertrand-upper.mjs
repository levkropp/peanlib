// Run only after actual independent source/fresh import checks of main source.
import fs from 'node:fs'
import assert from 'node:assert/strict'
import {sha} from '../../tools/environment.mjs'
import {normalizedTypeForDeclaration,auditExactMode} from '../../tools/scope-coverage.mjs'
import {validateComposedCertificate} from '../../tools/composed-certificate.mjs'
const base='survey/bertrand-upper-exact/evidence/'
const read=p=>fs.readFileSync(p,'utf8'),json=p=>JSON.parse(read(p)),hf=p=>sha(read(p)),dep=p=>({path:p,sha256:hf(p),axioms:[]})
const ledger=json('sources/scope-evidence.json'),index=json(base+'component-index.json'),term=index.terminal,receipt=json(term.evidence_path),task=json(term.task_path)
const cmp=read(base+'BertrandUpperExact.lean'),formalLog=read(base+'BertrandUpperFormal.log')
for(const n of ['fullDerivation','fullTargetExact','fullPA','exportedNegative'])assert.ok(formalLog.includes(`'BertrandUpperFormal.${n}' does not depend on any axioms\n`))
assert.doesNotMatch(formalLog,/depends on axioms:/)
const deps=new Map(),prior='survey/nat-kummer-factorization-exact/val/'
for(const p of ['KummerValReplay.lean','KummerValBridge.lean','KummerValExact.lean'])deps.set(prior+p,dep(prior+p))
for(const p of [base+'BertrandUpperBase.lean',base+'BertrandUpperFormal.lean','survey/nat-kummer-factorization-exact/choose/KummerChooseShared.lean','survey/bertrand-postulate-exact/evidence/BertrandConclusionBase.lean','survey/bertrand-main-integer-exact/evidence/BertrandMainBase.lean',json(base+'composition-prelude.json').legacyBlock.path])deps.set(p,dep(p))
for(const c of Object.values(index))for(const p of [c.replay_path,c.linked_path])deps.set(p,dep(p))
const source='centralBinom_le_of_no_bertrand_prime',theorem='Peanlib.BertrandUpperExact.centralBinom_le_of_no_bertrand_prime',file=base+'FreshBertrand_upper.lean',log=base+'FreshBertrand_upper.log',fresh=read(file),report=read(log),raw=JSON.parse(report.split('\n')[0])
assert.ok(report.includes(`'${theorem}' does not depend on any axioms\n`));assert.ok(!ledger.entries.some(e=>e.source===source))
const ty=normalizedTypeForDeclaration(cmp,theorem),c={evidence_path:term.evidence_path,task_path:term.task_path,proof_path:term.proof_path,replay_path:term.replay_path,
 task_sha256:term.task_sha256,proof_sha256:term.proof_sha256,replay_sha256:term.replay_sha256,zero_axiom_declarations:receipt.zeroAxiomDeclarations,
 kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],
 exact_import:{theorem,comparison_path:base+'BertrandUpperExact.lean',comparison_sha256:hf(base+'BertrandUpperExact.lean'),fresh_import_path:file,fresh_import_sha256:hf(file),fresh_import_report_path:log,fresh_import_report_sha256:hf(log),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty},
 component_index_path:base+'component-index.json',component_index_sha256:hf(base+'component-index.json'),composedArithmeticStatement:JSON.stringify(term.dischargedFormula),
 formal_derivation_file:base+'BertrandUpperFormal.lean',formal_derivation_sha256:hf(base+'BertrandUpperFormal.lean'),formal_derivation:'BertrandUpperFormal.fullDerivation',formal_negative_export:'BertrandUpperFormal.exportedNegative',
 formal_derivation_report_path:base+'BertrandUpperFormal.log',formal_derivation_report_sha256:hf(base+'BertrandUpperFormal.log'),compositionPrelude:json(base+'composition-prelude.json')}
const e={source,sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:ty,encodingRoute:'complete-PA-Bertrand-central-binomial-prime-product-upper-bound',arithmeticStatement:JSON.stringify(task[1]),
 bridge:theorem,bridgeFile:base+'BertrandUpperExact.lean',bridgeSHA256:hf(base+'BertrandUpperExact.lean'),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[...deps.values()],paCertificate:c}
auditExactMode(e,cmp,fresh,report);validateComposedCertificate(c)
fs.writeFileSync(base+'ledger.json',JSON.stringify({...ledger,entries:[e]},null,2)+'\n')
console.log('PASS exact integer main PA source after full formal and fresh original checks')
