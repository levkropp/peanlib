import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {fileURLToPath} from 'node:url'
import {loadStorage} from '../../../tools/artifact-storage.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../../../tools/scope-coverage.mjs'
const root=fileURLToPath(new URL('../../../',import.meta.url)),base='survey/cloud-binomial-generic-exact/',id='nat_choose_succ_succ'
const read=p=>fs.readFileSync(path.join(root,p),'utf8').replaceAll('\r\n','\n'),sha=s=>createHash('sha256').update(s).digest('hex')
const receipt=`evidence/${id}.json`,task=`tasks/${id}.json`,proof=`proofs/${id}.json`,replay=`replays/${id}.lean`,r=JSON.parse(read(receipt))
assert.equal(sha(read(task)),r.sha256.task)
assert.equal(sha(loadStorage(root).bytes(proof,r.sha256.proof)),r.sha256.proof)
assert.equal(sha(read(replay)),r.sha256.replay)
const names=[['Commute.add_pow','commuteBinomial','BinomialGeneric'],["Commute.add_pow'",'commuteBinomialAnti','BinomialGeneric'],['add_pow','binomial','BinomialGeneric'],['sub_pow','subBinomial','BinomialSigned'],['Finset.sum_choose_succ_mul','weightedSum','BinomialWeighted'],['Finset.sum_antidiagonal_choose_succ_mul','weightedAnti','BinomialWeighted'],['Finset.prod_pow_choose_succ','weightedProd','BinomialProduct'],['Finset.prod_antidiagonal_pow_choose_succ','weightedProdAnti','BinomialProduct']]
const raw=['propext','Quot.sound','Classical.choice'],support='survey/fin-functions-recovered-binomial/host/'
const records=names.map(([source,d,module])=>{
 const dst=(module==='BinomialWeighted'||module==='BinomialProduct'?'Peanlib.BinomialWeighted.':'Peanlib.BinomialGeneric.')+d,bridge=base+'host/'+module+'.lean',fresh=base+'host/Fresh'+module+'.lean',cmp=read(bridge),check=read(fresh),typ=normalizedTypeForDeclaration(cmp,dst),report=base+'host/ExactImport-'+d+'.log'
 const deps=[support+'PeanlibShared.lean',support+'PeanlibPorts04.lean',...(module!=='BinomialGeneric'?[base+'host/BinomialGeneric.lean']:[]),...(module==='BinomialProduct'?[base+'host/BinomialWeighted.lean']:[])].map(path=>({path,sha256:sha(read(path)),axioms:[]}))
 const c={evidence_path:receipt,task_path:task,proof_path:proof,replay_path:replay,task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem:dst,comparison_path:bridge,comparison_sha256:sha(cmp),fresh_import_path:fresh,fresh_import_sha256:sha(check),kernel:true,fresh_import:true,axioms:[],additional_premises:[],source_type_axioms:raw,normalized:true,normalized_type:typ,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:report,fresh_import_report_sha256:sha(read(report))}}
 const e={source,sourceKind:'theorem',mathlibTypeAxioms:raw,normalized:true,normalizedType:typ,encodingRoute:'PA-binomial-Pascal-finite-range-fold-arbitrary-semiring',arithmeticStatement:'Actual checked natural Pascal recurrence with finite range and antidiagonal folds, coefficient casts and power recursion using the original supplied semiring operations; noncommutative commuting-element statement, commutative specialization and signed-ring binomial identity preserve full original hypotheses. No claim that an arbitrary carrier is encoded in PA; the coefficient recurrence is the independently checked PA proof, the finite algebra transport is axiom-free Lean.',bridge:dst,bridgeFile:bridge,bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:c}
 auditExactMode(e,cmp,check,read(report));return e
})
if(process.argv.includes('--write'))fs.writeFileSync(path.join(root,base+'entries.json'),JSON.stringify(records,null,2)+'\n')
else {assert.deepEqual(records,JSON.parse(read(base+'entries.json')));console.log('Eight exact-source records independently reproduced from immutable checked artifacts.')}
