import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {fileURLToPath} from 'node:url'
import {loadStorage} from '../../../tools/artifact-storage.mjs'
import {auditExactMode,normalizedTypeForDeclaration} from '../../../tools/scope-coverage.mjs'
const root=fileURLToPath(new URL('../../../',import.meta.url)),base='survey/cloud-multinomial-singleton-exact/',mr='survey/finite-data/multinomial-multiset/scope_multinomial_multiset_pos/'
const read=p=>fs.readFileSync(path.join(root,p),'utf8').replaceAll('\r\n','\n'),sha=s=>createHash('sha256').update(s).digest('hex')
const r=JSON.parse(read(mr+'evidence.json'))
assert.equal(sha(read(mr+'task.json')),r.sha256.task)
assert.equal(sha(loadStorage(root).bytes(mr+'proof.json',r.sha256.proof)),r.sha256.proof)
assert.equal(sha(read(mr+'Replay.lean')),r.sha256.replay)
const bridge=base+'host/MultinomialSmall.lean',fresh=base+'host/FreshSmall.lean',cmp=read(bridge),check=read(fresh)
const names=[['Nat.multinomial_singleton','singletonClosed'],['Nat.binomial_eq','pairFormula'],['Nat.multinomial_empty','emptyClosed']]
const raw=['propext','Quot.sound'],deps=[mr+'FiniteExact.lean'].map(path=>({path,sha256:sha(read(path)),axioms:[]}))
assert.equal(read(base+'host/FreshSmall.log'),names.map(([,d])=>JSON.stringify(raw)+'\n'+`'Peanlib.ScopeListSum.${d}' does not depend on any axioms\n`).join(''))
const records=names.map(([source,d])=>{
 const dst='Peanlib.ScopeListSum.'+d,typ=normalizedTypeForDeclaration(cmp,dst),report=base+'host/ExactImport-'+d+'.log'
 const c={evidence_path:mr+'evidence.json',task_path:mr+'task.json',proof_path:mr+'proof.json',replay_path:mr+'Replay.lean',task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem:dst,comparison_path:bridge,comparison_sha256:sha(cmp),fresh_import_path:fresh,fresh_import_sha256:sha(check),kernel:true,fresh_import:true,axioms:[],additional_premises:[],source_type_axioms:raw,normalized:true,normalized_type:typ,fresh_check_kind:'kernel_defeq_typed_let',fresh_import_report_path:report,fresh_import_report_sha256:sha(read(report))}}
 const e={source,sourceKind:'theorem',mathlibTypeAxioms:raw,normalized:true,normalizedType:typ,encodingRoute:'PA-multinomial-finite-representative-quotient-balance',arithmeticStatement:'Verified PA arbitrary finite beta trace balances factorial of total sum against factorial product times the recursively chosen multinomial coefficient. The actual empty, singleton, and two-element Finset source types specialize the finite representatives while retaining arbitrary carrier, original functions, and original supplied equality decider and distinctness for the pair.',bridge:dst,bridgeFile:bridge,bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:c}
 auditExactMode(e,cmp,check,read(report));return e
})
if(process.argv.includes('--write'))fs.writeFileSync(path.join(root,base+'entries.json'),JSON.stringify(records,null,2)+'\n')
else {assert.deepEqual(records,JSON.parse(read(base+'entries.json')));console.log('Three exact-source records independently reproduced from immutable checked artifacts.')}
