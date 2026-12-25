import {mkdirSync,copyFileSync,writeFileSync} from 'node:fs'
import {join} from 'node:path'
import {here,json,pretty} from '../tools/environment.mjs'
import {loadCatalog} from './catalog.mjs'
import {supplementalCoverage} from '../tools/scope-coverage.mjs'
import assert from 'node:assert/strict'
const id='scope_ico_bag_inter',stage=process.argv[2],dest='survey/finite-data/filter-ext/'+id,ledger=json('sources/scope-evidence.json')
mkdirSync(here(dest),{recursive:true})
for(const f of ['task.json','proof.json','Replay.lean','evidence.json','Arithmetic.lean','arithmetic.json'])copyFileSync(join(stage,id,f),here(dest,f))
const cert=json(dest+'/evidence.json'),arith=json(dest+'/arithmetic.json')
const entry={source:'List.Ico.bagInter_consecutive',sourceKind:'theorem',encodingRoute:'finite-ascending-interval-disjointness',arithmeticStatement:arith.statement,bridgeKernelChecked:false,bridgeAxioms:['propext'],note:'PA proves no common member of adjoining interval index graphs. The source type depends on Mathlib List.bagInter, whose generated dependent match imports propext. A structurally recursive clean bag-intersection has not passed kernel conversion at the exact source type; no exact import or exact source credit claimed.',paCertificate:{evidence_path:dest+'/evidence.json',task_sha256:cert.sha256.task,proof_sha256:cert.sha256.proof,replay_sha256:cert.sha256.replay,zero_axiom_declarations:cert.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'needs_type_normalization'}}
const fragment={schemaVersion:ledger.schemaVersion,mathlibRevision:ledger.mathlibRevision,leanVersion:ledger.leanVersion,entries:[entry]}
const catalog=loadCatalog(),m=new Map(),base=supplementalCoverage(catalog,m,m,ledger),before=ledger.entries.find(x=>x.source===entry.source)
if(before)assert.deepEqual(before,entry)
const checked=supplementalCoverage(catalog,m,m,{...ledger,entries:[...ledger.entries,...(before?[]:[entry])]})
assert.equal(checked.exact.length,base.exact.length)
assert.equal(checked.pending.length,base.pending.length+(before?0:1))
writeFileSync(here('survey/finite-data/filter-ext/pending-fragment.json'),pretty(fragment))
console.log('Bag intersection remains PA-only; exact coverage unchanged.')
