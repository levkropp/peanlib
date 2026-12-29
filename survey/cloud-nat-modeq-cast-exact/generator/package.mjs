// Rebuild the two exact-source records from the immutable checked PA receipt
// and the actual stock host/fresh import logs. No proof or ledger mutation.
import fs from 'node:fs'
import path from 'node:path'
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'
import {fileURLToPath} from 'node:url'
import {loadStorage} from '../../../tools/artifact-storage.mjs'
import {auditExactMode} from '../../../tools/scope-coverage.mjs'
const root=fileURLToPath(new URL('../../../',import.meta.url)),base='survey/cloud-nat-modeq-cast-exact/',mr=base+'receipt/'
const read=p=>fs.readFileSync(path.join(root,p),'utf8').replaceAll('\r\n','\n'),sha=s=>createHash('sha256').update(s).digest('hex')
const r=JSON.parse(read(mr+'evidence.json'))
assert.equal(sha(read(mr+'task.json')),r.sha256.task)
assert.equal(sha(loadStorage(root).bytes(mr+'proof.json',r.sha256.proof)),r.sha256.proof)
assert.equal(sha(read(mr+'Replay.lean')),r.sha256.replay)
const bridge=base+'host/NatModCast.lean',fresh=base+'host/FreshNatModCastRaw.lean',cmp=read(bridge),check=read(fresh)
const names=[['AddCommGroup.ModEq.natCast','Peanlib.NatModCast.natCast'],['AddCommGroup.natCast_modEq_natCast','Peanlib.NatModCast.natCastIff']]
assert.equal(read(base+'host/FreshNatModCastRaw.log'),names.map(([,d])=>`[]\n'${d}' does not depend on any axioms\n`).join(''))
const deps=['survey/cloud-power-div-classes-exact/support/GraphHost.lean',mr+'Arithmetic.lean'].map(path=>({path,sha256:sha(read(path)),axioms:[]}))
const records=names.map(([source,dst])=>{
 const c={evidence_path:mr+'evidence.json',task_path:mr+'task.json',proof_path:mr+'proof.json',replay_path:mr+'Replay.lean',task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem:dst,comparison_path:bridge,comparison_sha256:sha(cmp),fresh_import_path:fresh,fresh_import_sha256:sha(check),kernel:true,fresh_import:true,axioms:[],additional_premises:[],source_type_axioms:[],fresh_check_kind:'raw_source_declaration'}}
 const e={source,sourceKind:'theorem',mathlibTypeAxioms:[],normalized:false,encodingRoute:'checked-PA-balanced-remainder-cast',arithmeticStatement:'Bundled first-order PA quotient and remainder certificate: concrete quotients give balanced multiples when remainders agree; every balanced multiple pair forces equal remainders. Host transportation uses full supplied additive commutative monoid with one and CharZero only for reverse injection.',bridge:dst,bridgeFile:bridge,bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:c}
 auditExactMode(e,cmp,check);return e
})
assert.deepEqual(records,JSON.parse(read(base+'entries.json')))
console.log('Both exact-source records independently reproduced from immutable checked artifacts.')
