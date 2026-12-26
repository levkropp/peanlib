// Place in repository root, run only after actual original source Fresh gate passes.
import fs from 'node:fs'
import crypto from 'node:crypto'
import assert from 'node:assert/strict'
import {normalizedTypeForDeclaration} from '../../../tools/scope-coverage.mjs'
const base='survey/qr-division-filter-card/evidence/',prev='survey/checked-quadratic-criterion-cohort/evidence/'
const read=p=>fs.readFileSync(p,'utf8'),json=p=>JSON.parse(read(p))
const sha=p=>crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const bridge=base+'DivCardExact.lean',fresh=base+'DivCardFresh.lean',report=base+'DivCardFresh.audit.txt'
const theorem='Peanlib.DivCardExact.div_eq_filter_card'
const log=read(report),raw=JSON.parse(log.split('\n')[0])
assert.ok(raw.length>0);assert.equal(log,JSON.stringify(raw)+'\n'+"'"+theorem+"' does not depend on any axioms\n")
const cmp=read(bridge),type=normalizedTypeForDeclaration(cmp,theorem),ev=json(base+'evidence.json'),task=json(base+'task.json')
const dependency=p=>({path:p,sha256:sha(p),axioms:[]})
const e={source:'ZMod.div_eq_filter_card',sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:type,encodingRoute:'checked-stock-pa-finite-quotient-filter-count',arithmeticStatement:JSON.stringify(task[1]),bridge:theorem,bridgeFile:bridge,bridgeSHA256:sha(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[base+'Replay.lean',prev+'GraphHost.lean',prev+'FactorView.lean'].map(dependency),
 paCertificate:{evidence_path:base+'evidence.json',task_path:base+'task.json',proof_path:base+'proof.json',replay_path:base+'Replay.lean',task_sha256:ev.sha256.task,proof_sha256:ev.sha256.proof,replay_sha256:ev.sha256.replay,zero_axiom_declarations:ev.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],
 exact_import:{theorem,comparison_path:bridge,comparison_sha256:sha(bridge),fresh_import_path:fresh,fresh_import_sha256:sha(fresh),fresh_import_report_path:report,fresh_import_report_sha256:sha(report),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:type}}}
fs.writeFileSync('.work/div-card-exact-fragment.json',JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries:[e]},null,2)+'\n')
