// Run from Peanlib root after actual pinned original source fresh gate passes.
import fs from 'node:fs'
import crypto from 'node:crypto'
import assert from 'node:assert/strict'
import {normalizedTypeForDeclaration} from '../../../tools/scope-coverage.mjs'
const base='survey/qr-eisenstein-aux-exact/evidence/',qr='survey/quadratic-reciprocity-landmark/evidence/',prior='survey/checked-quadratic-criterion-cohort/evidence/'
const read=p=>fs.readFileSync(p,'utf8'),json=p=>JSON.parse(read(p)),sha=p=>crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const idx=json(qr+'component-index.json'),t=idx.eisenstein,ev=json(t.evidence_path),bridge=base+'EisensteinExact.lean',fresh=base+'EisensteinFresh.lean',report=base+'EisensteinFresh.audit.txt',theorem='Peanlib.EisensteinExact.eisenstein_lemma_aux'
const log=read(report),raw=JSON.parse(log.split('\n')[0]);assert.ok(raw.length);assert.equal(log,JSON.stringify(raw)+'\n'+"'"+theorem+"' does not depend on any axioms\n")
const type=normalizedTypeForDeclaration(read(bridge),theorem)
const deps=[idx.euler_criterion.linked_path,prior+'GraphHost.lean',prior+'FactorView.lean',prior+'PowerView.lean',prior+'ZModBridge.lean',prior+'ZModExtBridge.lean',prior+'QuadraticHost.lean',...Object.entries(idx).filter(([k])=>['cutoffproduct','cutoffcount','invariant','euler','wilson','square','nonsquare'].includes(k)).map(([k,d])=>d.linked_path),prior+'QuadraticFormalLinks.lean',t.linked_path]
const e={source:'ZMod.eisenstein_lemma_aux',sourceKind:'theorem',normalized:true,mathlibTypeAxioms:raw,normalizedType:type,encodingRoute:'existing-checked-stock-pa-eisenstein-count-floor-sum',arithmeticStatement:JSON.stringify(t.conditionalFormula),bridge:theorem,bridgeFile:bridge,bridgeSHA256:sha(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:[...new Set(deps)].map(p=>({path:p,sha256:sha(p),axioms:[]})),
 paCertificate:{...Object.fromEntries(['evidence_path','task_path','proof_path','replay_path','task_sha256','proof_sha256','replay_sha256','zero_axiom_declarations'].map(k=>[k,t[k]])),kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:{theorem,comparison_path:bridge,comparison_sha256:sha(bridge),fresh_import_path:fresh,fresh_import_sha256:sha(fresh),fresh_import_report_path:report,fresh_import_report_sha256:sha(report),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:type}}}
assert.equal(ev.sha256.task,t.task_sha256);assert.equal(ev.sha256.proof,t.proof_sha256);assert.equal(ev.sha256.replay,t.replay_sha256)
fs.writeFileSync('.work/eisenstein-aux-exact-fragment.json',JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries:[e]},null,2)+'\n')
