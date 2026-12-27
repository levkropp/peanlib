import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';import {createHash} from 'node:crypto';
import {reportReplay} from '../tools/records.mjs';
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs';
const W='.work',H=path.join(W,'zsqrtd-order-translation-reconstructed-host'),R=path.join(W,'zsqrtd-order-translation-reconstructed-checked'),out=path.join(W,'zsqrtd-order-translation-reconstructed-release'),prefix='survey/checked-zsqrtd-order-translation-cohort',dest=path.join(out,prefix);
const hash=b=>createHash('sha256').update(b).digest('hex'),read=p=>fs.readFileSync(p,'utf8'),loc=f=>prefix+'/'+f,readText=f=>read(path.join(out,f)),sha=f=>hash(fs.readFileSync(path.join(out,f)));
const cp=(src,rel)=>{const f=path.join(dest,rel);fs.mkdirSync(path.dirname(f),{recursive:true});fs.copyFileSync(src,f)};
for(const f of ['task.json','proof.json','Replay.lean','evidence.json'])cp(path.join(R,f),f);
const modules=['GraphHost','SignedEncoding','ZsqrtdMulSupport','TranslationSupport','Exact','FreshRight','FreshCancel','FreshStrict','FreshZero'];
for(const m of modules){cp(path.join(H,m+'.lean'),m+'.lean');cp(path.join(H,m+'.audit.txt'),m+'.audit.txt')}
cp(path.join(H,'Replay.audit.txt'),'Replay.audit.txt');
for(const f of ['zsqrtd-order-translation-reconstructed.mjs','freeze-zsqrtd-order-translation-reconstructed.mjs','zsqrtd-order-translation-draft-README.md'])cp(path.join(W,f),'generator/'+f);
const e=JSON.parse(readText(loc('evidence.json'))),t=readText(loc('task.json')),p=readText(loc('proof.json')),r=readText(loc('Replay.lean'));
const end='\nend Replay\n',i=r.indexOf(end);assert(i>0);
assert.deepEqual(reportReplay(e.id,t,p,r.slice(0,i+end.length),r,e.verification,e.standalone),e);
assert.equal(e.receiptSchema,'peanis/checked-pa/v1');assert.equal(e.peanis,'0635186e36a48abecdb8b6631ecef31db10b353a');assert.equal(e.zeroAxiomDeclarations.length,6);
const c={evidence_path:loc('evidence.json'),task_path:loc('task.json'),proof_path:loc('proof.json'),replay_path:loc('Replay.lean'),task_sha256:e.sha256.task,proof_sha256:e.sha256.proof,replay_sha256:e.sha256.replay,zero_axiom_declarations:e.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[]},entries=[];
for(const [source,n,suffix] of [['Zsqrtd.add_le_add_left','exactRight','Right'],['Zsqrtd.le_of_add_le_add_left','exactCancel','Cancel'],['Zsqrtd.add_lt_add_left','exactStrict','Strict'],['Zsqrtd.nonneg_iff_zero_le','exactZero','Zero']]){
 const theorem='Peanlib.QuadOrderTranslationRecoveredExact.'+n,comparison_path=loc('Exact.lean'),fresh_import_path=loc('Fresh'+suffix+'.lean'),fresh_import_report_path=loc('Fresh'+suffix+'.audit.txt');
 const rp=readText(fresh_import_report_path),raw=JSON.parse(rp.split('\n')[0]),tp=normalizedTypeForDeclaration(readText(comparison_path),theorem);
 const exact_import={theorem,comparison_path,comparison_sha256:sha(comparison_path),fresh_import_path,fresh_import_sha256:sha(fresh_import_path),fresh_import_report_path,fresh_import_report_sha256:sha(fresh_import_report_path),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:raw,normalized_type:tp,fresh_check_kind:'kernel_defeq_typed_let'};
 const v={source,sourceKind:'theorem',normalized:true,normalizedType:tp,mathlibTypeAxioms:raw,arithmeticStatement:JSON.stringify(JSON.parse(t)[1]),encodingRoute:'checked-stock-v3-signed-quadratic-order-translation',bridge:theorem,bridgeFile:comparison_path,bridgeSHA256:sha(comparison_path),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:modules.slice(0,4).map(n=>({path:loc(n+'.lean'),sha256:sha(loc(n+'.lean')),axioms:[]})),paCertificate:{...c,exact_import}};
 auditExactMode(v,readText(comparison_path),readText(fresh_import_path),rp);entries.push(v);
}
fs.writeFileSync(path.join(out,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
console.log('actual strict freezer passes',entries.map(e=>e.source),hash(fs.readFileSync(path.join(out,'scope-evidence-fragment.json'))));
