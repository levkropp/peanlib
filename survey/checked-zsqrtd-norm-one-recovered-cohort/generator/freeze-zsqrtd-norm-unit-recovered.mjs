import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';import {createHash} from 'node:crypto';
import {validateComposedCertificate} from '../tools/composed-certificate.mjs';
import {auditExactMode,normalizedTypeForDeclaration} from '../tools/scope-coverage.mjs';
const W='.work', H=path.join(W,'zsqrtd-norm-unit-recovered-host'), out=path.join(W,'zsqrtd-norm-unit-recovered-release'), prefix='survey/checked-zsqrtd-norm-one-recovered-cohort', dest=path.join(out,prefix);
const hash=b=>createHash('sha256').update(b).digest('hex'), read=f=>fs.readFileSync(f,'utf8'), loc=f=>prefix+'/'+f, readText=f=>read(path.join(out,f)), sha=f=>hash(fs.readFileSync(path.join(out,f)));
const cp=(src,rel)=>{const f=path.join(dest,rel);fs.mkdirSync(path.dirname(f),{recursive:true});fs.copyFileSync(src,f);};
const host=['GraphHost','SignedEncoding','ZsqrtdMulSupport','CleanQuadMonoid','NormUnitBridge','Exact','FreshNormOne','PriorUnitLinked','QuadNormUnitFormal'];
for(const n of host){cp(path.join(H,n+'.lean'),n+'.lean');if(n!=='OfficialPinnedReplayBlock')cp(path.join(H,n+'.audit.txt'),n+'.audit.txt')}
for(const f of ['zsqrtd-norm-unit-conditional-recovered.mjs','pa-conditional.mjs','render-zsqrtd-norm-unit-recovered.py','freeze-zsqrtd-norm-unit-recovered.mjs','zsqrtd-norm-three-recovery-draft-README.md'])cp(path.join(W,f),'generator/'+f);
const idx={};
const anchor='327e70ff0b5136e6e25e7fb6dddd26b71215a1aa94d513629d00dcbb83f2fb15',legacy='515a1eaf23d830c3068c330903da576d8e0df7ec1a00f46a533b558d19373e19',core='b346ecd4fee5fb0135b2b53a899c42d7b95799ab23938b42dd4b5115538da71e';
for(const [key,dir] of [['natural','../../peanlib-release-cloud/survey/checked-zsqrtd-unit-norm-cohort/evidence'],['terminal','zsqrtd-norm-unit-conditional-recovered-checked']]){
 const dirsrc=path.join(W,dir), pp='components/'+key+'/';
 for(const f of ['task.json','proof.json','Replay.lean','evidence.json'])cp(path.join(dirsrc,f),pp+f);
 const e=JSON.parse(read(path.join(dirsrc,'evidence.json'))),formula=JSON.parse(read(path.join(dirsrc,'task.json')))[1], linked=key==='natural'?'PriorUnitLinked.lean':pp+'Replay.lean';
 assert.equal(e.zeroAxiomDeclarations.length,6);
 const v={task_path:loc(pp+'task.json'),proof_path:loc(pp+'proof.json'),replay_path:loc(pp+'Replay.lean'),evidence_path:loc(pp+'evidence.json'),task_sha256:e.sha256.task,proof_sha256:e.sha256.proof,replay_sha256:e.sha256.replay,receiptSchema:e.receiptSchema??null,checkerRevision:e.peanis,producerCommand:e.verification.producerCommand??null,zero_axiom_declarations:e.zeroAxiomDeclarations,linked_path:loc(linked),linked_sha256:sha(loc(linked)),sharedPreludeSha256:hash(read(path.join(dirsrc,'Replay.lean')).split('namespace Replay')[0]),receiptPreludeSha256:hash(read(path.join(dirsrc,'Replay.lean')).split('namespace Replay')[0]),sharedCoreSha256:core,conditionalFormula:formula,dependencyKeys:key==='natural'?[]:['natural'],leadingUniversalsBeforePremises:0,dischargedFormula:key==='natural'?formula:formula[2]};if(key==='terminal')assert.deepEqual(formula[1],idx.natural.dischargedFormula);idx[key]=v;
}
fs.writeFileSync(path.join(dest,'component-index.json'),JSON.stringify(idx)+'\n');
const t=idx.terminal,formal='Peanlib.QuadNormUnitFormal',c={evidence_path:t.evidence_path,task_path:t.task_path,proof_path:t.proof_path,replay_path:t.replay_path,task_sha256:t.task_sha256,proof_sha256:t.proof_sha256,replay_sha256:t.replay_sha256,zero_axiom_declarations:t.zero_axiom_declarations,kernel:true,standalone:true,component_index_path:loc('component-index.json'),component_index_sha256:sha(loc('component-index.json')),composedArithmeticStatement:t.dischargedFormula,formal_derivation_file:loc('QuadNormUnitFormal.lean'),formal_derivation_sha256:sha(loc('QuadNormUnitFormal.lean')),formal_derivation:formal+'.fullDerivation',formal_negative_export:formal+'.exportedNegative',formal_derivation_report_path:loc('QuadNormUnitFormal.audit.txt'),formal_derivation_report_sha256:sha(loc('QuadNormUnitFormal.audit.txt')),formal_support_files:[],exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[]};
const entries=[];
for(const [source,n,suffix] of [["Zsqrtd.norm_eq_one_iff'",'exactNormOne','NormOne']]){
 const theorem='Peanlib.QuadNormUnitRecoveredExact.'+n, comparison_path=loc('Exact.lean'),fresh_import_path=loc('Fresh'+suffix+'.lean'),fresh_import_report_path=loc('Fresh'+suffix+'.audit.txt');
 const rp=readText(fresh_import_report_path),raw=JSON.parse(rp.split('\n')[0]),tp=normalizedTypeForDeclaration(readText(comparison_path),theorem);
 const exact_import={theorem,comparison_path,comparison_sha256:sha(comparison_path),fresh_import_path,fresh_import_sha256:sha(fresh_import_path),fresh_import_report_path,fresh_import_report_sha256:sha(fresh_import_report_path),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:true,source_type_axioms:raw,normalized_type:tp,fresh_check_kind:'kernel_defeq_typed_let'};
 const entry={source,sourceKind:'theorem',normalized:true,normalizedType:tp,mathlibTypeAxioms:raw,arithmeticStatement:JSON.stringify(t.dischargedFormula),encodingRoute:'checked-stock-v3-composed-signed-quad-norm-one',bridge:theorem,bridgeFile:comparison_path,bridgeSHA256:sha(comparison_path),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:host.filter(n=>!['Exact','FreshNormOne'].includes(n)).map(n=>({path:loc(n+'.lean'),sha256:sha(loc(n+'.lean')),axioms:[]})),paCertificate:{...c,exact_import}};
 validateComposedCertificate(entry.paCertificate,{readText});auditExactMode(entry,readText(comparison_path),readText(fresh_import_path),rp);entries.push(entry);
}
fs.writeFileSync(path.join(out,'scope-evidence-fragment.json'),JSON.stringify({schemaVersion:1,mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
console.log('actual strict freezer passes',entries.map(e=>e.source),hash(fs.readFileSync(path.join(out,'scope-evidence-fragment.json'))));
