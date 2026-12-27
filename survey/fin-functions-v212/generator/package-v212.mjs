import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import {fileURLToPath,pathToFileURL} from 'node:url';
const own=path.dirname(fileURLToPath(import.meta.url)),root=process.env.PEANLIB_RELEASE_ROOT||path.resolve(own,'../../peanlib-release-cloud');
const {sha}=await import(pathToFileURL(path.join(root,'tools/environment.mjs')));
const {normalizedTypeForDeclaration,auditExactMode}=await import(pathToFileURL(path.join(root,'tools/scope-coverage.mjs')));
const release=path.join(own,'../release-v212'),base='survey/fin-functions-v212/',receipt='survey/int-modeq-auto-cohort/',id='modeq_auto_89db5769f79d04b3';
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),out=p=>path.join(release,p),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),pr=p=>path.join(root,p);
assert.ok(!fs.existsSync(out('ledger.json')),'immutable packet already exists');const r=json(pr(receipt+'evidence/'+id+'.json'));
for(const [field,file] of [['task','tasks/'+id+'.json'],['proof','proofs/'+id+'.json'],['replay','replays/'+id+'.lean']])assert.equal(sha(read(pr(receipt+file))),r.sha256[field]);
const old=new Set([...json(pr('sources/scope-evidence.json')).entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(pr('sources/comparisons.json')).declarations.map(e=>e.name)]);
const catalogText=read(pr('docs/catalog/Algebra.js'));
const deps=[...['GraphHost','SignedEncoding','IntSemantic','IntTrancheReplays'].map(n=>[n,'survey/checked-signed-flt-units-cohort/evidence/']),...['IntCongrBridge','ModeqReplay_89db5769f79d04b3','ModeqPort_89db5769f79d04b3'].map(n=>[n,receipt+'host/'])].map(([n,dir])=>{const f=n+'.lean',p=dir+f;assert.equal(sha(read(path.join(own,f))),sha(read(pr(p))));return {path:p,sha256:sha(read(pr(p))),axioms:[]}});
const rows=[['ListSignedResidueSum','GroupListSignedResidueSumFreshNorm.lean','GroupListSignedResidueSumFreshNorm.log',[['List.sum_int_mod','sum_int_mod']],['propext']]];
const entries=[];
for(const [module,freshFile,logFile,names,expected] of rows){
 const bridge=base+'host/'+module+'.lean',fresh=base+'host/'+freshFile;for(const f of [module+'.lean',freshFile,logFile])copy(base+'host/'+f,path.join(own,f));const cmp=read(out(bridge)),ft=read(out(fresh)),logs=read(path.join(own,logFile)).split('\n').filter(Boolean);assert.equal(logs.length,names.length*2);
 for(const [i,[source,n]] of names.entries()){
  const theorem='Peanlib.'+module+'.exact_'+n;assert.ok(!old.has(source),'duplicate '+source);assert.ok(catalogText.includes(JSON.stringify(source)+','),'missing catalog source '+source);
  const raw=JSON.parse(logs[2*i]),report=logs[2*i]+'\n'+logs[2*i+1]+'\n';assert.deepEqual(raw,expected);assert.equal(logs[2*i+1],`'${theorem}' does not depend on any axioms`);
  const log=base+'host/ExactImport-'+n+'.log';write(log,report);
  const ty=raw.length?normalizedTypeForDeclaration(cmp,theorem):null;
  const exact={theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],...(raw.length?{normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty,fresh_import_report_path:log,fresh_import_report_sha256:hf(log)}:{normalized:false,fresh_check_kind:'raw_source_declaration',source_type_axioms:[]})};
  const c={evidence_path:receipt+'evidence/'+id+'.json',task_path:receipt+'tasks/'+id+'.json',proof_path:receipt+'proofs/'+id+'.json',replay_path:receipt+'replays/'+id+'.lean',task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exact};
  const description='Full signed finite modular sum, every arbitrary integer list and every signed integer modulus including zero. Native residue transport through signed canonical nonnegative remainder and independently checked PA binary congruence addition; finite structural fold iteration, with primitive Int.add and Int.emod normalized.';
  const e={source,sourceKind:'theorem',normalized:!!raw.length,mathlibTypeAxioms:raw,...(raw.length?{normalizedType:ty}:{}),encodingRoute:'PA-signed-finite-congruence-fold',arithmeticStatement:description,bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:c};
  auditExactMode(e,cmp,ft,raw.length?report:undefined);entries.push(e);
 }
}
copy(base+'generator/package-v212.mjs',fileURLToPath(import.meta.url));copy(base+'generator/build-one.sh',path.join(own,'build-one.sh'));
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
write(base+'README.md',`# Signed finite modular sum\n\nComplete original List.sum_int_mod with arbitrary signed list and arbitrary signed modulus (including zero), with no additional hypotheses. A native zero-axiom representative argument relates each input to its remainder by the actual signed congruence interpretation; the full finite fold invokes independent PA binary congruence-add arithmetic for every step. Primitive Int.add and Int.emod fold normalization matches the entire raw source via fresh stock typed-let; raw type dependency propext disclosed. Linked PA replay and all support rebuilt stock against pinned legacy Peanis eeb77c79c5cb80abfa709301af9cc02f0c346081 and Mathlib/Lean pins. Original immutable standalone receipt task/proof/replay SHA checked. Opaque original source theorem exclusion and actual PA export reach passed. Multiplicative companion is not claimed.\n`);
console.log('PASS',entries.length,hf(base+'entries.json'));
