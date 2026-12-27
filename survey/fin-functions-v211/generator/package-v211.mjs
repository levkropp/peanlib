import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import {fileURLToPath,pathToFileURL} from 'node:url';
const own=path.dirname(fileURLToPath(import.meta.url)),root=process.env.PEANLIB_RELEASE_ROOT||path.resolve(own,'../../peanlib-release-cloud');
const {sha}=await import(pathToFileURL(path.join(root,'tools/environment.mjs')));
const {normalizedTypeForDeclaration,auditExactMode}=await import(pathToFileURL(path.join(root,'tools/scope-coverage.mjs')));
const release=path.join(own,'../release-v211'),base='survey/fin-functions-v211/',receipt='survey/fin-functions-v34/evidence/listboolcount_ae1c302e3df9bb48/';
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),out=p=>path.join(release,p),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),pr=p=>path.join(root,p);
assert.ok(!fs.existsSync(out('ledger.json')),'immutable packet already exists');const r=json(pr(receipt+'evidence.json'));
for(const [field,file] of [['task','task.json'],['proof','proof.json'],['replay','Replay.lean']])assert.equal(sha(read(pr(receipt+file))),r.sha256[field]);assert.equal(sha(read(path.join(own,'Replay.lean'))),r.sha256.replay);
const old=new Set([...json(pr('sources/scope-evidence.json')).entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(pr('sources/comparisons.json')).declarations.map(e=>e.name)]);
const catalogText=read(pr('docs/catalog/Algebra.js'));
const deps=[{path:receipt+'Replay.lean',sha256:r.sha256.replay,axioms:[]},...['FinTableBase','FinFindClean','FinPredicateSupport','FinCountClean','NatCountPA','FinDecision','NatCountExtra','ListBoolCount','ListNodupCount','ListDedupCount'].map(n=>{const f=n+'.lean',p=receipt+f;assert.equal(sha(read(path.join(own,f))),sha(read(pr(p))));return {path:p,sha256:sha(read(pr(p))),axioms:[]}})];
const rows=[['ListWeightedDedup','GroupListWeightedDedupFreshNorm.lean','GroupListWeightedDedupFreshNorm.log',['sum_map_count_dedup_filter_eq_countP','sum_map_count_dedup_eq_length'].map(n=>['List.'+n,n]),['propext']]];
const entries=[];
for(const [module,freshFile,logFile,names,expected] of rows){
 const bridge=base+'host/'+module+'.lean',fresh=base+'host/'+freshFile;for(const f of [module+'.lean',freshFile,logFile])copy(base+'host/'+f,path.join(own,f));const cmp=read(out(bridge)),ft=read(out(fresh)),logs=read(path.join(own,logFile)).split('\n').filter(Boolean);assert.equal(logs.length,names.length*2);
 for(const [i,[source,n]] of names.entries()){
  const theorem='Peanlib.'+module+'.exact_'+n;assert.ok(!old.has(source),'duplicate '+source);assert.ok(catalogText.includes(JSON.stringify(source)+','),'missing catalog source '+source);
  const raw=JSON.parse(logs[2*i]),report=logs[2*i]+'\n'+logs[2*i+1]+'\n';assert.deepEqual(raw,expected);assert.equal(logs[2*i+1],`'${theorem}' does not depend on any axioms`);
  const log=base+'host/ExactImport-'+n+'.log';write(log,report);
  const ty=raw.length?normalizedTypeForDeclaration(cmp,theorem):null;
  const exact={theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],...(raw.length?{normalized:true,fresh_check_kind:'kernel_defeq_typed_let',source_type_axioms:raw,normalized_type:ty,fresh_import_report_path:log,fresh_import_report_sha256:hf(log)}:{normalized:false,fresh_check_kind:'raw_source_declaration',source_type_axioms:[]})};
  const c={evidence_path:receipt+'evidence.json',task_path:receipt+'task.json',proof_path:receipt+'proof.json',replay_path:receipt+'Replay.lean',task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exact};
  const description='Full original weighted multiplicity partition across all distinct filtered list elements, arbitrary decidable equality and Boolean predicate. Actual PA beta-coded finite tally comparison, zero, one, and full cardinality certificate used in the complete native partition proof; all natural folds definitionally normalized to primitive addition.';
  const e={source,sourceKind:'theorem',normalized:!!raw.length,mathlibTypeAxioms:raw,...(raw.length?{normalizedType:ty}:{}),encodingRoute:'PA-beta-coded-finite-tally-partition',arithmeticStatement:description,bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:c};
  auditExactMode(e,cmp,ft,raw.length?report:undefined);entries.push(e);
 }
}
copy(base+'generator/package-v211.mjs',fileURLToPath(import.meta.url));copy(base+'generator/build-one.sh',path.join(own,'build-one.sh'));
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
write(base+'README.md',`# Full finite multiplicity partition\n\nBoth complete original weighted dedup count source statements preserve every arbitrary list, decidable equality and Boolean predicate. Native induction of the weighted sum uses the actual independently stock rebuilt PA beta-coded bounded tally zero/one and full cardinality certificate (v34), with primitive natural additive fold normalization. Original raw source type dependencies [propext] disclosed; stock normalized-only typed-let, zero axioms, actual PA receipt reach, opaque original source exclusion; no specialization. All imported immutable sources SHA-checked against v34 evidence paths.\n`);
console.log('PASS',entries.length,hf(base+'entries.json'));
