import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import {fileURLToPath,pathToFileURL} from 'node:url';
const own=path.dirname(fileURLToPath(import.meta.url)),root=process.env.PEANLIB_RELEASE_ROOT||path.resolve(own,'../peanlib-release-cloud');
const {sha}=await import(pathToFileURL(path.join(root,'tools/environment.mjs')));
const {normalizedTypeForDeclaration,auditExactMode}=await import(pathToFileURL(path.join(root,'tools/scope-coverage.mjs')));
const release=path.join(own,'release-v216'),base='survey/fin-functions-v216/',receipt='survey/finite-data/list-sort-insert-core/receipt/';
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),out=p=>path.join(release,p),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),pr=p=>path.join(root,p);
assert.ok(!fs.existsSync(out('ledger.json')),'immutable packet already exists');const r=json(pr(receipt+'evidence.json'));
for(const [field,file] of [['task','task.json'],['proof','proof.json'],['replay','Replay.lean']])assert.equal(sha(read(pr(receipt+file))),r.sha256[field]);assert.equal(sha(read(path.join(own,'Replay.lean'))),r.sha256.replay);
const old=new Set([...json(pr('sources/scope-evidence.json')).entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(pr('sources/comparisons.json')).declarations.map(e=>e.name)]);
const catalogText=read(pr('docs/catalog/Algebra.js'));
const deps=[{path:receipt+'Replay.lean',sha256:r.sha256.replay,axioms:[]},...['MatrixSupport.lean','ReflectionSupport.lean'].map(n=>{const p='survey/fin-functions-v163/host/'+n;assert.equal(sha(read(path.join(own,n))),sha(read(pr(p))));return {path:p,sha256:sha(read(pr(p))),axioms:[]}})];
const prev='survey/fin-functions-v205/host/ListAntiFold.lean';const frozen=fs.existsSync(pr(prev))?pr(prev):path.join(own,'release-v205',prev);assert.equal(sha(read(path.join(own,'ListAntiFold.lean'))),sha(read(frozen)));deps.push({path:prev,sha256:sha(read(frozen)),axioms:[]});
const alt='survey/fin-functions-v209/host/ListAlternatingFold.lean';const altFrozen=fs.existsSync(pr(alt))?pr(alt):path.join(own,'release-v209',alt);assert.equal(sha(read(path.join(own,'ListAlternatingFold.lean'))),sha(read(altFrozen)));deps.push({path:alt,sha256:sha(read(altFrozen)),axioms:[]});
for (const [version,mod] of [[210,'ListRelFold'],[213,'ListFinitePredPower'],[215,'ListOrderFold']]) {const dep='survey/fin-functions-v'+version+'/host/'+mod+'.lean',frozen=fs.existsSync(pr(dep))?pr(dep):path.join(own,'release-v'+version,dep);assert.equal(sha(read(path.join(own,mod+'.lean'))),sha(read(frozen)));deps.push({path:dep,sha256:sha(read(frozen)),axioms:[]})}
const rows=[['ListOrderSublistExtrema','GroupListOrderSublistExtremaFreshRaw.lean','GroupListOrderSublistExtremaFreshRaw.log',[["List.Sublist.prod_le_prod'","Sublist_prod_le_prod'"],["List.SublistForall₂.prod_le_prod'","SublistForall₂_prod_le_prod'"],['List.one_le_prod_of_one_le','one_le_prod_of_one_le']],[]],['ListOrderSublistExtrema','GroupListOrderSublistExtremaFreshNorm.lean','GroupListOrderSublistExtremaFreshNorm.log',[["List.exists_lt_of_prod_lt'","exists_lt_of_prod_lt'"],["List.exists_le_of_prod_le'","exists_le_of_prod_le'"],['List.max_prod_le','max_prod_le'],['List.prod_min_le','prod_min_le'],['List.max_sum_le','max_sum_le'],['List.sum_min_le','sum_min_le']],['propext']]];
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
  const description='Full ordered finite sublist embedding and related sublist comparison, global finite inequality witnesses and elementwise maximal/minimal product/sum comparisons. Actual PA strictly increasing finite embedding/decomposition, paired map reads and indexed fold closures, with supplied order laws and primitive linear-order projections.';
  const e={source,sourceKind:'theorem',normalized:!!raw.length,mathlibTypeAxioms:raw,...(raw.length?{normalizedType:ty}:{}),encodingRoute:'PA-finite-index-graph-native-generic-fold',arithmeticStatement:description,bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate:c};
  auditExactMode(e,cmp,ft,raw.length?report:undefined);entries.push(e);
 }
}
copy(base+'generator/package-v216.mjs',fileURLToPath(import.meta.url));copy(base+'generator/build-one.sh',path.join(own,'build-one.sh'));
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
write(base+'README.md',`# Full ordered finite sublist, witnesses, extrema\n\nNine complete original arbitrary supplied ordered algebraic finite source types. Actual PA strictly increasing sublist embedding and decomposition supports both sublist comparisons; actual finite mapped paired index reads and strict witness transport support global inequality existence and elementwise min/max folds. The native proof uses clean primitive linear-order projections rather than derived lattice structures; no specialization. Three raw [] source declarations stock fresh addDecl, six raw [propext] source types stock fresh normalized typed-let. Native zero axes, actual PA receipt reach, opaque original source exclusion. Requires v205, v209, v210, v213, v215 in order.\n`);
console.log('PASS',entries.length,hf(base+'entries.json'));
