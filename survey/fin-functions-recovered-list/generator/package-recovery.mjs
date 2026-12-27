import fs from 'node:fs';import path from 'node:path';import assert from 'node:assert/strict';
import {sha} from '../peanlib-release-cloud/tools/environment.mjs';
import {auditExactMode,normalizedTypeForDeclaration} from '../peanlib-release-cloud/tools/scope-coverage.mjs';
const root=path.resolve('../peanlib-release-cloud'),own=process.cwd();
const kind=process.argv[2],bin=kind==='binomial';
assert.ok(bin||kind==='list');
const release=path.join(own,'release-recovered-'+kind), base='survey/fin-functions-recovered-'+kind+'/', host=base+'host/';
const read=p=>fs.readFileSync(p,'utf8').replaceAll('\r\n','\n'),json=p=>JSON.parse(read(p)),out=p=>path.join(release,p),write=(p,data)=>{fs.mkdirSync(path.dirname(out(p)),{recursive:true});fs.writeFileSync(out(p),data)},copy=(p,src)=>write(p,read(src)),hf=p=>sha(read(out(p))),pr=p=>path.join(root,p);
assert.ok(!fs.existsSync(out('ledger.json')));
const receiptNames=bin?['nat_choose_eq_factorial_div_factorial','nat_add_choose_mul_factorial_mul_factorial','nat_choose_one_right','nat_choose_succ_succ','nat_add_one_mul_choose_eq','factorial_total']:['list-sort-insert-core'];
const receipt=(id)=>{const d=bin?['tasks/'+id+'.json','proofs/'+id+'.json','replays/'+id+'.lean','evidence/'+id+'.json']:['task.json','proof.json','Replay.lean','evidence.json'].map(n=>'survey/finite-data/list-sort-insert-core/receipt/'+n);
const r=json(pr(d[3]));for(let i=0;i<3;i++)assert.equal(sha(read(pr(d[i]))),r.sha256[['task','proof','replay'][i]]);return {task_path:d[0],proof_path:d[1],replay_path:d[2],evidence_path:d[3],sha256:r.sha256,zeroAxiomDeclarations:r.zeroAxiomDeclarations};};
const certs=receiptNames.map(receipt);
const module=bin?'PairBinomial':'ListRingMore',bridge=host+module+'.lean';copy(bridge,module+'.lean');copy(host+module+'.log',module+'.log');
let files,deps=[];
if(bin){
  files=['PeanlibShared','PeanlibPorts00','PeanlibPorts01','PeanlibPorts02','PeanlibPorts03','PeanlibPorts04','PeanlibPure'];
  for(const n of files){copy(host+n+'.lean',n+'.lean');copy(host+n+'.log',n+'.log');deps.push({path:host+n+'.lean',sha256:hf(host+n+'.lean'),axioms:[]});}
  copy(base+'generator/prepare-canonical-binomial.mjs','prepare-canonical-binomial.mjs');
}else{
  const map={Replay:'survey/finite-data/list-sort-insert-core/receipt/Replay.lean',MatrixSupport:'survey/fin-functions-v163/host/MatrixSupport.lean',ReflectionSupport:'survey/fin-functions-v163/host/ReflectionSupport.lean',ListAntiFold:'survey/fin-functions-v205/host/ListAntiFold.lean',ListAlternatingFold:'survey/fin-functions-v209/host/ListAlternatingFold.lean',ListFinitePredPower:'survey/fin-functions-v213/host/ListFinitePredPower.lean',ListRelFold:'survey/fin-functions-v210/host/ListRelFold.lean'};
  for(const [n,p] of Object.entries(map)){assert.equal(sha(read(n+'.lean')),sha(read(pr(p))));deps.push({path:p,sha256:sha(read(pr(p))),axioms:[]});copy(host+n+'.log',n+'.log');}
}
const rows=bin?['binomial_eq_choose','binomial_spec','binomial_one','binomial_succ_succ','succ_mul_binomial'].map((n,i)=>[n,'Nat.'+n,'FreshPairBinomial',certs[i],i]):[['sum_zipWith_distrib_left','List.sum_zipWith_distrib_left','FreshListRingMoreraw',certs[0],0],['sum_le_foldr_max','List.sum_le_foldr_max','FreshListRingMorenormalized',certs[0],0]];
const old=new Set([...json(pr('sources/scope-evidence.json')).entries.filter(e=>e.sourceKind==='theorem'&&e.paCertificate?.exact_import).map(e=>e.source),...json(pr('sources/comparisons.json')).declarations.map(e=>e.name)]);
const entries=[];
for(const [n,source,freshName,r,i] of rows){
  assert.ok(!old.has(source),'duplicate '+source);
  const fresh=host+freshName+'.lean';copy(fresh,freshName+'.lean');copy(host+freshName+'.log',freshName+'.log');
  const logs=read(freshName+'.log').trimEnd().split('\n');const log=logs.slice(i*2,i*2+2).join('\n')+'\n';const raw=JSON.parse(logs[i*2]);
  const theorem='Peanlib.'+module+'.exact_'+n;assert.equal(logs[i*2+1],"'"+theorem+"' does not depend on any axioms");
  const normalized=raw.length>0,ty=normalized?normalizedTypeForDeclaration(read(out(bridge)),theorem):null,
    report=host+'ExactImport-'+n+'.log';write(report,log);
  const exact={theorem,comparison_path:bridge,comparison_sha256:hf(bridge),fresh_import_path:fresh,fresh_import_sha256:hf(fresh),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized,fresh_check_kind:normalized?'kernel_defeq_typed_let':'raw_source_declaration',source_type_axioms:raw,...(normalized?{normalized_type:ty,fresh_import_report_path:report,fresh_import_report_sha256:hf(report)}:{})};
  const {task_path,proof_path,replay_path,evidence_path,sha256,zeroAxiomDeclarations}=r;
  const supporting=bin?certs.filter(c=>c!==r).map(({zeroAxiomDeclarations,...e})=>e):[];
  const paCertificate={task_path,proof_path,replay_path,evidence_path,task_sha256:sha256.task,proof_sha256:sha256.proof,replay_sha256:sha256.replay,zero_axiom_declarations:zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[],exact_import:exact,...(supporting.length?{supporting_pa_certificates:supporting}:{})};
  const e={source,sourceKind:'theorem',normalized,mathlibTypeAxioms:raw,...(normalized?{normalizedType:ty}:{}),encodingRoute:bin?'PA-choose-factorial-closed-form-native-two-element-finite-representative':'PA-finite-index-graph-native-generic-fold',arithmeticStatement:bin?'Actual full polymorphic two-element binomial coefficient statement (including supplied DecidableEq and original updates), transported through independently reproducible canonical choose/factorial PA theorems.':'Actual finite index PA traversal through complete original generic list fold laws with supplied algebraic/order assumptions.',bridge:theorem,bridgeFile:bridge,bridgeSHA256:hf(bridge),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps,paCertificate};
  auditExactMode(e,read(out(bridge)),read(out(fresh)),normalized?log:undefined);entries.push(e);
}
copy(base+'generator/package-recovery.mjs','package-recovery.mjs');
copy(base+'generator/fresh-gen.py','fresh-gen.py');
copy(base+'generator/build-one.sh','build-one.sh');
if(!bin){copy(base+'generator/build-splitby-isolated.sh','build-splitby-isolated.sh');copy(host+'SplitBy.log','SplitBy.log');write(base+'generator/SplitBy-source-pin.txt','Mathlib pinned commit 0df444a360eaa60ab8c11dca51a86af692955474\nMathlib/Data/List/SplitBy.lean exact Git blob dd8a13e26bd9385424c31c5b995183a0a576fd02\n');}
write(base+'entries.json',JSON.stringify(entries,null,2)+'\n');
write('ledger.json',JSON.stringify({mathlibRevision:'0df444a360eaa60ab8c11dca51a86af692955474',leanVersion:'4.33.1',entries},null,2)+'\n');
write(base+'README.md','# Recovered exact finite arithmetic source proofs\n\nSource types and saved theorems independently checked in official stock Lean 4.33.1. Complete PA receipts are immutable published dependencies. No source theorem used transitively including opaque values. These files replace unrecoverable transient scratch evidence with freshly checked evidence.\n');
console.log('PASS',kind,entries.length,hf(base+'entries.json'),hf('ledger.json'));
