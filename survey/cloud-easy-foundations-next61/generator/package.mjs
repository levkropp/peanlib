import fs from 'node:fs';
import path from 'node:path';
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {fileURLToPath} from 'node:url';
import {auditExactMode,normalizedTypeForDeclaration} from '../../../tools/scope-coverage.mjs';
import {loadStorage} from '../../../tools/artifact-storage.mjs';
const root=fileURLToPath(new URL('../../../',import.meta.url)),base='survey/cloud-easy-foundations-next61/';
const read=p=>fs.readFileSync(path.join(root,p),'utf8').replaceAll('\r\n','\n'),sha=x=>createHash('sha256').update(x).digest('hex'),json=p=>JSON.parse(read(p)),stage=p=>base+p;
const list=p=>{const j=json(p);return Array.isArray(j)?j:j.entries};
function cReceipt(id){const e='evidence/'+id+'.json',r=json(e);return {evidence_path:e,task_path:'tasks/'+id+'.json',proof_path:'proofs/'+id+'.json',replay_path:'replays/'+id+'.lean',task_sha256:r.sha256.task,proof_sha256:r.sha256.proof,replay_sha256:r.sha256.replay,zero_axiom_declarations:r.zeroAxiomDeclarations,kernel:true,standalone:true,exact_comparison_status:'scope_exact_import_verified',exact_comparison_test_axioms:[]}}
function support(id){const r=json('evidence/'+id+'.json');return {id,task:r.sha256.task,replay:r.sha256.replay}}
function dep(p){return {path:p,sha256:sha(read(p)),axioms:[]}}
function checkCanonical(c){const t=c.task_path??path.posix.join(path.posix.dirname(c.evidence_path),'task.json'),p=c.proof_path??path.posix.join(path.posix.dirname(c.evidence_path),'proof.json'),r=c.replay_path??path.posix.join(path.posix.dirname(c.evidence_path),'Replay.lean');assert.equal(sha(read(t)),c.task_sha256);assert.equal(sha(loadStorage(root).bytes(p,c.proof_sha256)),c.proof_sha256);assert.equal(sha(read(r)),c.replay_sha256)}
const result=[];
function add({source,dst,bridge,fresh,report,raw=[],deps,graph=[],receipt,route,statement}){
 checkCanonical(receipt);const cmp=read(bridge),check=read(fresh),rpt=read(report),norm=raw.length>0;
 const normalizedType=norm?normalizedTypeForDeclaration(cmp,dst):undefined;
 const expected="'"+dst+"' does not depend on any axioms\n";
 assert.ok(rpt.includes(expected),source+' missing actual saved theorem audit');
 if(!norm){assert.match(rpt,new RegExp('checked_[a-zA-Z_]+\\x27 does not depend on any axioms'));assert.ok(rpt.includes('[]\n'),source+' missing empty raw type audit')}
 const exact_import={theorem:dst,comparison_path:bridge,comparison_sha256:sha(cmp),fresh_import_path:fresh,fresh_import_sha256:sha(check),kernel:true,fresh_import:true,axioms:[],additional_premises:[],normalized:norm,source_type_axioms:raw,fresh_check_kind:norm?'kernel_defeq_typed_let':'raw_source_declaration',...(norm?{normalized_type:normalizedType,fresh_import_report_path:report,fresh_import_report_sha256:sha(rpt)}:{})};
 const paCertificate={...receipt,exact_import};
 const e={source,sourceKind:'theorem',encodingRoute:route,mathlibTypeAxioms:raw,normalized:norm,...(norm?{normalizedType}:{}),arithmeticStatement:statement,bridge:dst,bridgeFile:bridge,bridgeSHA256:sha(cmp),bridgeKernelChecked:true,bridgeAxioms:[],bridgeDependencies:deps.map(dep),graphSupport:graph,paCertificate};
 auditExactMode(e,cmp,check,norm?rpt:undefined);result.push(e)
}
const fibRoot=list('survey/nat-rootlane-fastfib/entries.json')[0].paCertificate,fb='survey/nat-rootlane-fastfib/evidence/scope_fastfib_step/GraphBridge.lean';
for(const [name,d] of [['isFibAux_zero','zero'],['isFibAux_one','one'],['isFibAux_two_mul','even'],['isFibAux_two_mul_add_one','odd'],['isFibAux_two_mul_done','evenDone'],['isFibAux_two_mul_add_one_done','oddDone']]){
 const zero=d==='zero',receipt=zero?cReceipt('fib_start_zero'):fibRoot;
 add({source:'Mathlib.Meta.NormNum.'+name,dst:'Peanlib.FibAux.'+d,bridge:stage('fib/FibAux.lean'),fresh:stage('fib/FreshFibAux.lean'),report:stage('fib/FreshFibAux.log'),deps:[fb,stage('fib/FibStartSupport.lean')],graph:['fib_total','fib_start_one',...(!zero?['fib_start_zero']:[])].map(support),receipt,route:'PA-fibonacci-base-and-doubling-pair-reflection',statement:'Actual PA numerical Fibonacci graph base witnesses and checked even/odd doubling pair; full original reflection propositions and input equalities retained.'})
}
add({source:'_private.Mathlib.Tactic.NormNum.Irrational.0.Mathlib.Meta.NormNum.not_power_nat_of_bounds',dst:'Peanlib.PowerBounds.notPowerBounds',bridge:stage('power/PowerBounds.lean'),fresh:stage('power/FreshPowerBounds.lean'),report:stage('power/FreshPowerBounds.log'),raw:['propext'],deps:[stage('power/GraphBridge.lean')],graph:['power_total'].map(support),receipt:cReceipt('power_mono_base'),route:'PA-natural-power-monotonicity-bounds-no-intermediate-power',statement:'Actual PA monotone power graph implies no natural base power strictly between consecutive base powers.'})
add({source:'List.keys_kerase',dst:'Peanlib.SigmaKeyPort.keysErase',bridge:stage('sigma/SigmaKeyPort.lean'),fresh:stage('sigma/FreshSigmaKeyPort.lean'),report:stage('sigma/FreshSigmaKeyPort.log'),deps:['survey/finite-data/sigma-erase/receipt/GroupedPort.lean'],receipt:list('survey/finite-data/sigma-erase/evidence-fragment.json')[0].paCertificate,route:'PA-finite-first-key-erase-index-split',statement:'Actual PA strict finite index and retained-payload graph derives first key split and absence; native list erase transport preserves all supplied dependent payload and decidable key hypotheses.'})
for(const [src,d] of [['trichotomous','trich'],['asymm','asymm']]){
 add({source:'List.Shortlex.'+src,dst:'Peanlib.ShortlexPorts.'+d,bridge:stage('shortlex/ShortlexPorts.lean'),fresh:stage('shortlex/FreshShortlexPorts.lean'),report:stage('shortlex/FreshShortlexPorts.log'),deps:['survey/cloud-order-compare-tags-exact/Arithmetic.lean','survey/cloud-order-compare-tags-exact/CompareTagExact.lean'],receipt:list('survey/cloud-order-compare-tags-exact/entries.json')[0].paCertificate,route:'PA-finite-length-three-way-order-tag-and-native-list-lex',statement:'Actual PA LT/EQ/GT tag comparison certifies numeric length order alternatives; native structural lex proof under the original supplied trichotomy or asymmetry hypothesis.'})
}
if(fs.existsSync(path.join(root,stage('mersenne/FreshMersennePos.log')))){
 let raw=JSON.parse(read(stage('mersenne/FreshMersennePos.log')).split('\n')[0]);
 add({source:'Mathlib.Meta.Positivity.mersenne_pos_of_pos',dst:'Peanlib.MersennePos.positive',bridge:stage('mersenne/MersennePos.lean'),fresh:stage('mersenne/FreshMersennePos.lean'),report:stage('mersenne/FreshMersennePos.log'),raw,deps:['survey/nat-rootlane-mersenne-basic/evidence/scope_mersenne_basic/GraphBridge.lean','survey/nat-rootlane-mersenne-basic/evidence/scope_mersenne_basic/Exact.lean'],receipt:list('survey/nat-rootlane-mersenne-basic/entries.json')[0].paCertificate,route:'PA-Mersenne-graph-positivity-reflection',statement:'Actual PA positive power graph and Mersenne predecessor relation, forward positivity implication used by reflection.'})
}
if(process.argv.includes('--write'))fs.writeFileSync(path.join(root,base+'entries.json'),JSON.stringify(result,null,2)+'\n');else assert.deepEqual(json(base+'entries.json'),result);
console.log(result.length+' exact source records independently reproduced.')
