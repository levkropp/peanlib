import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {sha,run} from '../../tools/environment.mjs';
const cohort=path.dirname(fileURLToPath(import.meta.url)),repo=path.resolve(cohort,'../..'),entries=JSON.parse(fs.readFileSync(path.join(cohort,'entries.json'),'utf8'));
const mathlib=process.env.LEAN_PATH;if(!mathlib)throw Error('set pinned Mathlib LEAN_PATH');
const stock={...process.env,LEAN_PATH:'',LEAN_SRC_PATH:''},scratch=path.join(repo,'.work','fin-anti-multi-replay');
const zeroLine=n=>`'${n}' does not depend on any axioms\n`;
for(const e of entries){
 const cert=e.paCertificate,prior=path.dirname(path.join(repo,cert.evidence_path)),id=path.basename(prior),dir=path.join(scratch,id);fs.mkdirSync(dir,{recursive:true});
 const ev=JSON.parse(fs.readFileSync(path.join(prior,'evidence.json'),'utf8'));
 const oldFiles={'task.json':cert.task_sha256,'proof.json':cert.proof_sha256,'Replay.lean':cert.replay_sha256,'Arithmetic.lean':e.bridgeDependencies[0].sha256,'FiniteExact.lean':e.bridgeDependencies[1].sha256};
 for(const [f,h]of Object.entries(oldFiles)){const bytes=fs.readFileSync(path.join(prior,f),'utf8');if(sha(bytes)!==h)throw Error(`${id}/${f} immutable prior bytes differ`);fs.writeFileSync(path.join(dir,f),bytes);}
 const ex=cert.exact_import,newFiles={MultiAnti:[ex.comparison_path,ex.comparison_sha256],FreshMulti:[ex.fresh_import_path,ex.fresh_import_sha256]};
 for(const [module,[f,h]]of Object.entries(newFiles)){const bytes=fs.readFileSync(path.join(repo,f),'utf8');if(sha(bytes)!==h)throw Error(`${f} comparison/fresh bytes differ`);fs.writeFileSync(path.join(dir,module+'.lean'),bytes);}
 const lean=(module,env)=>run('lean',['--root=.','-o',module+'.olean',module+'.lean'],{cwd:dir,env});
 const local={...stock,LEAN_PATH:dir},math={...stock,LEAN_PATH:dir+path.delimiter+mathlib};
 if(lean('Replay',stock)!==ev.standalone)throw Error('stock standalone positive receipt mismatch');
 const arith=lean('Arithmetic',local);if(!arith.includes(zeroLine('Replay.arithmetic'))||!arith.trim().split('\n').every(x=>x.endsWith('does not depend on any axioms')))throw Error('positive arithmetic proof axiom output');
 const priorNative=lean('FiniteExact',math);if(!priorNative.trim().split('\n').every(x=>x.endsWith('does not depend on any axioms')))throw Error('prior native proof axiom output');
 if(lean('MultiAnti',math)!==zeroLine(ex.theorem))throw Error('new comparison axiom output');
 const fresh=run('lean',['FreshMulti.lean'],{cwd:dir,env:math}),report=fs.readFileSync(path.join(repo,ex.fresh_import_report_path),'utf8');if(sha(report)!==ex.fresh_import_report_sha256||fresh!==report)throw Error('independent fresh stock source report mismatch');
 console.log(e.source,'fresh stock positive PA receipt and original source typed-let verified');
}