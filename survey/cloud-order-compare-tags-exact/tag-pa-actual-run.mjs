import {resolve,join} from 'node:path';import {pathToFileURL} from 'node:url';import {writeFileSync,mkdirSync} from 'node:fs';
const [base,out]=process.argv.slice(2),root=resolve(base);const mod=n=>import(pathToFileURL(join(root,'tools',n+'.mjs')));
const {vars,v,add,eq,le,congr,via,sym,lemma,apply,use,conj,pack,entries,request}=await mod('calculus');await mod('proofs');const {addRightCan}=await mod('divisibility');
const [x,y,z,w,p,q,r,t,u,k]=vars('x y z w p q r t u k');
const plusEq=(a,b,c,d='hyp')=>congr(v('h'),add(v('h'),c),a,b,d); // use shared binder identity below
const apAdd=(a,b,c,d='hyp')=>{const h=v('h');return congr(h,add(h,c),a,b,d)};
const names=[];const put=(n,xs,hs,g,proof)=>{n='compare_tag_'+n;lemma(n,xs,hs,g,proof);names.push(n)};
put('complement_unique',[x,y,w],[eq(add(x,y),2),eq(add(w,y),2)],eq(x,w),addRightCan(x,w,y,via(2,'hyp',sym())));
put('swap_equal_forward',[x,y,z,w],[eq(add(x,y),2),eq(add(z,w),2),eq(y,z)],eq(x,w),addRightCan(x,w,y,via(2,'hyp',add(z,w),sym(),add(y,w),apAdd(z,y,w,sym()),'ring')));
// same relation with directed swapping, arithmetic not a general native order axiom
put('swap_equal_backward',[x,y,z,w],[eq(add(x,y),2),eq(add(z,w),2),eq(x,w)],eq(y,z),addRightCan(y,z,x,via(add(x,y),'ring',2,'hyp',add(z,w),sym(),add(w,z),'ring',add(x,z),apAdd(w,x,z,sym()),'ring')));
put('graph_unique',[r,t,p,q],[eq(add(r,p),add(1,q)),eq(add(t,p),add(1,q))],eq(r,t),addRightCan(r,t,p,via(add(1,q),'hyp',sym())));
put('graph_reverse',[r,w,p,q],[eq(add(r,w),2),eq(add(r,p),add(1,q))],eq(add(w,q),add(1,p)),addRightCan(add(w,q),add(1,p),r,via(add(add(r,w),q),'ring',add(2,q),apAdd(add(r,w),2,q),add(add(1,q),1),'ring',add(add(r,p),1),apAdd(add(1,q),add(r,p),1,sym()),'ring')));
put('graph_recode',[r,t,p,q,u,k],[eq(add(r,p),add(1,q)),eq(add(t,u),add(1,k)),eq(add(p,k),add(q,u))],eq(r,t),addRightCan(r,t,add(p,k),via(add(add(r,p),k),'ring',add(add(1,q),k),apAdd(add(r,p),add(1,q),k),add(add(1,k),q),'ring',add(add(t,u),q),apAdd(add(1,k),add(t,u),q,sym()),add(add(q,u),t),'ring',add(add(p,k),t),apAdd(add(q,u),add(p,k),t,sym()),'ring')));
put('graph_lt',[r],[eq(add(r,1),add(1,0))],eq(r,0),addRightCan(r,0,1,via(add(1,0),'hyp','ring')));
put('graph_eq',[r,p],[eq(add(r,p),add(1,p))],eq(r,1),addRightCan(r,1,p));
put('graph_gt',[r],[eq(add(r,0),add(1,1))],eq(r,2),via(add(r,0),'ring',via(add(1,1),'hyp','ring')));
// Actual finite arithmetic output characterization by branch: if two tags produce same output then their signed bit balance is equal.
put('graph_balance',[r,p,q,u,k],[eq(add(r,p),add(1,q)),eq(add(r,u),add(1,k))],eq(add(p,k),add(q,u)),addRightCan(add(p,k),add(q,u),r,via(add(add(r,p),k),'ring',add(add(1,q),k),apAdd(add(r,p),add(1,q),k),add(add(1,k),q),'ring',add(add(r,u),q),apAdd(add(1,k),add(r,u),q,sym()),'ring')));
const joint='compare_tag_joint';lemma(joint,[],[],conj(...names.map(n=>entries.get(n).formula)),pack(...names.map(n=>use(n))));const proof=request(joint),task=['pa',proof[1],'?'];mkdirSync(out,{recursive:true});writeFileSync(join(out,'task.json'),JSON.stringify(task)+'\n');writeFileSync(join(out,'draft.json'),JSON.stringify(proof)+'\n');writeFileSync(join(out,'targets.json'),JSON.stringify(names.map(n=>({name:n,formula:entries.get(n).formula})),null,2)+'\n');console.log('planned',names.length,JSON.stringify(proof).length);
const {prover,saveResult,installReplayArtifacts}=await mod('prover');const worker=prover([]);try {const res=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!res.ok){console.log(JSON.stringify(res.trial?.issues));process.exitCode=1}else{const d=join(out,'actual');console.log(JSON.stringify(saveResult(res,d)));installReplayArtifacts(res,d)}}finally{await worker.close()}
