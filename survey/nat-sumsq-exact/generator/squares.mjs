import '../../tools/proofs.mjs';
import {declareCount} from '../../tools/counting.mjs';
import {count} from '../../tools/count-graph.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,lemma,apply,use,have,spec,invoke,induct,absurd,congr,request,entries,cases,mp} from '../../tools/calculus.mjs';
import {refl,zero,fromEq,trans,conflict,change,ne,posMul,leLt,ltLe,weaken,posSucc,strict,notLe,plus,plusLt,times,convert,eqLE} from '../../tools/order.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
const [n,x,y,z]=vars('n sum prev output');
const Hit=i=>eq(i,i), F=(n,x)=>count(Hit,n,x);
declareCount('scope_sum_one_squares',[],Hit);
const base=gen(x,intro(apply('scope_sum_one_squares_at_zero',[x])));
const split=[F(n,y),and(imp(Hit(n),eq(x,s(y))),imp(neg(Hit(n)),eq(x,y)))];
const step=gen(x,intro(obtain(y,and(...split),apply('scope_sum_one_squares_peel',[n,x]),unpack(split,'hyp',via(s(y),mp(Hit(n),left(imp(neg(Hit(n)),eq(x,y)),'hyp'),'rfl'),['congrS',invoke([z],[F(n,z)],eq(z,n),[y])])))));
lemma('scope_sum_one_squares_value',[],[],all(n,all(x,imp(F(n,x),eq(x,n)))),induct(n,base,step));
const whole=id=>{const t=entries.get(id);return every(t.xs,impl(...t.hs,t.goal))};
const ids=['scope_sum_one_squares_total','scope_sum_one_squares_value'];
lemma('scope_sum_one_squares_bundle',[],[],conj(...ids.map(whole)),pack(...ids.map(x=>use(x))));
const proof=request('scope_sum_one_squares_bundle'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);
const worker=prover([]);try{if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,issues:x.issues?.slice(0,6).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));}else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(r.ok){saveResult(r,'.work/nat-sumsq172/receipt');console.log('retained',installReplayArtifacts(r,'.work/nat-sumsq172/receipt'));console.log('stock',r.evidence.sha256.task)}else{console.log(r.trial?.issues?.slice(0,4));process.exitCode=1}}}finally{await worker.close()}
