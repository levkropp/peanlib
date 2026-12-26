import '../../tools/proofs.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,lemma,apply,use,have,spec,invoke,induct,absurd,congr,request,entries,cases,mp} from '../../tools/calculus.mjs';
import {refl,zero,fromEq,conflict,change,posSucc,leLt,weaken,notLe,strict,ne} from '../../tools/order.mjs';
import {power as P} from '../../tools/graphs.mjs';
import {divides as D} from '../../tools/sequence.mjs';
import {pos,dvdLE,iff} from '../../tools/divisibility.mjs';
import {readPower,samePower} from '../../tools/recursion.mjs';
import {onePower,stepPower,zeroPower} from '../../tools/power.mjs';
import {growsPow} from '../../tools/log-order.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const [a,b,n,x,k,y,z,i,j]=vars('a b n x k y z i j');
const F=(a,b)=>{const [n,x]=vars('exponent power');return exists([n,x],and(P(a,s(n),x),neg(D(x,b))))};
const rhs=(a,b)=>and(neg(eq(a,1)),lt(0,b));
const oneVal=via(1,spec(j,P(1,j,1),s(n),use('power_one_base')), 'ring'); // use actual same graph below
const oneEq=samePower(1,s(n),x,1,change(t=>P(t,s(n),x),a,1,'hyp','hyp'),spec(j,P(1,j,1),s(n),use('power_one_base')));
const noOne=intro(mp(D(x,b),'hyp',change(t=>D(t,b),1,x,sym(oneEq),use('one_divides',b))));
const noZero=intro(mp(D(x,b),'hyp',change(t=>D(x,t),0,b,sym(),witness(0,'ring'))));
const fw=obtainAll([n,x],and(P(a,s(n),x),neg(D(x,b))),'hyp',unpack([P(a,s(n),x),neg(D(x,b))],'hyp',both(noOne,pos(b,noZero))));
const zpow=apply('power_zero_base',[b,x],[change(t=>P(t,s(b),x),a,0,'hyp','hyp')]);
const noZeroDvd=intro(mp(eq(0,b),ne(0,b,'hyp'),sym(apply('dvd_zero_left',[b],[change(t=>D(t,b),x,0,zpow,'hyp')]))));
const aBig=strict(1,a,pos(a),intro(mp(eq(a,1),'hyp',sym())));
const size=leLt(b,s(b),x,use('le_succ',b),growsPow(a,s(b),x,aBig,'hyp'));
const forbid=intro(absurd(conflict(b,x,size,dvdLE(x,b,'hyp',intro(mp(eq(0,b),ne(0,b,'hyp'),sym()))))));
lemma('scope_finite_multiplicity_bound',[a,b,x],[neg(eq(a,1)),lt(0,b),P(a,s(b),x)],neg(D(x,b)),cases(neg(D(x,b)),eq(a,0),noZeroDvd,forbid));
const bw=unpack([neg(eq(a,1)),lt(0,b)],'hyp',readPower(a,s(b),x,witnesses([b,x],both('hyp',apply('scope_finite_multiplicity_bound',[a,b,x])))));
lemma('scope_finite_multiplicity',[a,b],[],iff(F(a,b),rhs(a,b)),both(intro(fw),intro(bw)));
const Fm=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))};
lemma('scope_finite_multiplicity_bundle',[],[],and(Fm('scope_finite_multiplicity'),Fm('scope_finite_multiplicity_bound')),both(use('scope_finite_multiplicity'),use('scope_finite_multiplicity_bound')));
const proof=request('scope_finite_multiplicity_bundle'),task=['pa',proof[1],'?'];console.log('candidate bytes',JSON.stringify(proof).length);const worker=prover([]);try{if(process.env.TRIAL){let t=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(t.results.map(r=>({ok:r.ok,issues:r.issues?.slice(0,4).map(({reason,path,goal})=>({reason,path,goal}))}))));process.exitCode=t.results.every(r=>r.ok)?0:1}else{const R=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!R.ok){console.log(R.trial?.issues?.slice(0,4));process.exitCode=1}else{saveResult(R,'.work/finite-multiplicity160/finite');console.log('checked',R.evidence.sha256.task)}}}finally{await worker.close()}
