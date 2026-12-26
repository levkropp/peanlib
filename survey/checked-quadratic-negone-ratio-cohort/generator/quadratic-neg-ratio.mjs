import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,conj,all,every,ex,gen,gens,intro,intros,mp,ap,spec,pack,both,left,right,unpack,obtain,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,absurd,instantiate,request} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,ne,ltLe,leLt,weaken,change} from '../tools/order.mjs'
import {prime as Pr,divides as dvd} from '../tools/sequence.mjs'
import {power as P,quotient as Q,modEq as M,coprime as C} from '../tools/graphs.mjs'
import {iff,forward,reverse} from '../tools/divisibility.mjs'
import {msym,mtrans,changeM} from '../tools/modular.mjs'
import {bound} from '../tools/prime.mjs'
import {prover,saveResult,installReplayArtifacts} from '../tools/prover.mjs'
import {readFileSync} from 'node:fs'
const [p,k,l,w,x,y,z,b]=vars('prime pred half power x y inverse root');
const sq=x=>mul(x,x),f=eq(s(k),p),notZero=neg(M(p,y,0));
const sumCong=M(p,add(sq(x),sq(y)),0);
const negSumM=M(p,add(mul(k,sq(y)),sq(y)),0);
const negSum=change(v=>M(p,v,0),mul(p,sq(y)),add(mul(k,sq(y)),sq(y)),via(mul(s(k),sq(y)),rw(p,s(k),sym(),'rfl'),'ring'),apply('dvd_mod_eq_zero_nat',[p,mul(p,sq(y))],[witness(sq(y))]));
const ratioCong=apply('nat_mod_eq_add_right_cancel_prime',[p,sq(x),mul(k,sq(y)),sq(y)],[mtrans(p,add(sq(x),sq(y)),0,add(mul(k,sq(y)),sq(y)),'hyp',msym(p,add(mul(k,sq(y)),sq(y)),0,negSum))]);
lemma('scope_neg_ratio_congr',[p,k,x,y],[f,sumCong],M(p,sq(x),mul(k,sq(y))),ratioCong);
const ndvd=intro(mp(M(p,y,0),'hyp',apply('dvd_mod_eq_zero_nat',[p,y])));
const cop=apply('coprime_symm',[p,y],[reverse(C(p,y),neg(dvd(p,y)),apply('nat_prime_coprime_iff_not_dvd',[p,y]),ndvd)]);
const solve=apply('solve_linear_congruence',[y,p,1,1],[apply('gcd_one_of_coprime',[y,p],[cop]),use('one_divides',1),leLt(0,1,p,zero(1),bound(p))]);
const inv=M(p,mul(y,z),1),root=mul(x,z),r1=sq(root),r2=mul(k,sq(mul(y,z)));
const lift=changeM(p,r1,r2,mul(sq(x),sq(z)),mul(mul(k,sq(y)),sq(z)),apply('nat_mod_eq_mul_right',[p,sq(x),mul(k,sq(y)),sq(z)],[apply('scope_neg_ratio_congr',[p,k,x,y])]),'ring','ring');
const invsq=changeM(p,sq(mul(y,z)),1,sq(mul(y,z)),mul(1,1),apply('nat_mod_eq_mul',[p,mul(y,z),1,mul(y,z),1],['hyp','hyp']));
const down=changeM(p,r2,k,mul(k,sq(mul(y,z))),mul(k,1),apply('nat_mod_eq_mul_left',[p,sq(mul(y,z)),1,k],[invsq]));
const Sq=ex(b,M(p,sq(b),k));
lemma('scope_neg_ratio_square',[p,k,x,y],[Pr(p),f,notZero,sumCong],Sq,obtain(z,conj(lt(z,p),inv),solve,unpack([lt(z,p),inv],'hyp',witness(root,mtrans(p,r1,r2,k,lift,down)))));
function liftRaw(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,liftRaw(a[0],[x,...ctx]))}return [op,...a.map(x=>liftRaw(x,ctx))]}
const prev=JSON.parse(readFileSync('.work/quadratic-negone-checked/task.json'))[1][2],prior=liftRaw(prev);let core=prior,formal=[];for(let j=0;j<4;j++){formal.push(core.x);core=core.args[0]}
const premises=[Pr(p),f,Q(p,2,l),P(k,l,w),notZero,sumCong];
const law=ap(instantiate(formal,core,[p,k,l,w],'hyp'),[Pr(p),'hyp'],[f,'hyp'],[Q(p,2,l),'hyp'],[P(k,l,w),'hyp']);
const conclusion=neg(M(4,p,3));
lemma('scope_neg_ratio_linked',[],[prior],every([p,k,l,w,x,y],premises.reduceRight((r,h)=>imp(h,r),conclusion)),gens([p,k,l,w,x,y],intros(premises.length,forward(Sq,conclusion,law,apply('scope_neg_ratio_square',[p,k,x,y])))));
const proof=request('scope_neg_ratio_linked'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);const worker=prover([]);try{const r=(await worker.trials(task,[proof[2]])).results[0];console.log('linked',r.ok,JSON.stringify(r.issues?.map(i=>({reason:i.reason,path:i.path,goal:i.goal}))??[]).slice(0,5000));if(process.argv.includes('--verify')&&r.ok){const now=Date.now(),v=await worker.verify(task,proof,{retainArtifacts:true,receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!v.ok)throw Error('official verification failed');saveResult(v,'.work/quadratic-neg-ratio-checked');installReplayArtifacts(v,'.work/quadratic-neg-ratio-checked');console.log('checked',Date.now()-now,v.evidence.sha256.task)}}finally{await worker.close()}
