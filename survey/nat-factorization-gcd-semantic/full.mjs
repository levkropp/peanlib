import '../../tools/proofs.mjs';
import {factorization as F,facAt} from '../../survey/nat-factorization-mul-semantic/factorization-helpers.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,lemma,apply,use,have,spec,invoke,induct,absurd,congr,request,entries,cases,mp} from '../../tools/calculus.mjs';
import {refl,zero,fromEq,trans,conflict,change,ne,posMul,leLt,ltLe,weaken,posSucc,strict,notLe,plus,plusLt,cancel,convert,eqLE} from '../../tools/order.mjs';
import {divides as D,prime as Pr} from '../../tools/sequence.mjs';
import {power as P,gcd as G,lcm as L,minimum as Min,maximum as Max,sub as Sub,quotient as Q} from '../../tools/graphs.mjs';
import {forward,reverse,pos,addCan} from '../../tools/divisibility.mjs';
import {ga,gb,intoG,useG} from '../../tools/euclid.mjs';
import {pick} from '../../tools/truncated.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
const [a,b,p,e,f,z,g,l,w,u,x,y,n,d,q,j,k,t,c]=vars('a b p e f z gcd lcm productCount gcdCount x y n d quotient j k t c');
const nz=n=>neg(eq(n,0));
const facVal=(n,p,g)=>F(n,p,g);
const valueAt=(n,p,e,g,body='hyp')=>invoke([j],[F(n,p,j)],g(j),[e],['hyp'],body);
const facZero=(n,p,e,h)=>valueAt(n,p,e,j=>eq(j,0),h);
const getNonprime=(n,p,e)=>facZero(n,p,e,apply('scope_factorization_nonprime',[n,p]));
const zeroFac=(p,e)=>facZero(0,p,e,use('scope_factorization_zero',p));
const facEqual=(n,p,e,f)=>apply('scope_factorization_unique',[n,p,e,f]);
const facLE=(a,b,p,e,f,dvd='hyp',na='hyp',nb='hyp')=>invoke([x,y],[F(a,p,x),F(b,p,y)],le(x,y),[e,f],['hyp','hyp'],apply('scope_factorization_le_of_dvd',[p,a,b],[dvd,na,nb]));
const facMul=(a,b,p,z,e,f,fa='hyp',fb='hyp',fz='hyp',na='hyp',nb='hyp')=>invoke([j,k,t],[F(mul(a,b),p,j),F(a,p,k),F(b,p,t)],eq(j,add(k,t)),[z,e,f],[fz,fa,fb],apply('scope_factorization_mul_nonzero',[p,a,b],[na,nb]));
const powDiv=(p,n,k)=>{const x=v('pow');return all(x,imp(P(p,k,x),D(x,n)))};
const facLow=(n,p,k)=>facAt(n,p,j=>le(k,j));
const lowFromActual=(n,p,e,k,low='hyp')=>gen(j,intro(change(t=>le(k,t),e,j,facEqual(n,p,e,j),low)));
const powerIff=(p,k,n,nn='hyp')=>apply('scope_factorization_pow_dvd_iff_le',[p,k,n],['hyp',nn]);
const powerDiv=(p,k,n,e,low='hyp')=>reverse(powDiv(p,n,k),facLow(n,p,k),powerIff(p,k,n),lowFromActual(n,p,e,k,low));
const powerDivAt=(p,k,n,e,x,low='hyp',pw='hyp')=>{const h=v('power');return invoke([h],[P(p,k,h)],D(h,n),[x],[pw],powerDiv(p,k,n,e,low))};
const facLowFromPow=(p,k,n,e,pw)=>valueAt(n,p,e,j=>le(k,j),forward(powDiv(p,n,k),facLow(n,p,k),powerIff(p,k,n),pw));
const gNz=intro(mp(eq(a,0),'hyp',apply('dvd_zero_left',[a],[change(t=>D(t,a),g,0,'hyp',ga(a,b,g))])));
lemma('scope_fac_gcd_nonzero',[a,b,g],[nz(a),G(a,b,g)],nz(g),gNz);
const bothPow=(e,f,side)=>gen(x,intro(intoG(a,b,g,x,powerDivAt(p,side?e:f,a,e,x,side?refl(e):'hyp'),powerDivAt(p,side?e:f,b,f,x,side?'hyp':refl(f)))));
const upperA=facLE(g,a,p,z,e,ga(a,b,g));
const upperB=facLE(g,b,p,z,f,gb(a,b,g));
const primeA=eqLE(z,e,upperA,facLowFromPow(p,e,g,z,bothPow(e,f,true)));
const primeB=eqLE(z,f,upperB,facLowFromPow(p,f,g,z,bothPow(e,f,false)));
const nonPrimeA=via(0,getNonprime(g,p,z),sym(getNonprime(a,p,e)));
const nonPrimeB=via(0,getNonprime(g,p,z),sym(getNonprime(b,p,f)));
lemma('scope_factorization_gcd_full',[a,b,g,p,e,f,z],[nz(a),nz(b),G(a,b,g),F(a,p,e),F(b,p,f),F(g,p,z)],Min(e,f,z),
 have(nz(g),apply('scope_fac_gcd_nonzero',[a,b,g]),both(intro(cases(eq(z,e),Pr(p),primeA,nonPrimeA)),intro(cases(eq(z,f),Pr(p),primeB,nonPrimeB)))));
const glEq=apply('gcd_mul_lcm',[a,b,g,l]);
const lNz=intro(mp(eq(0,mul(a,b)),ne(0,mul(a,b),posMul(a,b,pos(a),pos(b))),via(mul(g,l),via(mul(g,0),sym(use('mul_zero',g)),congr(t,mul(g,t),0,l,sym())),glEq)));
const eqAB=facMul(a,b,p,w,e,f);
const eqGL=facMul(g,l,p,w,u,z,'hyp','hyp',change(t=>F(t,p,w),mul(a,b),mul(g,l),sym(glEq),'hyp'));
const eqSums=via(w,sym(eqGL),eqAB);
const minU=apply('scope_factorization_gcd_full',[a,b,g,p,e,f,u]);
const lmA=addCan(z,f,e,change(t=>eq(add(t,z),add(e,f)),u,e,pick('min',e,f,u,true,'hyp',minU),eqSums));
const lmB=addCan(z,e,f,via(add(e,f),change(t=>eq(add(t,z),add(e,f)),u,f,pick('min',e,f,u,false,'hyp',minU),eqSums),use('add_comm',e,f)));
lemma('scope_factorization_lcm_full',[a,b,l,p,e,f,z],[nz(a),nz(b),L(a,b,l),F(a,p,e),F(b,p,f),F(l,p,z)],Max(e,f,z),
 useG(a,b,g,have(nz(g),apply('scope_fac_gcd_nonzero',[a,b,g]),have(nz(l),lNz,
 obtain(u,F(g,p,u),use('scope_factorization_total',g,p),obtain(w,F(mul(a,b),p,w),use('scope_factorization_total',mul(a,b),p),both(intro(lmA),intro(lmB))))))));
const dx=apply('mul_quotient_of_dvd',[d,n,q]);
const dNz=intro(mp(eq(n,0),'hyp',apply('dvd_zero_left',[n],[change(t=>D(t,n),d,0,'hyp','hyp')])));
const qNz=intro(mp(eq(n,0),'hyp',via(mul(d,q),sym(dx),mul(d,0),congr(t,mul(d,t),q,0),use('mul_zero',d))));
const divSum=facMul(d,q,p,e,f,z,'hyp','hyp',change(t=>F(t,p,e),n,mul(d,q),sym(dx),'hyp'));
const eqZNo=apply('rp_zero_equal',[z],[cancel(z,0,f,convert(add(z,f),add(0,f),add(f,z),f,change(t=>le(t,f),e,add(f,z),divSum,'hyp')))]);
const positiveDiv=have(nz(d),dNz,have(nz(q),qNz,both(intro(sym(divSum)),intro(eqZNo))));
const toZeroN=change(t=>F(t,p,e),n,0,'hyp','hyp');
const q0=apply('quotient_zero',[d,q],[change(t=>Q(t,d,q),n,0,'hyp','hyp')]);
const fq0=change(t=>F(t,p,z),q,0,q0,'hyp');
const subZeroCase=have(eq(e,0),valueAt(0,p,e,j=>eq(j,0),use('scope_factorization_zero',p)),have(eq(z,0),valueAt(0,p,z,j=>eq(j,0),use('scope_factorization_zero',p)),
 both(intro(via(add(f,0),congr(t,add(f,t),z,0),f,use('add_zero',f),0,apply('rp_zero_equal',[f],[change(t=>le(f,t),e,0,'hyp','hyp')]),sym())),intro('hyp'))));
const divZero=have(F(0,p,e),toZeroN,have(F(0,p,z),fq0,subZeroCase));
lemma('scope_factorization_div_full',[n,d,q,p,e,f,z],[D(d,n),Q(n,d,q),F(n,p,e),F(d,p,f),F(q,p,z)],Sub(e,f,z),cases(Sub(e,f,z),eq(n,0),divZero,positiveDiv));
const Fm=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))};
const ids=['power_total','scope_factorization_gcd_full','scope_factorization_lcm_full','scope_factorization_div_full'];
lemma('scope_fac_full_bundle',[],[],conj(...ids.map(Fm)),pack(...ids.map(x=>use(x))));
const proof=request('scope_fac_full_bundle'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);
const worker=prover([]);try{
 if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,issues:x.issues?.slice(0,3).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));}
 else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(r.ok){saveResult(r,'.work/factorization-full165/receipt');console.log('retained',installReplayArtifacts(r,'.work/factorization-full165/receipt'));console.log('stock',r.evidence.sha256.task)}else{console.log(r.trial?.issues?.slice(0,4));process.exitCode=1}}
}finally{await worker.close()}
