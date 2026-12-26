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

import {zeroPower,peelPower} from '../../tools/power.mjs';
import {powPos} from '../../tools/fact.mjs';
import {nonzero,bound} from '../../tools/prime.mjs';
const h=v("priorFactorResult");const formula=k=>{const [j,h]=vars('powResult expResult');return every([j,h],impl(P(n,k,j),F(j,p,h),eq(h,mul(k,e))))};
const base=gens([x,f],intros(2,via(0,invoke([u],[F(1,p,u)],eq(u,0),[f],[change(w=>F(w,p,f),x,1,zeroPower(n,x),'hyp')],use('scope_factorization_one',p)),'ring')));
const [t0,t1]=vars('priorPower priorFactor');const prev=invoke([t0,t1],[P(n,k,t0),F(t0,p,t1)],eq(t1,mul(k,e)),[y,w],['hyp','hyp']);
const valMul=invoke([z,j,h],[F(mul(y,n),p,z),F(y,p,j),F(n,p,h)],eq(z,add(j,h)),[f,w,e],[change(t=>F(t,p,f),x,mul(y,n),'hyp','hyp'),'hyp','hyp'],apply('scope_factorization_mul_nonzero',[p,y,n],[nonzero(y,powPos(n,k,y,pos(n))),'hyp']));
const nonzeroStep=peelPower(n,k,x,y,obtain(w,F(y,p,w),use('scope_factorization_total',y,p),via(add(w,e),valMul,add(mul(k,e),e),congr(u,add(u,e),w,mul(k,e),prev),'ring')));
const exZero=invoke([j],[F(0,p,j)],eq(j,0),[e],[change(t=>F(t,p,e),n,0,'hyp','hyp')],use('scope_factorization_zero',p));
const powZero=apply('power_zero_base',[k,x],[change(t=>P(t,s(k),x),n,0,'hyp','hyp')]);
const fZero=invoke([j],[F(0,p,j)],eq(j,0),[f],[change(t=>F(t,p,f),x,0,powZero,'hyp')],use('scope_factorization_zero',p));
const zeroStep=via(0,fZero,mul(s(k),0),'ring',congr(u,mul(s(k),u),0,e,sym(exZero)));
const step=gens([x,f],intros(2,cases(eq(f,mul(s(k),e)),eq(n,0),zeroStep,nonzeroStep)));
lemma('scope_factor_ext_pow',[n,p,e],[F(n,p,e)],all(k,formula(k)),induct(k,base,step));


import {primeFacLe} from '../../survey/nat-factorization-mul-semantic/divisor-valuation-helpers.mjs';
import {coprime as Coprime} from '../../tools/graphs.mjs';
const [R0,H0,K0,Y0]=vars('queried prime exponent value k output');
const Spike=(p,k,r,e)=>and(imp(eq(r,p),eq(e,k)),imp(neg(eq(r,p)),eq(e,0)));
const Single=(n,p,k)=>{const [r,e]=vars('query exponent');return every([r,e],impl(F(n,r,e),Spike(p,k,r,e)))};
const singleAt=(n,p,k,r,e,d='hyp')=>{const [q,u]=vars('query count');return invoke([q,u],[F(n,q,u)],Spike(p,k,q,u),[r,e],['hyp'],d)};
const spikeEq=(n,p,k,r,e,yes)=>mp(yes?eq(r,p):neg(eq(r,p)),yes?left(imp(neg(eq(r,p)),eq(e,0)),singleAt(n,p,k,r,e)):right(imp(eq(r,p),eq(e,k)),singleAt(n,p,k,r,e)));
const allNZ=(n,r,e)=>gen(j,intro(change(t=>nz(t),e,j,facEqual(n,r,e,j),'hyp')));
const prime1=invoke([j],[F(p,p,j)],eq(j,1),[e],[change(t=>F(p,t,e),R0,p,'hyp','hyp')],apply('scope_factorization_prime_self',[p]));
const prime0=['dne',intro(mp(eq(R0,p),'hyp',sym(apply('scope_factorization_prime_eq_of_nonzero',[p,R0],['hyp',allNZ(p,R0,e)]))))];
lemma('scope_prime_single_full',[p],[Pr(p)],Single(p,p,1),gens([R0,e],intro(both(intro(prime1),intro(prime0)))));
const powerEq=invoke([j,t],[P(p,K0,j),F(j,R0,t)],eq(t,mul(K0,H0)),[Y0,e],['hyp','hyp'],spec(k,(()=>{const [j,t]=vars('power result');return every([j,t],impl(P(p,k,j),F(j,R0,t),eq(t,mul(k,H0))))})(),K0,apply('scope_factor_ext_pow',[p,R0,H0])));
const spike1=mp(eq(R0,p),left(imp(neg(eq(R0,p)),eq(H0,0)),singleAt(p,p,1,R0,H0,apply('scope_prime_single_full',[p]))));
const spike0=mp(neg(eq(R0,p)),right(imp(eq(R0,p),eq(H0,1)),singleAt(p,p,1,R0,H0,apply('scope_prime_single_full',[p]))));
const pw1=via(mul(K0,H0),powerEq,mul(K0,1),congr(t,mul(K0,t),H0,1,spike1),use('mul_one',K0));
const pw0=via(mul(K0,H0),powerEq,mul(K0,0),congr(t,mul(K0,t),H0,0,spike0),use('mul_zero',K0));
lemma('scope_prime_pow_single_full',[p,K0,Y0],[Pr(p),P(p,K0,Y0)],Single(Y0,p,K0),
 gens([R0,e],intro(obtain(H0,F(p,R0,H0),use('scope_factorization_total',p,R0),both(intro(pw1),intro(pw0))))));
const sameSingle= cases(eq(e,f),eq(R0,p),via(K0,spikeEq(a,p,K0,R0,e,true),sym(spikeEq(b,p,K0,R0,f,true))),via(0,spikeEq(a,p,K0,R0,e,false),sym(spikeEq(b,p,K0,R0,f,false))));
const leAB=gen(R0,intro(gens([e,f],intros(2,fromEq(e,f,sameSingle)))));
const leBA=gen(R0,intro(gens([f,e],intros(2,fromEq(f,e,sym(sameSingle))))));
const dvdAt=(a,b,hle)=>forward(primeFacLe(a,b),D(a,b),apply('scope_factorization_all_prime_le_iff_dvd',[a,b]),hle);
lemma('scope_factor_single_injective',[a,b,p,K0],[nz(a),nz(b),Single(a,p,K0),Single(b,p,K0)],eq(a,b),apply('dvd_antisymm',[a,b],[dvdAt(a,b,leAB),dvdAt(b,a,leBA)]));
const kZeroView=change(t=>Single(n,p,t),K0,0,'hyp','hyp');
const zeroAt=(q,e)=>cases(eq(e,0),eq(q,p),mp(eq(q,p),left(imp(neg(eq(q,p)),eq(e,0)),singleAt(n,p,0,q,e,kZeroView))),mp(neg(eq(q,p)),right(imp(eq(q,p),eq(e,0)),singleAt(n,p,0,q,e,kZeroView))));
const nDivOne=gen(R0,intro(gens([e,f],intros(2,fromEq(e,f,via(0,zeroAt(R0,e),sym(valueAt(1,R0,f,j=>eq(j,0),use('scope_factorization_one',R0)))))))));
const n1=apply('dvd_one',[n],[forward(primeFacLe(n,1),D(n,1),apply('scope_factorization_all_prime_le_iff_dvd',[n,1],['hyp',intro(mp(eq(0,1),ne(0,1,posSucc(0)),sym()))]),nDivOne)]);
const y1=zeroPower(p,Y0,change(t=>P(p,t,Y0),K0,0,'hyp','hyp'));
const zeroCase=via(1,n1,sym(y1));
const pPrimeFix=apply('scope_factorization_pos_prime',[n,p],[gen(e,intro(change(t=>lt(0,t),K0,e,sym(mp(eq(p,p),left(imp(neg(eq(p,p)),eq(e,0)),singleAt(n,p,K0,p,e)),'rfl')),pos(K0))))]);
const posCase=have(Pr(p),pPrimeFix,apply('scope_factor_single_injective',[n,Y0,p,K0],['hyp',nonzero(Y0,powPos(p,K0,Y0,weaken(1,p,bound(p)))), 'hyp',apply('scope_prime_pow_single_full',[p,K0,Y0])]));
lemma('scope_factor_single_eq_power',[n,p,K0,Y0],[nz(n),Single(n,p,K0),P(p,K0,Y0)],eq(n,Y0),cases(eq(n,Y0),eq(K0,0),zeroCase,posCase));
const PP=n=>{const [p,k]=vars('prime exponent');return exists([p,k],conj(Pr(p),lt(0,k),P(p,k,n)))};
const SP=n=>{const [p,k]=vars('prime exponent');return exists([p,k],and(lt(0,k),Single(n,p,k)))};
const ppFwd=intro(obtainAll([p,K0],conj(Pr(p),lt(0,K0),P(p,K0,n)),'hyp',unpack([Pr(p),lt(0,K0),P(p,K0,n)],'hyp',witnesses([p,K0],both('hyp',apply('scope_prime_pow_single_full',[p,K0,n]))))));
const nzN=intro(obtain(e,F(n,p,e),use('scope_factorization_total',n,p),have(F(0,p,e),change(t=>F(t,p,e),n,0,'hyp','hyp'),mp(eq(0,K0),ne(0,K0,'hyp'),via(e,sym(valueAt(0,p,e,j=>eq(j,0),use('scope_factorization_zero',p))),mp(eq(p,p),left(imp(neg(eq(p,p)),eq(e,0)),singleAt(n,p,K0,p,e)),'rfl'))))));
const pPositive=apply('scope_factorization_pos_prime',[n,p],[gen(e,intro(change(t=>lt(0,t),K0,e,sym(mp(eq(p,p),left(imp(neg(eq(p,p)),eq(e,0)),singleAt(n,p,K0,p,e)),'rfl')),'hyp')))]);
const hPrime=have(Pr(p),pPositive,have(nz(n),nzN,obtain(Y0,P(p,K0,Y0),spec(k,ex(Y0,P(p,k,Y0)),K0,use('power_total',p)),
 witnesses([p,K0],pack('hyp','hyp',change(t=>P(p,K0,t),Y0,n,sym(apply('scope_factor_single_eq_power',[n,p,K0,Y0])),'hyp'))))));
const ppBack=intro(obtainAll([p,K0],and(lt(0,K0),Single(n,p,K0)),'hyp',unpack([lt(0,K0),Single(n,p,K0)],'hyp',hPrime)));
lemma('scope_factor_single_primepow_iff',[n],[],and(imp(PP(n),SP(n)),imp(SP(n),PP(n))),both(ppFwd,ppBack));
const Fm=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))};
const ids=['power_total','scope_factorization_mul_of_coprime','scope_prime_single_full','scope_prime_pow_single_full','scope_factor_single_eq_power','scope_factor_single_primepow_iff'];
lemma('scope_fac_single_bundle',[],[],conj(...ids.map(Fm)),pack(...ids.map(x=>use(x))));
const proof=request('scope_fac_single_bundle'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);
const worker=prover([]);try{
 if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,issues:x.issues?.slice(0,3).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));}
 else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(r.ok){saveResult(r,'.work/factorization-full165/single-receipt');console.log('retained',installReplayArtifacts(r,'.work/factorization-full165/single-receipt'));console.log('stock',r.evidence.sha256.task)}else{console.log(r.trial?.issues?.slice(0,4));process.exitCode=1}}
}finally{await worker.close()}