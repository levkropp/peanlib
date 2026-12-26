import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {division as D,modEq as M,odd as O} from '../tools/graphs.mjs'
import {prime as Pr,divides as dvd} from '../tools/sequence.mjs'
import {pos,dvdLE,factor} from '../tools/divisibility.mjs'
import {bound,nonzero} from '../tools/prime.mjs'
import {mtrans,msym,changeM} from '../tools/modular.mjs'
import {tabulate,tabulated,valid,readValid} from '../tools/tabulate.mjs'
import {mapsInto,injective} from '../tools/finite.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [p,h,a,b,c,d,t,u,w,i,j,z,r,k,m,A,B]=vars('p h a b c d gap u w i j residue r k m code stride')
const sq=x=>mul(x,x),sum=(...xs)=>xs.reduce((a,b)=>add(a,b)),norm=(...xs)=>sum(...xs.map(sq)),twice=x=>mul(2,x)
const oneBound=x=>leLt(sq(twice(x)),mul(twice(x),m),sq(m),
times(twice(x),twice(x),twice(x),m,refl(twice(x)),weaken(twice(x),m)),
timesLt(twice(x),m,m,m,'hyp',leLt(0,twice(x),m,zero(twice(x)),'hyp'),refl(m)))
lemma('f4_initial_half_square_bound',[m,a],[lt(twice(a),m)],lt(sq(twice(a)),sq(m)),oneBound(a))
const norms=[a,b,c,d].map(x=>sq(twice(x))),mm=sq(m),bnds=[a,b,c,d].map(x=>apply('f4_initial_half_square_bound',[m,x]))
const acc=(i,j)=>i===j?bnds[i]:plusLt(sum(...norms.slice(i,j)),sum(...Array(j-i).fill(mm)),norms[j],mm,acc(i,j-1),weaken(norms[j],mm,bnds[j]))
const scaledBound=change(t=>lt(mul(k,mul(4,m)),t),sum(...Array(4).fill(mm)),mul(m,mul(4,m)),'ring',
change(t=>lt(t,sum(...Array(4).fill(mm))),sum(...norms),mul(k,mul(4,m)),
via(mul(4,norm(a,b,c,d)),'ring',mul(4,mul(k,m)),congr(t,mul(4,t),norm(a,b,c,d),mul(k,m)),'ring'),acc(0,3)))
lemma('f4_initial_bound',[a,b,c,d,k,m],[eq(norm(a,b,c,d),mul(k,m)),...([a,b,c,d].map(x=>lt(twice(x),m)))],lt(k,m),cancelMulLt(k,m,mul(4,m),scaledBound))
const H=s(h),N=mul(2,H),pEq=eq(p,add(twice(h),1))
const sumAB=add(a,b),gEq=eq(add(a,t),b),MAB=M(p,sq(a),sq(b))
const sqGap=via(sq(add(a,t)),rw(b,add(a,t),sym()),add(sq(a),mul(t,add(a,add(a,t)))),'ring',rw(add(a,t),b,'hyp'))
const gapM=changeM(p,add(sq(a),0),add(sq(a),mul(t,sumAB)),sq(a),sq(b),'hyp','ring',sqGap)
const dProduct=apply('mod_eq_zero_dvd',[p,mul(t,sumAB)],[msym(p,0,mul(t,sumAB),apply('nat_mod_eq_add_left_cancel_prime',[p,0,mul(t,sumAB),sq(a)],[gapM]))])
const tNZ=intro(mp(eq(a,b),'hyp',via(add(a,t),rw(t,0,'hyp'),'hyp')))
const sumLt=change(v=>lt(sumAB,v),add(H,h),p,via(add(twice(h),1),'ring',sym()),plusLt(a,H,b,h,'hyp',unsucc(b,h))) 
const tLe=fromEq(add(a,t),b,'hyp')
const tSmall=trans(t,add(a,t),sumAB,witness(a,'ring'),change(v=>le(v,sumAB),b,add(a,t),sym(),witness(a,'ring')))
const tLt=leLt(t,sumAB,p,tSmall,sumLt)
const sumNZ=intro(mp(eq(t,0),tNZ,eqLE(t,0,trans(t,sumAB,0,tSmall,fromEq(sumAB,0,'hyp')),zero(t))))
const notDvdT=intro(conflict(t,p,tLt,dvdLE(p,t,'hyp',tNZ)))
const notDvdSum=intro(conflict(sumAB,p,sumLt,dvdLE(p,sumAB,'hyp',sumNZ)))
lemma('f4_initial_square_gap',[p,h,a,b,t],[Pr(p),pEq,lt(a,H),lt(b,H),gEq,MAB],eq(a,b),
cases(eq(a,b),eq(a,b),'hyp',absurd(mp(dvd(p,mul(t,sumAB)),apply('nat_prime_not_dvd_mul',[p,t,sumAB],['hyp',notDvdT,notDvdSum]),dProduct))))
lemma('f4_initial_square_inj',[p,h,a,b],[Pr(p),pEq,lt(a,H),lt(b,H),MAB],eq(a,b),
cases(eq(a,b),le(a,b),gap(t,a,b,apply('f4_initial_square_gap',[p,h,a,b,t])),
gap(t,b,a,sym(apply('f4_initial_square_gap',[p,h,b,a,t],['hyp','hyp','hyp','hyp','hyp',msym(p,sq(a),sq(b))])),opposite(a,b))))
const negR=(p,b,z)=>M(p,add(z,add(sq(b),1)),0)
const getRem=(m,a,q,r)=>change(v=>M(m,v,r),add(mul(m,q),r),a,right(lt(r,m)),use('nat_mod_eq_modulus_mul_add',m,q,r))
const compGoal=exists([z],and(lt(z,p),negR(p,b,z))),cNorm=add(sq(b),1)
const compZero=changeM(p,add(0,cNorm),0,cNorm,r,getRem(p,cNorm,u,r),'ring','hyp')
const compGap=gap(z,r,p,
witness(z,both(change(v=>lt(z,v),add(r,z),p,'hyp',change(v=>lt(v,add(r,z)),add(0,z),z,'ring',plusLt(0,r,z,z,pos(r),refl(z)))),
mtrans(p,add(z,cNorm),p,0,changeM(p,add(z,cNorm),p,add(z,cNorm),add(z,r),apply('nat_mod_eq_add_left',[p,cNorm,r,z],[getRem(p,cNorm,u,r)]),'ring',via(add(r,z),'ring','hyp')),use('nat_modulus_mod_eq_zero',p)))),weaken(r,p))
lemma('f4_initial_complement',[p,b],[lt(0,p)],compGoal,
obtainAll([u,r],D(cNorm,p,u,r),apply('division_total',[cNorm,p]),unpack([lt(r,p),eq(add(mul(p,u),r),cNorm)],'hyp',
cases(compGoal,eq(r,0),witness(0,both('hyp',compZero)),compGap))))
// Remaining table proof below.
const P=(i,z)=>{const b=v('secondIndex');return conj(lt(z,p),imp(lt(i,H),M(p,sq(i),z)),imp(le(H,i),ex(b,and(eq(add(H,b),i),negR(p,b,z)))))}
tabulate('f4_initial_tabulate',[p,h],P)
const first=(i)=>obtainAll([k,z],D(sq(i),p,k,z),apply('division_total',[sq(i),p],[leLt(0,1,p,zero(1),bound(p))]),
witness(z,pack(left(eq(add(mul(p,k),z),sq(i))),intro(getRem(p,sq(i),k,z)),intro(absurd(conflict(i,H))))))
const second=(i)=>gap(b,H,i,
obtain(z,and(lt(z,p),negR(p,b,z)),apply('f4_initial_complement',[p,b],[leLt(0,1,p,zero(1),bound(p))]),
unpack([lt(z,p),negR(p,b,z)],'hyp',witness(z,pack('hyp',intro(absurd(conflict(i,H,'hyp',notLt(i,H)))),intro(witness(b,both('hyp','hyp'))))))),notLt(i,H))
const total=gen(i,intro(cases(ex(z,P(i,z)),lt(i,H),first(i),second(i))))
const pParts=(i,z)=>{const b=v('secondIndex');return [lt(z,p),imp(lt(i,H),M(p,sq(i),z)),imp(le(H,i),ex(b,and(eq(add(H,b),i),negR(p,b,z))))]}
const readP=(i,z,body)=>unpack(pParts(i,z),readValid(P,A,B,N,i,z),body)
const firstRead=(i)=>mp(lt(i,H),'hyp')
const secondRead=(i,b,body)=>obtain(b,and(eq(add(H,b),i),negR(p,b,z)),mp(le(H,i),'hyp',notLt(i,H)),unpack([eq(add(H,b),i),negR(p,b,z)],'hyp',body))
const bounds=gens([i,z],intros(2,readP(i,z,'hyp')))
const iBound=(i,b)=>cancelLt(b,H,H,change(v=>lt(v,add(H,H)),i,add(b,H),via(add(H,b),sym(),'ring'),change(v=>lt(i,v),N,add(H,H),'ring','hyp')))
const initGoal=p=>{const [a,b,k]=vars('a b k');return exists([a,b,k],conj(lt(0,k),lt(k,p),eq(add(sum(sq(a),sq(b)),1),mul(k,p))))}
const pBig=lt(2,p)
const halfLt=x=>change(v=>lt(twice(x),v),s(twice(h)),p,via(add(twice(h),1),'ring',sym()),leLt(twice(x),twice(h),s(twice(h)),times(2,2,x,h,refl(2),unsucc(x,h)),refl(s(twice(h)))))
const normPos=x=>ne(0,add(sum(sq(x),sq(b)),1),witness(add(sq(x),sq(b)),'ring'))
const cross=(i,b)=>{const normAB=add(sum(sq(i),sq(b)),1)
const mod=mtrans(p,normAB,add(z,add(sq(b),1)),0,
changeM(p,normAB,add(z,add(sq(b),1)),add(sq(i),add(sq(b),1)),add(z,add(sq(b),1)),apply('nat_mod_eq_add_right',[p,sq(i),z,add(sq(b),1)],[firstRead(i)])),
'hyp')
return factor(p,normAB,k,
mp(initGoal(p),'hyp',witnesses([i,b,k],pack(
pos(k,intro(mp(eq(0,normAB),ne(0,normAB,witness(add(sq(i),sq(b)),'ring')),via(mul(p,k),rw(k,0,'hyp'),'hyp')))),
apply('f4_initial_bound',[i,b,1,0,k,p],[via(normAB,'ring',mul(p,k),sym(),'ring'),halfLt(i),halfLt(b),change(v=>lt(v,p),2,twice(1),'ring','hyp'),change(v=>lt(v,p),0,twice(0),'ring',leLt(0,1,p,zero(1),bound(p)))]),
via(mul(p,k),sym(),'ring')))),apply('mod_eq_zero_dvd',[p,normAB],[mod]))}
const firstFirst=apply('f4_initial_square_inj',[p,h,i,j],['hyp','hyp','hyp','hyp',mtrans(p,sq(i),z,sq(j),firstRead(i),msym(p,sq(j),z,firstRead(j)))])
const secondSecond=secondRead(i,a,secondRead(j,b,
have(lt(a,H),iBound(i,a),have(lt(b,H),iBound(j,b),
have(eq(a,b),apply('f4_initial_square_inj',[p,h,a,b],['hyp','hyp','hyp','hyp',
apply('nat_mod_eq_add_right_cancel_prime',[p,sq(a),sq(b),add(z,1)],[
changeM(p,add(sq(a),add(z,1)),add(sq(b),add(z,1)),add(z,add(sq(a),1)),add(z,add(sq(b),1)),
mtrans(p,add(z,add(sq(a),1)),0,add(z,add(sq(b),1)),'hyp',msym(p,add(z,add(sq(b),1)),0)))] )]),
via(add(H,a),sym(),add(H,b),rw(a,b,'hyp'),'hyp'))))))
const firstSecond=secondRead(j,b,have(lt(b,H),iBound(j,b),absurd(cross(i,b))))
const secondFirst=secondRead(i,b,have(lt(b,H),iBound(i,b),absurd(cross(j,b))))
const injGoal=gens([i,j,z],intros(4,readP(i,z,readP(j,z,cases(eq(i,j),lt(i,H),cases(eq(i,j),lt(j,H),firstFirst,firstSecond),cases(eq(i,j),lt(j,H),secondFirst,secondSecond))))))
lemma('f4_initial_odd',[p,h],[Pr(p),pBig,pEq],initGoal(p),
['dne',intro(obtainAll([A,B],valid(P,A,B,N),tabulated('f4_initial_tabulate',[p,h],P,N,total),
conflict(p,N,change(v=>lt(v,N),add(twice(h),1),p,sym(),witness(0,'ring')),
ap(use('finite_injection_size',p,N,A,B),[mapsInto(A,B,N,p),bounds],[injective(A,B,N),injGoal]))))])
lemma('f4_initial_prime',[p],[Pr(p)],initGoal(p),
cases(initGoal(p),eq(p,2),witnesses([1,0,1],pack(witness(0),change(v=>lt(1,v),2,p,sym(),witness(0)),rw(p,2,'hyp'))),
obtain(h,eq(p,add(twice(h),1)),apply('nat_prime_odd_of_ne_two',[p]),apply('f4_initial_odd',[p,h],['hyp',strict(2,p,bound(p),intro(mp(eq(p,2),'hyp',sym()))),'hyp']))))
const proof=request('f4_initial_prime'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
