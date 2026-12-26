import './kummer-graph-helpers.mjs'
import {factFac as FF,readFactFac,factorization as Fac} from './factorization-helpers.mjs'
import {vars,add,mul,s,eq,lt,le,and,conj,imp,impl,all,every,exists,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp} from '../../tools/calculus.mjs'
import {entry as E,prime as Pr} from '../../tools/sequence.mjs'
import {division as D,quotient as Q,choose as Choose,factorial as F} from '../../tools/graphs.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {choosePos} from '../../tools/choose.mjs'
import {factNz,factPos} from '../../tools/fact.mjs'
import {nonzero} from '../../tools/prime.mjs'
import {posMul,refl,weaken,change} from '../../tools/order.mjs'
import {addRightCan} from '../../tools/divisibility.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [p,pred,n,k,l,i,j,a,b,c,d,q,t,r,v,w,Q0,T0,V0,ov,oq,ot,nu,nr,ac,as,bc,bs,x,y,z,u1,u2,u3,u4,u5,u6]=vars('prime predecessor n k length i j a b c d quotient acc remainder val valOld prevQ prevSum initVal oldVal oldQ oldT nextQ nextR ac as bc bs x y z u1 u2 u3 u4 u5 u6')
const pEq=eq(p,s(pred)), ent=(q,t,i)=>[E(ac,as,i,q),E(bc,bs,i,t)]
const parts=(j,q,t,u,r)=>[D(q,p,u,r),...ent(u,add(t,r),s(j))]
const stepW=(j,q,t)=>exists([nu,nr],conj(...parts(j,q,t,nu,nr)))
const stepPred=every([j,q,t],impl(lt(j,l),...ent(q,t,j),stepW(j,q,t)))
const traceParts=(n,t)=>[...ent(n,0,0),...ent(0,t,l),stepPred]
const digitTrace=(n,t)=>exists([l,ac,as,bc,bs],conj(...traceParts(n,t)))
const inv=(q,t,v)=>eq(add(add(q,mul(pred,V0)),t),add(n,mul(pred,v)))
const at=i=>{const [q,t,v]=vars('localQ localSum localVal');return imp(le(i,l),every([q,t,v],impl(...ent(q,t,i),FF(q,p,v),inv(q,t,v))))}
const recPrev=inv(Q0,T0,w),newGoal=inv(q,add(T0,r),v),lhs=add(add(q,mul(pred,V0)),add(T0,r)),rhs=add(n,mul(pred,v)),extra=mul(pred,q)
const prevL=add(add(Q0,mul(pred,V0)),T0),prevR=add(n,mul(pred,w))
const eqBalance=via(prevL,rw(Q0,add(mul(p,q),r),'hyp',rw(p,s(pred),'hyp')),prevR,'hyp',rw(w,add(v,q),'hyp'))
lemma('scope_kummer_digit_step_algebra',[p,pred,n,V0,Q0,T0,w,q,r,v],[pEq,eq(Q0,add(mul(p,q),r)),eq(w,add(v,q)),recPrev],newGoal,addRightCan(lhs,rhs,extra,eqBalance))
const baseEq=apply('scope_factorization_factfac_unique',[n,p,v,V0],[change(a=>FF(a,p,v),q,n,sameEntry(ac,as,0,q,n),'hyp'),'hyp'])
const base=intro(gens([q,t,v],intros(3,rw(q,n,sameEntry(ac,as,0,q,n),rw(t,0,sameEntry(bc,bs,0,t,0),rw(v,V0,baseEq))))))
const oldEnt=ent(oq,ot,i),oldInv=invoke([x,y,z],[...ent(x,y,i),FF(x,p,z)],inv(x,y,z),[oq,ot,ov],[],mp(le(i,l),'hyp',weaken(i,l)))
const getStep=invoke([x,y],[lt(i,l),...ent(x,y,i)],stepW(i,x,y),[oq,ot],[],spec(j,every([x,y],impl(lt(j,l),...ent(x,y,j),stepW(j,x,y))),i))
const align=change(a=>FF(a,p,v),q,nu,sameEntry(ac,as,s(i),q,nu),'hyp')
const qGraph=apply('division_quotient',[oq,p,nu,nr],['hyp'])
const rec=invoke([u1,u2],[FF(oq,p,u1),FF(nu,p,u2)],eq(u1,add(u2,nu)),[ov,v],[],apply('scope_factorization_factfac_quotient_rec',[p,oq,nu],['hyp',qGraph]))
const divEq=unpack([lt(nr,p),eq(add(mul(p,nu),nr),oq)],'hyp',sym())
const algebra=apply('scope_kummer_digit_step_algebra',[p,pred,n,V0,oq,ot,ov,nu,nr,v],['hyp',divEq,rec,oldInv])
const stepEnd=have(FF(nu,p,v),align,change(x=>inv(x,t,v),nu,q,sameEntry(ac,as,s(i),nu,q),change(x=>inv(nu,x,v),add(ot,nr),t,sameEntry(bc,bs,s(i),add(ot,nr),t),algebra)))
const ext=obtainAll([nu,nr],conj(...parts(i,oq,ot,nu,nr)),getStep,unpack(parts(i,oq,ot,nu,nr),'hyp',stepEnd))
const advance=intro(gens([q,t,v],intros(3,obtain(oq,oldEnt[0],readEntry(ac,as,i),obtain(ot,oldEnt[1],readEntry(bc,bs,i),readFactFac(oq,p,ov,ext))))))
const terminal=invoke([q,t,v],[...ent(q,t,l),FF(q,p,v)],inv(q,t,v),[0,T0,w],[],mp(le(l,l),spec(j,at(j),l),refl(l)))
const last=readFactFac(0,p,w,via(add(add(0,mul(pred,V0)),T0),'ring',add(n,mul(pred,w)),terminal,rw(w,0,apply('scope_factorization_factfac_zero',[p,w]))))
const body=have(all(i,at(i)),induct(i,base,advance),last)
lemma('scope_kummer_factorial_digit_graph',[p,pred,n,V0,T0],[Pr(p),pEq,FF(n,p,V0),digitTrace(n,T0)],eq(add(mul(pred,V0),T0),n),obtainAll([l,ac,as,bc,bs],conj(...traceParts(n,T0)),'hyp',unpack(traceParts(n,T0),'hyp',body)))
const [S1,S2,S3,coeff,e,V1,V2,V3,f1,f2,f3,prodExp,mv,mw,mz]=vars('sum1 sum2 sum3 choose expo val1 val2 val3 fact1 fact2 fact3 partialVal a b c')
const sum=add(n,k),chooseG=Choose(sum,k,coeff),facG=Fac(coeff,p,e),prod=mul(coeff,f1),fullProd=mul(prod,f2)
const chooseP=choosePos(sum,k,coeff,['witness',n,'ring'],'hyp')
const productFac=apply('nat_add_choose_mul_factorial_mul_factorial',[n,k,coeff,f1,f2,f3])
const facMul=(a,b,e,f,g,ha,hb)=>invoke([mv,mw,mz],[Fac(mul(a,b),p,mv),Fac(a,p,mw),Fac(b,p,mz)],eq(mv,add(mw,mz)),[e,f,g],[],apply('scope_factorization_mul_nonzero',[p,a,b],[ha,hb]))
const pairExp=facMul(coeff,f1,prodExp,e,V1,nonzero(coeff,chooseP),factNz(n,f1))
const totalExp=facMul(prod,f2,V3,prodExp,V2,nonzero(prod,posMul(coeff,f1,chooseP,factPos(n,f1))),factNz(k,f2))
const valEq=eq(V3,add(add(e,V1),V2)),valProof=via(add(prodExp,V2),totalExp,rw(prodExp,add(e,V1),pairExp))
const digEq=(n,v,s)=>apply('scope_kummer_factorial_digit_graph',[p,pred,n,v,s])
const left=add(mul(pred,e),S3),right=add(S1,S2),common=add(mul(pred,V1),mul(pred,V2))
import {congr} from '../../tools/calculus.mjs'
const eqDigit=addRightCan(left,right,common,via(add(mul(pred,V3),S3),rw(V3,add(add(e,V1),V2),valProof),sum,digEq(sum,V3,S3),add(add(mul(pred,V1),S1),k),congr(x,add(x,k),n,add(mul(pred,V1),S1),sym(digEq(n,V1,S1))),add(add(mul(pred,V1),S1),add(mul(pred,V2),S2)),congr(x,add(add(mul(pred,V1),S1),x),k,add(mul(pred,V2),S2),sym(digEq(k,V2,S2))),'ring'))
const withProd=obtain(prodExp,Fac(prod,p,prodExp),use('scope_factorization_total',prod,p),have(Fac(fullProd,p,V3),change(x=>Fac(x,p,V3),f3,fullProd,sym(productFac),'hyp'),eqDigit))
const openFF=(n,e,f,body)=>obtain(f,and(F(n,f),Fac(f,p,e)),'hyp',unpack([F(n,f),Fac(f,p,e)],'hyp',body))
const complete=readFactFac(n,p,V1,readFactFac(k,p,V2,readFactFac(sum,p,V3,openFF(n,V1,f1,openFF(k,V2,f2,openFF(sum,V3,f3,withProd))))))
lemma('scope_kummer_digit_sum_closed_graph',[p,pred,n,k,S1,S2,S3,coeff,e],[Pr(p),pEq,chooseG,facG,digitTrace(n,S1),digitTrace(k,S2),digitTrace(sum,S3)],eq(left,right),complete)
const id=process.argv[2]??'scope_kummer_digit_sum_closed_graph',req=request(id),task=[req[0],req[1],'?'],worker=prover([])
try{if(process.env.TRIAL_ONLY){const r=await worker.trials(task,[req[2]]);console.log(JSON.stringify(r.results?.[0]?.issues?.slice(0,8)),r.ok)}else{const r=await worker.verify(task,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,2)));if(r.ok&&r.kernel)saveResult(r,here('.work/choose-carry-count/graph-'+id))}}finally{await worker.close()}
