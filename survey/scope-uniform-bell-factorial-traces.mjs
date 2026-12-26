import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,impl,conj,all,every,intro,intros,mp,both,lemma,apply,use,request,via,rw,sym,invoke,obtain,witness,gen,gens,induct} from '../tools/calculus.mjs'
import {refl,zero,weaken,change} from '../tools/order.mjs'
import {entry as E,divides as dvd} from '../tools/sequence.mjs'
import {choose as C,sub as S,factorial as F,power as P,quotient as Q} from '../tools/graphs.mjs'
import {sameEntry,readEntry} from '../tools/entry.mjs'
import {readChoose} from '../tools/pascal.mjs'
import {readPower,readFact} from '../tools/recursion.mjs'
import {zeroPower,nextPower} from '../tools/power.mjs'
import {zeroFact,nextFact,factPos,factNz,powPos} from '../tools/fact.mjs'
import {posMul,ne} from '../tools/order.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [a,b,m,n,i,p,q,x,y,z,w,jj,pp,qq,xx,yy]=vars('code stride groups size index upper lower state coefficient final prev instIndex instUpper instLower instState instCoeff')
const step=(m,n)=>every([jj,pp,qq,xx,yy],impl(lt(jj,m),S(add(mul(jj,n),n),1,pp),S(n,1,qq),C(pp,qq,yy),E(a,b,jj,xx),E(a,b,s(jj),mul(xx,yy))))
const initial=E(a,b,0,1)
const readSub=(v,k,r,body)=>obtain(r,S(v,k,r),use('sub_total',v,k),body)
const stepAt=(m,n,i,p,q,x,y,hi,hp,hq,hy,hx)=>invoke([jj,pp,qq,xx,yy],[lt(jj,m),S(add(mul(jj,n),n),1,pp),S(n,1,qq),C(pp,qq,yy),E(a,b,jj,xx)],E(a,b,s(jj),mul(xx,yy)),[i,p,q,x,y],[hi,hp,hq,hy,hx])
lemma('scope_uniform_zero',[a,b,x],[initial,E(a,b,0,x)],eq(x,1),sameEntry(a,b,0,x,1,'hyp','hyp'))
lemma('scope_uniform_step',[a,b,m,n,i,p,q,x,y,z],[step(m,n),lt(i,m),S(add(mul(i,n),n),1,p),S(n,1,q),C(p,q,y),E(a,b,i,x),E(a,b,s(i),z)],eq(z,mul(x,y)),sameEntry(a,b,s(i),z,mul(x,y),'hyp',stepAt(m,n,i,p,q,x,y)))
const V=i=>{const x=v('state');return impl(le(i,m),all(x,impl(E(a,b,i,x),eq(x,1))))}
const b0=intro(gen(x,intro(sameEntry(a,b,0,x,1,'hyp','hyp'))))
const ih=invoke([xx],[E(a,b,i,xx)],eq(xx,1),[w],['hyp'],mp(le(i,m),'hyp',weaken(i,m)))
const q0=apply('sub_eq_zero',[n,1,q]);const cy=apply('nat_choose_zero_right',[p,y],[change(t=>C(p,t,y),q,0,q0,'hyp')])
const st=stepAt(m,n,i,p,q,w,y)
const evalValue=rw(w,1,ih,rw(y,1,cy,'ring'))
const baseStep=intro(gen(x,intro(obtain(w,E(a,b,i,w),readEntry(a,b,i),readSub(add(mul(i,n),n),1,p,readSub(n,1,q,readChoose(p,q,y,via(mul(w,y),sameEntry(a,b,s(i),x,mul(w,y),'hyp',st),evalValue))))))))
lemma('scope_uniform_small_size',[a,b,m,n],[le(n,1),initial,step(m,n)],all(i,V(i)),induct(i,b0,baseStep))
const eqPQ=apply('sub_unique',[n,1,p,q],[change(t=>S(t,1,p),add(mul(0,n),n),n,'ring','hyp'),'hyp'])
const ch=apply('nat_choose_self',[q,y],[change(t=>C(t,q,y),p,q,eqPQ,'hyp')])
const firstStep=stepAt(1,n,0,p,q,1,y,refl(1),'hyp','hyp','hyp','hyp')
const firstVal=rw(y,1,ch,'ring')
const first=readSub(add(mul(0,n),n),1,p,readSub(n,1,q,readChoose(p,q,y,via(mul(1,y),sameEntry(a,b,1,x,mul(1,y),'hyp',firstStep),firstVal))))
lemma('scope_uniform_one_left',[a,b,n,x],[initial,step(1,n),E(a,b,1,x)],eq(x,1),first)

const [fn,stV,powV,facV,facTotal,oldSt,oldPow,oldFac,oldTotal,binom,coef,subP,subQ,iz,ip,ifac,iTotal,resultQ]=vars('factorSize currState currPower currFactorial currTotal oldState oldPower oldFactorial oldTotal binomial coefficient subUpper subLower wantState wantPower wantFactorial wantTotal quotient')
const bal=(i)=>{const [u,v,w,y]=vars('state power factorial total');return impl(le(i,m),every([u,v,w,y],impl(E(a,b,i,u),P(fn,i,v),F(i,w),F(mul(i,n),y),eq(mul(mul(u,v),w),y))))}
const e0=sameEntry(a,b,0,stV,1,'hyp','hyp')
const p0=zeroPower(fn,powV,'hyp'),f0=zeroFact(facV,'hyp'),t0=zeroFact(facTotal,change(x=>F(x,facTotal),mul(0,n),0,'ring','hyp'))
const baseBal=intro(gens([stV,powV,facV,facTotal],intros(4,rw(stV,1,e0,rw(powV,1,p0,rw(facV,1,f0,rw(facTotal,1,t0,'ring')))))))
const prevBal=invoke([iz,ip,ifac,iTotal],[E(a,b,i,iz),P(fn,i,ip),F(i,ifac),F(mul(i,n),iTotal)],eq(mul(mul(iz,ip),ifac),iTotal),[oldSt,oldPow,oldFac,oldTotal],[],mp(le(i,m),'hyp',weaken(i,m)))
const nextSt=sameEntry(a,b,s(i),stV,mul(oldSt,coef),'hyp',stepAt(m,n,i,subP,subQ,oldSt,coef))
const nextP=nextPower(fn,i,oldPow,powV,'hyp','hyp')
const nextF=nextFact(i,oldFac,facV,'hyp','hyp')
const binomEq=invoke([xx,pp,qq,yy],[C(add(mul(i,n),n),n,xx),S(add(mul(i,n),n),1,pp),S(n,1,qq),C(pp,qq,yy)],eq(xx,mul(add(i,1),yy)),[binom,subP,subQ,coef],[],apply('nat_choose_mul_add',[i,n]))
const binomEqS=via(mul(add(i,1),coef),binomEq,'ring')
const nTotal=change(t=>F(t,facTotal),mul(s(i),n),add(mul(i,n),n),'ring','hyp')
const full=apply('nat_add_choose_mul_factorial_mul_factorial',[mul(i,n),n,binom,oldTotal,fn,facTotal],['hyp','hyp','hyp',nTotal])
const openEq=rw(stV,mul(oldSt,coef),nextSt,rw(powV,mul(oldPow,fn),nextP,rw(facV,mul(s(i),oldFac),nextF,'ring')))
const rearr=via(mul(mul(mul(s(i),coef),mul(mul(oldSt,oldPow),oldFac)),fn),'ring',rw(mul(s(i),coef),binom,sym(binomEqS),rw(mul(mul(oldSt,oldPow),oldFac),oldTotal,prevBal,'ring')))
const answer=via(mul(mul(mul(oldSt,coef),mul(oldPow,fn)),mul(s(i),oldFac)),openEq,mul(mul(binom,oldTotal),fn),rearr,full)
const readCoef=readSub(add(mul(i,n),n),1,subP,readSub(n,1,subQ,readChoose(subP,subQ,coef,readChoose(add(mul(i,n),n),n,binom,answer))))
const readHistory=obtain(oldSt,E(a,b,i,oldSt),readEntry(a,b,i),readPower(fn,i,oldPow,readFact(i,oldFac,readFact(mul(i,n),oldTotal,readCoef))))
const stepBal=intro(gens([stV,powV,facV,facTotal],intros(4,readHistory)))
lemma('scope_uniform_factorial_balance',[a,b,m,n,fn],[neg(eq(n,0)),F(n,fn),initial,step(m,n)],all(i,bal(i)),induct(i,baseBal,stepBal))
const den=mul(powV,facV)
const dvdDen=witness(stV,via(mul(mul(stV,powV),facV),'ring','hyp'))
const quotEq=apply('mul_quotient_of_dvd',[den,facTotal,resultQ],[dvdDen,'hyp'])
const denPos=posMul(powV,facV,powPos(fn,m,powV,factPos(n,fn),'hyp'),factPos(m,facV))
// The first equality must use the supplied balance, not bare ring conversion.
const qAns=mulCancel(stV,resultQ,den,via(facTotal,via(mul(mul(stV,powV),facV),'ring','hyp'),via(mul(den,resultQ),sym(quotEq),'ring')),intro(mp(eq(0,den),ne(0,den,denPos),sym())))
lemma('scope_uniform_quotient',[n,m,fn,stV,powV,facV,facTotal,resultQ],[F(n,fn),P(fn,m,powV),F(m,facV),eq(mul(mul(stV,powV),facV),facTotal),Q(facTotal,den,resultQ)],eq(stV,resultQ),qAns)
const ids=['beta_append','factorial_total','power_total','scope_uniform_factorial_balance','scope_uniform_quotient']
const Formula=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_uniform_bell_factorial';lemma(id,[],[],conj(...ids.map(Formula)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
