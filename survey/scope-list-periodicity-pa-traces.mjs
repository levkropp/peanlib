import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {entry,divides as dvd} from '../tools/sequence.mjs'
import {gcd as G,modEq as M} from '../tools/graphs.mjs'
import {gTransfer} from '../tools/euclid.mjs'
import {strongInduction} from '../tools/prime-divisors.mjs'
import {dvdLE,factor} from '../tools/divisibility.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
// Equal β entries are expressed extensionally in BOTH directions, not by a
// carrier-level equality decision. All word/window quantities are naturals.
const [a,b,o,n,p,q,r,g,i,j,k,x,y,u,w,m,z]=vars('periodCode periodStride offset endpoint period firstPeriod residual gcd index secondIndex periodCount value otherValue auxiliary otherAux measure temporary')
const E=(a,b,i,j)=>{const x=v('symbol');return all(x,and(imp(entry(a,b,i,x),entry(a,b,j,x)),imp(entry(a,b,j,x),entry(a,b,i,x))))}
const P=(a,b,o,n,p)=>{const i=v('offsetIndex');return all(i,imp(lt(add(add(o,i),p),n),E(a,b,add(o,i),add(add(o,i),p))))}
const R=(a,b,o,n,p,k)=>{const i=v('indexMultiplePeriod');return all(i,imp(lt(add(add(o,i),mul(k,p)),n),E(a,b,add(o,i),add(add(o,i),mul(k,p)))))}
const B=(o,n,p,q,g)=>le(add(add(o,p),q),add(n,g))
const sum=(...ts)=>ts.reduce((x,y)=>add(x,y))
const addLE=(x,y)=>convert(x,add(x,y),add(x,0),add(x,y),plus(x,x,0,y,refl(x),zero(y)))
const leC=(a,b,c,d,h,e1='ring',e2='ring')=>convert(a,b,c,d,h,e1,e2)
const ltC=(a,b,c,d,h,e1='ring',e2='ring')=>convert(s(a),b,s(c),d,h,e1==='ring'?'ring':congr(z,s(z),a,c,e1),e2)
const C=(a,b,i,j,u,w,h,ei='ring',ej='ring')=>change(z=>E(a,b,u,z),j,w,ej,change(z=>E(a,b,z,j),i,u,ei,h))
// To instantiate E use a fresh binder, avoiding a reused source variable.
const ef=(a,b,i,j,x,pr='hyp')=>{const t=v('symbolEq');return spec(t,and(imp(entry(a,b,i,t),entry(a,b,j,t)),imp(entry(a,b,j,t),entry(a,b,i,t))),x,pr)}
const fwd=(a,b,i,j,x,h='hyp',e='hyp')=>mp(entry(a,b,i,x),left(imp(entry(a,b,j,x),entry(a,b,i,x)),ef(a,b,i,j,x,e)),h)
const rev=(a,b,i,j,x,h='hyp',e='hyp')=>mp(entry(a,b,j,x),right(imp(entry(a,b,i,x),entry(a,b,j,x)),ef(a,b,i,j,x,e)),h)
lemma('period_eq_refl',[a,b,i],[],E(a,b,i,i),gen(x,both(intro('hyp'),intro('hyp'))))
lemma('period_eq_symm',[a,b,i,j],[E(a,b,i,j)],E(a,b,j,i),gen(x,both(intro(rev(a,b,i,j,x)),intro(fwd(a,b,i,j,x)))))
lemma('period_eq_trans',[a,b,i,j,k],[E(a,b,i,j),E(a,b,j,k)],E(a,b,i,k),gen(x,both(intro(fwd(a,b,j,k,x,fwd(a,b,i,j,x))),intro(rev(a,b,i,j,x,rev(a,b,j,k,x))))))
const ER=(a,b,i)=>use('period_eq_refl',a,b,i)
const ES=(a,b,i,j,p)=>apply('period_eq_symm',[a,b,i,j],[p])
const ET=(a,b,i,j,k,p,q)=>apply('period_eq_trans',[a,b,i,j,k],[p,q])
const at=(a,b,o,n,p,i,h,per='hyp')=>{const j=v('indexPeriod');return invoke([j],[lt(add(add(o,j),p),n)],E(a,b,add(o,j),add(add(o,j),p)),[i],[h],per)}
const rep=(a,b,o,n,p,k,i,h,pr='hyp')=>{const j=v('indexRepeated');return invoke([j],[lt(add(add(o,j),mul(k,p)),n)],E(a,b,add(o,j),add(add(o,j),mul(k,p))),[i],[h],pr)}
lemma('period_window_zero',[a,b,o,n],[],P(a,b,o,n,0),gen(i,intro(C(a,b,add(o,i),add(o,i),add(o,i),add(add(o,i),0),ER(a,b,add(o,i))))))
lemma('period_window_restrict',[a,b,o,n,p,q],[P(a,b,o,n,p)],P(a,b,add(o,q),n,p),
  gen(i,intro(C(a,b,add(o,add(q,i)),sum(o,add(q,i),p),sum(o,q,i),sum(o,q,i,p),at(a,b,o,n,p,add(q,i),ltC(sum(o,add(q,i),p),n,sum(o,q,i,p),n,'hyp'))))))
lemma('period_window_repeat',[a,b,o,n,p],[P(a,b,o,n,p)],all(k,R(a,b,o,n,p,k)),induct(k,
  gen(i,intro(C(a,b,add(o,i),add(o,i),add(o,i),sum(o,i,mul(0,p)),ER(a,b,add(o,i))))),
  gen(i,intro(ET(a,b,add(o,i),sum(o,i,mul(k,p)),sum(o,i,mul(s(k),p)),
    rep(a,b,o,n,p,k,i,
        leLt(sum(o,i,mul(k,p)),sum(o,i,mul(s(k),p)),n,
          leC(sum(o,i,mul(k,p)),sum(o,i,mul(s(k),p)),sum(o,i,mul(k,p)),sum(o,i,mul(k,p),p),addLE(sum(o,i,mul(k,p)),p)),'hyp')),
    C(a,b,add(o,add(i,mul(k,p))),sum(o,add(i,mul(k,p)),p),sum(o,i,mul(k,p)),sum(o,i,mul(s(k),p)),
      at(a,b,o,n,p,add(i,mul(k,p)),ltC(sum(o,add(i,mul(k,p)),p),n,sum(o,i,mul(s(k),p)),n,'hyp'))))))))
// Difference between two known periods after dropping the shorter window.
lemma('period_window_diff',[a,b,o,n,r,q],[P(a,b,o,n,q),P(a,b,o,n,add(r,q))],P(a,b,add(o,q),n,r),
  gen(i,intro(ET(a,b,sum(o,q,i),add(o,i),sum(o,q,i,r),
    ES(a,b,add(o,i),sum(o,q,i),C(a,b,add(o,i),sum(o,i,q),add(o,i),sum(o,q,i),at(a,b,o,n,q,i,
      leLt(sum(o,i,q),sum(o,q,i,r),n,leC(sum(o,i,q),sum(o,q,i,r),sum(o,q,i),sum(o,q,i,r),addLE(sum(o,q,i),r)),'hyp')))),
    C(a,b,add(o,i),sum(o,i,add(r,q)),add(o,i),sum(o,q,i,r),at(a,b,o,n,add(r,q),i,ltC(sum(o,i,add(r,q)),n,sum(o,q,i,r),n,'hyp')))))))
// Bounds for adding the shorter period while remaining in the first two blocks.
const lowBound=(o,n,q,i,h='hyp',len='hyp')=>ltLe(sum(o,i,q),sum(o,q,q),n,
  ltC(sum(o,i,q),sum(o,q,q),add(i,add(o,q)),add(q,add(o,q)),plusLt(i,q,add(o,q),add(o,q),h,refl(add(o,q)))),len)
const repeatAll=(a,b,o,n,p,k,pr='hyp')=>{const j=v('repeatCount');return spec(j,R(a,b,o,n,p,j),k,apply('period_window_repeat',[a,b,o,n,p],[pr]))}
lemma('period_window_extend_low',[a,b,o,n,g,q,i],[P(a,b,o,n,q),P(a,b,add(o,q),n,g),le(sum(o,q,q),n),lt(i,q),lt(add(i,g),q)],
  E(a,b,add(o,i),sum(o,i,g)),
  ET(a,b,add(o,i),sum(o,q,i),sum(o,i,g),
    C(a,b,add(o,i),sum(o,i,q),add(o,i),sum(o,q,i),at(a,b,o,n,q,i,lowBound(o,n,q,i))),
    ET(a,b,sum(o,q,i),sum(o,q,i,g),sum(o,i,g),
      at(a,b,add(o,q),n,g,i,ltC(sum(o,q,i,g),n,sum(o,add(i,g),q),n,lowBound(o,n,q,add(i,g)))),
      ES(a,b,sum(o,i,g),sum(o,q,i,g),C(a,b,add(o,add(i,g)),sum(o,add(i,g),q),sum(o,i,g),sum(o,q,i,g),
        at(a,b,o,n,q,add(i,g),lowBound(o,n,q,add(i,g))))))))
// If the second index crosses the first block boundary, travel within the
// suffix backwards by a finite multiple of gcd. No intermediate is outside.
const highLeft=sum(o,q,w),highRight=sum(o,q,w,mul(k,g)),origin=sum(o,i,g),endpoint=sum(o,i,q)
const eHighLeft=via(add(o,add(q,w)),'ring',add(o,add(i,g)),congr(z,add(o,z),add(q,w),add(i,g)),'ring')
const eHighRight=via(sum(o,add(q,w),mul(k,g)),'ring',
  sum(o,add(i,g),mul(k,g)),congr(z,sum(o,z,mul(k,g)),add(q,w),add(i,g)),
  sum(o,i,mul(g,s(k))),'ring',endpoint,congr(z,sum(o,i,z),mul(g,s(k)),q),'rfl')
lemma('period_window_extend_high',[a,b,o,n,g,q,i,w,k],[P(a,b,o,n,q),P(a,b,add(o,q),n,g),le(sum(o,q,q),n),lt(i,q),eq(add(q,w),add(i,g)),eq(mul(g,s(k)),q)],
  E(a,b,add(o,i),sum(o,i,g)),
  ET(a,b,add(o,i),sum(o,i,q),sum(o,i,g),at(a,b,o,n,q,i,lowBound(o,n,q,i)),
    ES(a,b,origin,endpoint,
      C(a,b,highLeft,highRight,origin,endpoint,
        rep(a,b,add(o,q),n,g,k,w,ltC(highRight,n,endpoint,n,lowBound(o,n,q,i),eHighRight),repeatAll(a,b,add(o,q),n,g,k)),
        eHighLeft,eHighRight))))
lemma('period_factor_positive',[g,k,q],[eq(mul(g,k),q),lt(0,q)],neg(eq(k,0)),
  intro(conflict(0,q,'hyp',fromEq(q,0,via(mul(g,k),sym(),mul(g,0),congr(z,mul(g,z),k,0),'ring')))))
const goalExtend=E(a,b,add(o,i),sum(o,i,g))
const eHigh=gap(w,q,add(i,g),
  factor(g,q,k,obtain(u,eq(k,s(u)),prev(k,apply('period_factor_positive',[g,k,q])),
    apply('period_window_extend_high',[a,b,o,n,g,q,i,w,u],[
      'hyp','hyp','hyp','hyp','hyp',via(mul(g,k),congr(z,mul(g,z),s(u),k,sym()),'hyp')]))),notLt(add(i,g),q))
const eSuffix=gap(w,q,i,
  C(a,b,sum(o,q,w),sum(o,q,w,g),add(o,i),sum(o,i,g),
    at(a,b,add(o,q),n,g,w,ltC(sum(o,q,w,g),n,sum(o,i,g),n,'hyp',via(sum(o,add(q,w),g),'ring',sum(o,i,g),congr(z,sum(o,z,g),add(q,w),i),'rfl'))),
    via(add(o,add(q,w)),'ring',add(o,i),congr(z,add(o,z),add(q,w),i),'rfl'),
    via(sum(o,add(q,w),g),'ring',sum(o,i,g),congr(z,sum(o,z,g),add(q,w),i),'rfl')),notLt(i,q))
lemma('period_window_extend',[a,b,o,n,g,q],[P(a,b,o,n,q),P(a,b,add(o,q),n,g),le(sum(o,q,q),n),lt(0,q),dvd(g,q)],P(a,b,o,n,g),
  gen(i,intro(cases(goalExtend,lt(i,q),
    cases(goalExtend,lt(add(i,g),q),apply('period_window_extend_low',[a,b,o,n,g,q,i]),eHigh),eSuffix))))
// Euclidean subtraction carries the actual greatest-divisor predicate.
const gcdShift=(r,q,g,h='hyp')=>gTransfer(q,add(r,q),r,g,witnesses([0,1],'ring'),h)
lemma('period_gcd_subtract',[r,q,g],[G(add(r,q),q,g)],G(r,q,g),gcdShift(r,q,g))
const dvdG=(p,q,g)=>apply('gcd_dvd_right',[p,q,g])
const dvdR=(r,q,g)=>apply('gcd_dvd_left',[r,q,g],[gcdShift(r,q,g)])
const nonzeroOfPositive=x=>intro(conflict(0,x,'hyp',fromEq(x,0)))
const enough=(o,n,r,q,g)=>cancel(sum(o,q,q),n,g,trans(sum(o,q,q,g),sum(o,add(r,q),q),add(n,g),
  leC(sum(o,q,q,g),sum(o,add(r,q),q),add(g,sum(o,q,q)),add(r,sum(o,q,q)),
    plus(g,r,sum(o,q,q),sum(o,q,q),dvdLE(g,r,dvdR(r,q,g),nonzeroOfPositive(r)),refl(sum(o,q,q)))),'hyp'))
lemma('period_gcd_extension',[a,b,o,n,r,q,g],[G(add(r,q),q,g),B(o,n,add(r,q),q,g),lt(0,r),lt(0,q),P(a,b,o,n,q),P(a,b,add(o,q),n,g)],P(a,b,o,n,g),
  apply('period_window_extend',[a,b,o,n,g,q],['hyp','hyp',enough(o,n,r,q,g),'hyp',dvdG(add(r,q),q,g)]))
lemma('period_gap_positive',[p,q,r],[eq(add(q,r),p),lt(q,p)],lt(0,r),
  strict(0,r,zero(r),intro(conflict(q,p,'hyp',fromEq(p,q,via(add(q,r),sym(),add(q,0),congr(z,add(q,z),r,0,sym()),'ring'))))))
const Pmeasure=m=>{
  const [a,b,o,n,p,q,g]=vars('wordCode wordStride windowStart windowEnd periodOne periodTwo commonPeriod')
  return every([a,b,o,n,p,q,g],impl(eq(add(p,q),m),G(p,q,g),B(o,n,p,q,g),P(a,b,o,n,p),P(a,b,o,n,q),P(a,b,o,n,g)))
}
const ltAddPos=(p,q,h='hyp')=>ltC(p,add(p,q),add(0,p),add(q,p),plusLt(0,q,p,p,h,refl(p)))
const posNe=x=>strict(0,x,zero(x),intro(mp(eq(x,0),'hyp',sym())))
const withMeasure=(m,p,q,r,g,ih)=>{
  const hp=via(add(q,r),'ring','hyp')
  const hpSym=sym(hp)
  const gt=apply('period_gap_positive',[p,q,r])
  const bound=(x)=>B(o,n,x,q,g)
  const gcd=(x)=>G(x,q,g)
  const long=(x)=>P(a,b,o,n,x)
  const pSum=add(r,q)
  const gcdSmall=gcdShift(r,q,g)
  const smaller=ltC(pSum,m,p,add(p,q),ltAddPos(p,q,posNe(q)),hp,'hyp')
  const IH=ih(pSum,smaller)
  const [aa,bb,oo,nn,pp,qq,gg]=vars('recursiveCode recursiveStride recursiveStart recursiveEnd recursiveP recursiveQ recursiveG')
  const subproof=invoke([aa,bb,oo,nn,pp,qq,gg],[eq(add(pp,qq),pSum),G(pp,qq,gg),B(oo,nn,pp,qq,gg),P(aa,bb,oo,nn,pp),P(aa,bb,oo,nn,qq)],P(aa,bb,oo,nn,gg),
    [a,b,add(o,q),n,r,q,g],['rfl',gcdSmall,leC(sum(add(o,q),r,q),add(n,g),sum(o,pSum,q),add(n,g),'hyp'),
      apply('period_window_diff',[a,b,o,n,r,q]),apply('period_window_restrict',[a,b,o,n,q,q])],IH)
  return have(eq(pSum,p),hp,
    have(gcd(pSum),change(gcd,p,pSum,hpSym,'hyp'),
      have(bound(pSum),change(bound,p,pSum,hpSym,'hyp'),
        have(long(pSum),change(long,p,pSum,hpSym,'hyp'),
          have(lt(0,r),gt,
            apply('period_gcd_extension',[a,b,o,n,r,q,g],['hyp','hyp','hyp',posNe(q),'hyp',subproof]))))))
}
const ordered=(m,p,q,g,ih)=>gap(r,q,p,withMeasure(m,p,q,r,g,ih),weaken(q,p))
const periodZeroLeft=(p,q,g)=>have(G(0,q,g),change(t=>G(t,q,g),p,0,'hyp','hyp'),
  change(t=>P(a,b,o,n,t),q,g,sym(apply('gcd_unique',[0,q,g,q],['hyp',use('gcd_zero_left',q)])),'hyp'))
const periodZeroRight=(p,q,g)=>have(G(p,0,g),change(t=>G(p,t,g),q,0,'hyp','hyp'),
  change(t=>P(a,b,o,n,t),p,g,sym(apply('gcd_unique',[p,0,g,p],['hyp',use('gcd_zero_right',p)])),'hyp'))
const periodSame=(p,q,g)=>have(G(p,p,g),change(t=>G(p,t,g),q,p,sym(),'hyp'),
  change(t=>P(a,b,o,n,t),p,g,sym(apply('gcd_unique',[p,p,g,p],['hyp',use('gcd_self',p)])),'hyp'))
const reverseOrder=(m,p,q,g,ih)=>have(G(q,p,g),apply('gcd_symm',[p,q,g]),
  have(B(o,n,q,p,g),leC(sum(o,q,p),add(n,g),sum(o,p,q),add(n,g),'hyp'),
    have(eq(add(q,p),m),via(add(p,q),'ring','hyp'),
      have(lt(p,q),strict(p,q,notLt(q,p),'hyp'),ordered(m,q,p,g,ih)))))
const full=strongInduction(Pmeasure,(m,ih)=>{
  const goal=P(a,b,o,n,g)
  return gens([a,b,o,n,p,q,g],intros(5,
    cases(goal,eq(p,0),periodZeroLeft(p,q,g),
      cases(goal,eq(q,0),periodZeroRight(p,q,g),
        cases(goal,eq(p,q),periodSame(p,q,g),
          cases(goal,lt(q,p),ordered(m,p,q,g,ih),reverseOrder(m,p,q,g,ih)))))))
})
// use a fresh binder family when instantiating the universal measure theorem;
// the exported theorem has all actual β parameters explicit.
const [aa,bb,oo,nn,pp,qq,gg]=vars('finalCode finalStride finalStart finalEnd finalP finalQ finalG')
const [fa,fb,fo,fn,fp,fq,fg]=vars('exportCode exportStride exportStart exportEnd exportP exportQ exportG')
lemma('scope_list_period_gcd',[fa,fb,fo,fn,fp,fq,fg],[G(fp,fq,fg),B(fo,fn,fp,fq,fg),P(fa,fb,fo,fn,fp),P(fa,fb,fo,fn,fq)],P(fa,fb,fo,fn,fg),
  have(all(m,Pmeasure(m)),full,
    invoke([aa,bb,oo,nn,pp,qq,gg],[eq(add(pp,qq),add(fp,fq)),G(pp,qq,gg),B(oo,nn,pp,qq,gg),P(aa,bb,oo,nn,pp),P(aa,bb,oo,nn,qq)],P(aa,bb,oo,nn,gg),
      [fa,fb,fo,fn,fp,fq,fg],['rfl','hyp','hyp','hyp','hyp'],spec(m,Pmeasure(m),add(fp,fq)))))
const whole=id=>{const e=entries.get(id);return every(e.xs,impl(...e.hs,e.goal))}
lemma('scope_list_period_gcd_full',[],[],and(whole('beta_append'),whole('scope_list_period_gcd')),both(use('beta_append'),use('scope_list_period_gcd')))
const id=process.argv[3]??'scope_list_period_gcd_full'
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
