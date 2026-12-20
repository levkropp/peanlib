import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {cells} from './sequence.mjs'
import {readEntry,sameEntry} from './entry.mjs'
import {appendCode,copyEntry} from './append.mjs'
import {readBack} from './tabulate.mjs'
import {power,factorial} from './graphs.mjs'

// Generate finite PA proofs for f(0)=1 and f(i+1)=step(i,f(i)).
// Each graph is a pair of ordinary numbers coding a trace. The step
// lemma appends a fresh row and proves that earlier entries still agree.
function declare(key,params,F,step){
  const [a,b,c,d,x,y,z,n,i,j,u,w,p,q,r,t]=vars(
    'code stride newCode newStride value second result n i j u w p q r replacement')
  const S=cells(a,b),T=cells(c,d)
  const next=(S,i,x)=>S(s(i),step(i,x))
  const rule=(S,n)=>every([i,u],impl(lt(i,n),S(i,u),next(S,i,u)))
  const pieces=(S,n,x)=>[S(0,1),rule(S,n),S(n,x)]
  const unpackTrace=(n,x,body,proof='hyp')=>{
    const fs=pieces(S,n,x)
    return obtainAll([a,b],conj(...fs),proof,unpack(fs,'hyp',body))
  }
  const at=(n,i,u,p,h)=>invoke([j,w],[lt(j,n),S(j,w)],next(S,j,w),[i,u],[p,h])
  const copy=(i,u,p,h)=>copyEntry(a,b,c,d,s(n),i,u,p,h)
  const initial=both(witness(0),witness(0))
  const base=gens([i,u],intros(2,absurd(conflict(i,0,'hyp',zero(i)))))
  lemma(key+'_start',params,[],F(0,1),witnesses([1,1],pack(initial,base,initial)))
  lemma(key+'_at_zero',[...params,z],[F(0,z)],eq(z,1),unpackTrace(0,z,sameEntry(a,b,0,z,1)))

  const lastValue=change(t=>T(t,u),i,n,'hyp','hyp')
  const equals=sameEntry(c,d,n,x,u,copy(n,x,refl(s(n))),lastValue)
  const last=change(t=>next(T,t,u),n,i,sym(),change(t=>next(T,n,t),x,u,equals,'hyp'))
  const old=readBack(a,b,c,d,s(n),i,u)
  const previous=have(lt(i,n),strict(i,n,unsucc(i,n)),
    copy(s(i),step(i,u),succLe(s(i),n),at(n,i,u,'hyp',old)))
  const extended=gens([i,u],intros(2,cases(next(T,i,u),eq(i,n),last,previous)))
  lemma(key+'_step',[...params,n,x],[F(n,x)],F(s(n),step(n,x)),
    unpackTrace(n,x,appendCode(a,b,s(n),step(n,x),c,d,
      witnesses([c,d],pack(copy(0,1,posSucc(n)),extended,'hyp')))))
  lemma(key+'_total',params,[],all(n,ex(x,F(n,x))),induct(n,
    witness(1,use(key+'_start',...params)),
    obtain(x,F(n,x),'hyp',witness(step(n,x),apply(key+'_step',[...params,n,x])))))

  // Restrict a longer trace to its prefix, retaining the old code.
  const prefix=gens([i,u],intros(2,at(s(n),i,u,ltLe(i,n,s(n),'hyp',use('le_succ',n)))))
  const earlier=witnesses([a,b],pack('hyp',prefix,'hyp'))
  const end=sameEntry(a,b,s(n),z,step(n,x),'hyp',at(s(n),n,x,refl(s(n))))
  const split=(n,z,x)=>and(F(n,x),eq(z,step(n,x)))
  lemma(key+'_peel',[...params,n,z],[F(s(n),z)],ex(x,split(n,z,x)),
    unpackTrace(s(n),z,obtain(x,S(n,x),readEntry(a,b,n),witness(x,both(earlier,end)))))
  const peel=(z,u,body)=>obtain(u,split(n,z,u),apply(key+'_peel',[...params,n,z]),body)
  const single=n=>every([x,y],impl(F(n,x),F(n,y),eq(x,y)))
  const start=via(1,apply(key+'_at_zero',[...params,x]),sym(apply(key+'_at_zero',[...params,y])))
  const ih=invoke([p,q],[F(n,p),F(n,q)],eq(p,q),[u,w],
    [left(eq(x,step(n,u))),left(eq(y,step(n,w)))])
  const same=via(step(n,u),right(F(n,u)),step(n,w),congr(t,step(n,t),u,w,ih),sym(right(F(n,w))))
  const uniq=d=>gens([x,y],intros(2,d))
  lemma(key+'_unique',params,[],all(n,single(n)),
    induct(n,uniq(start),uniq(peel(x,u,peel(y,w,same)))))
  lemma(key+'_at_succ',[...params,n,x,y],[F(n,x),F(s(n),y)],eq(y,step(n,x)),
    ap(use(key+'_unique',...params,s(n),y,step(n,x)),[F(s(n),y)],
      [F(s(n),step(n,x)),apply(key+'_step',[...params,n,x])]))
}

const a=v('base')
declare('power',[a],(n,z)=>power(a,n,z),(_,x)=>mul(x,a))
declare('factorial',[],factorial,(i,x)=>mul(s(i),x))

export const readPower=(a,n,x,d)=>obtain(x,power(a,n,x),use('power_total',a,n),d)
export const readFact=(n,x,d)=>obtain(x,factorial(n,x),use('factorial_total',n),d)
export const samePower=(a,n,x,y,p,q)=>ap(use('power_unique',a,n,x,y),
  [power(a,n,x),p],[power(a,n,y),q])
export const sameFact=(n,x,y,p,q)=>ap(use('factorial_unique',n,x,y),
  [factorial(n,x),p],[factorial(n,y),q])
