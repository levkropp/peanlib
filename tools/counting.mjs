import {vars,v,s,eq,lt,neg,imp,impl,and,conj,all,every,ex,gens,intro,intros,mp,ap,pack,both,
  left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,lemma,apply,use,have,invoke,
  induct,absurd,cases} from './calculus.mjs'
import {refl,zero,succLe,conflict,strict,ltLe,change,unsucc,posSucc} from './order.mjs'
import {coprime as C,totient as Totient} from './graphs.mjs'
import {cells} from './sequence.mjs'
import {contradict} from './divisibility.mjs'
import {readEntry,sameEntry} from './entry.mjs'
import {appendCode,copyEntry} from './append.mjs'
import {readBack} from './tabulate.mjs'
import {count,coprimeCount as H} from './count-graph.mjs'

// Derive prefix counting laws for any fixed first-order predicate.
// The two branches are both proved in PA. No JavaScript test selects
// whether a symbolic index is counted.
export function declareCount(key,params,P){
  const [a,b,c,d,x,y,z,n,i,j,u,w,p,q,t]=vars(
    'code stride newCode newStride value second result n i j u w p q replacement')
  const F=(n,x)=>count(P,n,x)
  const S=cells(a,b),T=cells(c,d)
  const choose=(i,x,put)=>and(imp(P(i),put(s(x))),imp(neg(P(i)),put(x)))
  const next=(S,i,x)=>choose(i,x,y=>S(s(i),y))
  const result=(n,x,z)=>choose(n,x,y=>eq(z,y))
  const rule=(S,n)=>every([i,u],impl(lt(i,n),S(i,u),next(S,i,u)))
  const pieces=(S,n,x)=>[S(0,0),rule(S,n),S(n,x)]
  const trace=(n,x,body)=>{
    const fs=pieces(S,n,x)
    return obtainAll([a,b],conj(...fs),'hyp',unpack(fs,'hyp',body))
  }
  const at=(n,i,u,p,h)=>invoke([j,w],[lt(j,n),S(j,w)],next(S,j,w),[i,u],[p,h])
  const copy=(i,u,p,h)=>copyEntry(a,b,c,d,s(n),i,u,p,h)
  const initial=both(witness(0),witness(0))
  const base=gens([i,u],intros(2,absurd(conflict(i,0,'hyp',zero(i)))))
  lemma(key+'_start',params,[],F(0,0),witnesses([0,0],pack(initial,base,initial)))
  lemma(key+'_at_zero',[...params,z],[F(0,z)],eq(z,0),trace(0,z,sameEntry(a,b,0,z,0)))

  const yes=(i,x,f,d)=>mp(P(i),left(imp(neg(P(i)),f(x)),d))
  const no=(i,x,f,d)=>mp(neg(P(i)),right(imp(P(i),f(s(x))),d))
  const lastValue=change(t=>T(t,u),i,n,'hyp','hyp')
  const equals=sameEntry(c,d,n,x,u,copy(n,x,refl(s(n))),lastValue)
  const last=change(t=>next(T,t,u),n,i,sym(),change(t=>next(T,n,t),x,u,equals,'hyp'))
  const old=at(n,i,u,'hyp',readBack(a,b,c,d,s(n),i,u))
  const take=(fn,v)=>intro(copy(s(i),v,succLe(s(i),n),
    fn(i,u,r=>S(s(i),r),old)))
  const previous=have(lt(i,n),strict(i,n,unsucc(i,n)),both(take(yes,s(u)),take(no,u)))
  const extended=gens([i,u],intros(2,cases(next(T,i,u),eq(i,n),last,previous)))
  const impossible=intro(contradict(P(n)))
  for(const [flag,h,value,direct] of [
    ['hit',P(n),s(x),both(intro('hyp'),impossible)],
    ['miss',neg(P(n)),x,both(impossible,intro('hyp'))]]){
    const line=have(next(T,n,x),direct,witnesses([c,d],pack(copy(0,0,posSucc(n)),extended,'hyp')))
    lemma(key+'_'+flag,[...params,n,x],[F(n,x),h],F(s(n),value),
      trace(n,x,appendCode(a,b,s(n),value,c,d,line)))
  }
  const step=flag=>apply(key+'_'+flag,[...params,n,x])
  lemma(key+'_total',params,[],all(n,ex(x,F(n,x))),induct(n,
    witness(0,use(key+'_start',...params)),obtain(x,F(n,x),'hyp',
      cases(ex(y,F(s(n),y)),P(n),witness(s(x),step('hit')),witness(x,step('miss'))))))

  // Restrict a longer computation to its prefix. Reading the last cell
  // determines the result even when the two codes of the prefix differ.
  const prefix=gens([i,u],intros(2,at(s(n),i,u,ltLe(i,n,s(n),'hyp',use('le_succ',n)))))
  const earlier=witnesses([a,b],pack('hyp',prefix,'hyp'))
  const end=(fn,v)=>intro(sameEntry(a,b,s(n),z,v,'hyp',fn(n,x,
    r=>S(s(n),r),at(s(n),n,x,refl(s(n))))))
  const split=(z,x)=>[F(n,x),result(n,x,z)]
  const peelEnd=both(end(yes,s(x)),end(no,x))
  lemma(key+'_peel',[...params,n,z],[F(s(n),z)],ex(x,and(...split(z,x))),
    trace(s(n),z,obtain(x,S(n,x),readEntry(a,b,n),witness(x,both(earlier,peelEnd)))))
  const peel=(z,u,body)=>obtain(u,and(...split(z,u)),apply(key+'_peel',[...params,n,z]),
    unpack(split(z,u),'hyp',body))
  const single=n=>every([x,y],impl(F(n,x),F(n,y),eq(x,y)))
  const start=via(0,apply(key+'_at_zero',[...params,x]),sym(apply(key+'_at_zero',[...params,y])))
  const ih=invoke([p,q],[F(n,p),F(n,q)],eq(p,q),[u,w])
  const match=(fn,v,other,e)=>via(v,fn(n,u,t=>eq(x,t)),other,e,sym(fn(n,w,t=>eq(y,t))))
  const same=cases(eq(x,y),P(n),match(yes,s(u),s(w),['congrS',ih]),match(no,u,w,ih))
  const uniq=d=>gens([x,y],intros(2,d))
  lemma(key+'_unique',params,[],all(n,single(n)),
    induct(n,uniq(start),uniq(peel(x,u,peel(y,w,same)))))
  const stepEq=(v,name)=>intro(ap(use(key+'_unique',...params,s(n),z,v),
    [F(s(n),z)],[F(s(n),v),step(name)]))
  lemma(key+'_at_succ',[...params,n,x,z],[F(n,x),F(s(n),z)],result(n,x,z),
    both(stepEq(s(x),'hit'),stepEq(x,'miss')))
}

const [m,x,y]=vars('number count other')
declareCount('coprime_count',[m],i=>C(m,i))
export const countAt=(m,k,x,f)=>obtain(x,H(m,k,x),use('coprime_count_total',m,k),f)
export const withTotient=(m,x,f)=>countAt(m,m,x,f)
export const countsAgree=(m,k,x,y,p,q)=>ap(use('coprime_count_unique',m,k,x,y),[H(m,k,x),p],[H(m,k,y),q])
export const sameTotient=(m,x,y,p,q)=>countsAgree(m,m,x,y,p,q)
lemma('totient_total',[m],[],ex(x,Totient(m,x)),use('coprime_count_total',m,m))
lemma('totient_unique',[m,x,y],[Totient(m,x),Totient(m,y)],eq(x,y),sameTotient(m,x,y))
