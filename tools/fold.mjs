// Generate the graph, recursion equations, totality and uniqueness for
// a natural-valued fold. The operation is a term constructor and the
// initial value is accompanied by a proof of its concrete array entry.
// Every instantiation is checked by the ordinary first-order rules.
import {vars,v,s,eq,lt,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,ap,pack,
  both,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,induct,
  absurd,cases} from './calculus.mjs'
import {refl,zero,prev,succLe,conflict,strict,ltLe,change,unsucc,posSucc} from './order.mjs'
import {cells,sequence} from './sequence.mjs'
import {sameEntry} from './entry.mjs'
import {copyEntry,appendCode} from './append.mjs'

export function foldScheme(op,start,code,stride,initial){
  const advance=(P,S,i,x,y)=>conj(S(i,x),P(i,y),S(s(i),op(x,y)))
  const row=(P,S,i)=>{
    const [x,y]=vars('part value')
    return exists([x,y],advance(P,S,i,x,y))
  }
  function foldParts(P,S,n,x){
    const i=v('position')
    return [S(0,start),S(n,x),all(i,imp(lt(i,n),row(P,S,i)))]
  }
  const fold=(P,n,x)=>sequence(S=>conj(...foldParts(P,S,n,x)))
  const peelParts=(P,n,x,y,z)=>[fold(P,n,x),P(n,y),eq(z,op(x,y))]
  function peel(key,params,P,n,z,x,y,body,proof){
    const fs=peelParts(P,n,x,y,z)
    return obtainAll([x,y],conj(...fs),apply(key+'_peel',[...params,n,z],[proof]),unpack(fs,'hyp',body))
  }

  function declare(key,params,P,total,unique){
    const [a,b,c,d,x,y,z,n,i,j,g,h,u,w,r,t]=vars('trace scale new offset partial value result length index j g h u w r t')
    const S=cells(a,b),T=cells(c,d),F=(n,x)=>fold(P,n,x)
    const open=(n,x,body,proof='hyp')=>{
      const fs=foldParts(P,S,n,x)
      return obtainAll([a,b],conj(...fs),proof,unpack(fs,'hyp',body))
    }
    lemma(key+'_empty',params,[],F(0,start),witnesses([code,stride],pack(initial,initial,
      gen(i,intro(absurd(conflict(i,0,'hyp',zero(i))))))))
    lemma(key+'_zero',[...params,z],[F(0,z)],eq(z,start),open(0,z,sameEntry(a,b,0,z,start)))

    // A restriction to n retains the old trace and all earlier equations.
    const prev=gen(i,intro(invoke([j],[lt(j,s(n))],row(P,S,j),[i],[ltLe(i,n,s(n),'hyp',use('le_succ',n))])))
    const last=invoke([j],[lt(j,s(n))],row(P,S,j),[n],[refl(s(n))])
    const lastFields=[S(n,x),P(n,y),S(s(n),op(x,y))]
    const peeled=witnesses([x,y],pack(witnesses([a,b],pack('hyp','hyp',prev)),'hyp',
      sameEntry(a,b,s(n),z,op(x,y))))
    lemma(key+'_peel',[...params,n,z],[F(s(n),z)],exists([x,y],conj(...peelParts(P,n,x,y,z))),
      open(s(n),z,obtainAll([x,y],conj(...lastFields),last,unpack(lastFields,'hyp',peeled))))

    // Extending the trace may change both components of its beta code.
    const copy=(i,w,p)=>copyEntry(a,b,c,d,s(n),i,w,p)
    const fresh=witnesses([x,y],pack(copy(n,x,refl(s(n))),'hyp','hyp'))
    const oldFields=[S(i,u),P(i,w),S(s(i),op(u,w))]
    const stored=witnesses([u,w],pack(copy(i,u),'hyp',copy(s(i),op(u,w),succLe(s(i),n))))
    const earlier=have(lt(i,n),strict(i,n,unsucc(i,n)),
      obtainAll([u,w],conj(...oldFields),invoke([j],[lt(j,n)],row(P,S,j),[i]),
        unpack(oldFields,'hyp',stored)))
    const extend=gen(i,intro(cases(row(P,T,i),eq(i,n),rw(i,n,'hyp',fresh),earlier)))
    lemma(key+'_snoc',[...params,n,x,y],[F(n,x),P(n,y)],F(s(n),op(x,y)),
      open(n,x,appendCode(a,b,s(n),op(x,y),c,d,witnesses([c,d],pack(copy(0,start,posSucc(n)),'hyp',extend)))))

    const append=obtain(x,F(n,x),'hyp',obtain(y,P(n,y),total(n),
      witness(op(x,y),apply(key+'_snoc',[...params,n,x,y]))))
    lemma(key+'_total',params,[],all(n,ex(x,F(n,x))),
      induct(n,witness(start,use(key+'_empty',...params)),append))
    const single=n=>every([x,y],impl(F(n,x),F(n,y),eq(x,y)))
    const base=gens([x,y],intros(2,via(start,apply(key+'_zero',[...params,x]),
      sym(apply(key+'_zero',[...params,y])))))
    const ih=invoke([g,h],[F(n,g),F(n,h)],eq(g,h),[u,r])
    const end=via(op(u,w),'hyp',op(r,t),rw(u,r,ih,rw(w,t,unique(n,w,t),'rfl')),sym())
    const bothLast=peel(key,params,P,n,x,u,w,peel(key,params,P,n,y,r,t,end))
    lemma(key+'_unique',params,[],all(n,single(n)),induct(n,base,gens([x,y],intros(2,bothLast))))
  }
  const uniqueValue=(key,params,P,n,x,y,p,q)=>ap(use(key+'_unique',...params,n,x,y),
    [fold(P,n,x),p],[fold(P,n,y),q])
  return {fold,declare,peel,peelParts,uniqueValue}
}
