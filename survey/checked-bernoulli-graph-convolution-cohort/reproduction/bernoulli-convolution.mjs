import {Coeff} from './bernoulli-coeff.mjs'
import {Term,Sum} from './bernoulli-fold.mjs'
import {Bern,Row,Valid} from './bernoulli-trace.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl} from '../tools/order.mjs'
import {entry} from '../tools/sequence.mjs'
import {readEntry} from '../tools/entry.mjs'
import {factorial as F} from '../tools/graphs.mjs'
const [n,a,b,c,d,p,q,f,u,w,i,x,y]=vars('n a b c d p q f u w i x y')
const base=[Valid(a,b,c,d,s(n)),entry(a,b,n,p),entry(c,d,n,q),F(s(n),f),Sum(a,b,n,n,u),Sum(c,d,n,n,w)]
const bal=eq(add(p,u),add(q,add(f,w)))
const rfields=[F(s(n),f),Sum(a,b,n,n,u),Sum(c,d,n,n,w),bal]
const leftSum=add(mul(s(n),u),mul(s(n),p)),rightSum=add(add(mul(s(n),w),mul(s(n),q)),mul(s(n),f))
const target=eq(leftSum,rightSum)
const rowAt=invoke([i,x,y],[lt(i,s(n)),entry(a,b,i,x),entry(c,d,i,y)],Row(a,b,c,d,i,x,y),[n,p,q],[refl(s(n)),'hyp','hyp'])
const finish=via(mul(s(n),bal[1]),'ring',mul(s(n),bal[2]),congr(x,mul(s(n),x),bal[1],bal[2]),'ring')
lemma('bernoulli_convolution',[n],[],exists([a,b,c,d,p,q,f,u,w],conj(...base,target)),
 obtainAll([a,b,c,d],Valid(a,b,c,d,s(n)),spec(i,exists([a,b,c,d],Valid(a,b,c,d,i)),s(n),use('bernoulli_trace_total')),
 obtain(p,entry(a,b,n,p),readEntry(a,b,n),obtain(q,entry(c,d,n,q),readEntry(c,d,n),
 unpack([eq(mul(p,q),0),exists([f,u,w],conj(...rfields))],rowAt,
 obtainAll([f,u,w],conj(...rfields),'hyp',unpack(rfields,'hyp',witnesses([a,b,c,d,p,q,f,u,w],pack(...base.map(()=> 'hyp'),finish)))))))))
