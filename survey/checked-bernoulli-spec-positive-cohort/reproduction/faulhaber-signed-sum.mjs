import './faulhaber-complete.mjs'
import {SignedConv,SignedUniform} from './faulhaber-sign.mjs'
import {USum} from './faulhaber-uniform.mjs'
import {entries,vars,v,add,eq,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witnesses,lemma,apply,use,have,spec,invoke} from '../tools/calculus.mjs'
import {refl} from '../tools/order.mjs'
import {conditionalRequest} from './pa-conditional.mjs'
const [n,F,A,B,C,D,X,Y,r,x,y]=vars('n F A B C D X Y r x y')
const target=(r,x,y)=>and(imp(eq(r,1),eq(x,add(y,F))),imp(neg(eq(r,1)),eq(x,y)))
const graphs=[SignedUniform(n,F,A,B,C,D),USum(A,B,n,n,X),USum(C,D,n,n,Y),target(n,X,Y)]
const conv=invoke([r,x,y],[le(r,n),USum(A,B,r,r,x),USum(C,D,r,r,y)],target(r,x,y),[n,X,Y],[refl(n),'hyp','hyp'],apply('faulhaber_signed_uniform_project',[n,F,A,B,C,D]))
lemma('faulhaber_signed_sum_full',[n],[],exists([F,A,B,C,D,X,Y],conj(...graphs)),
 obtainAll([F,A,B,C,D],SignedUniform(n,F,A,B,C,D),apply('faulhaber_signed_uniform_total',[n]),obtain(X,USum(A,B,n,n,X),use('faulhaber_uniform_total',A,B,n,n),obtain(Y,USum(C,D,n,n,Y),use('faulhaber_uniform_total',C,D,n,n),witnesses([F,A,B,C,D,X,Y],pack('hyp','hyp','hyp',conv))))))
const pf=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((t,h)=>imp(h,t),e.goal))}
lemma('faulhaber_complete_signed_sum',[],[],and(pf('bernoulli_graph_bundle'),pf('faulhaber_signed_sum_full')),both(use('bernoulli_graph_bundle'),use('faulhaber_signed_sum_full')))
