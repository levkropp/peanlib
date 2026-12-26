import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {quotient as Q} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred,plusLt} from '../../tools/order.mjs'
import {forward,reverse,iff} from '../../tools/divisibility.mjs'
import {count} from '../../tools/count-graph.mjs'
import {declareCount} from '../../tools/counting.mjs'
process.env.EULER_SIGMA_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
const [a,b,q,i,n,k,j,K,h0]=vars('a b quotient i n count earlier K h0')
const H=i=>le(mul(s(i),b),a)
const C=(n,k)=>count(H,n,k)
declareCount('scope_div_card_count',[a,b],H)
const hs=[lt(0,b),Q(a,b,q)]
const edge=apply('le_quotient_iff',[a,b,q,s(i)])
lemma('scope_div_card_threshold',[a,b,q,i],hs,iff(H(i),lt(i,q)),
 both(intro(reverse(lt(i,q),le(mul(b,s(i)),a),edge,convert(mul(b,s(i)),a,mul(s(i),b),a,'hyp'))),
 intro(convert(mul(s(i),b),a,mul(b,s(i)),a,forward(lt(i,q),le(mul(b,s(i)),a),edge)))))
const prop=(n,k)=>and(imp(le(n,q),eq(k,n)),imp(le(q,n),eq(k,q)))
const whole=n=>all(K,imp(C(n,K),prop(n,K)))
const baseEq=apply('scope_div_card_count_at_zero',[a,b,K])
const base=gen(K,intro(both(intro(baseEq),intro(via(0,baseEq,sym(eqLE(q,0,'hyp',zero(q))))))))
const ih=invoke([h0],[C(n,h0)],prop(n,h0),[j])
const stepEq=apply('scope_div_card_count_at_succ',[a,b,n,j,K])
const thresholdIff=apply('scope_div_card_threshold',[a,b,q,n])
const hit=reverse(H(n),lt(n,q),thresholdIff)
const miss=intro(mp(lt(n,q),'hyp',forward(H(n),lt(n,q),thresholdIff)))
const hitEq=mp(H(n),left(imp(neg(H(n)),eq(K,j)),stepEq),hit)
const missEq=mp(neg(H(n)),right(imp(H(n),eq(K,s(j))),stepEq),miss)
const leftIH=mp(le(n,q),left(imp(le(q,n),eq(j,q)),ih),weaken(n,q))
const rightIH=mp(le(q,n),right(imp(le(n,q),eq(j,n)),ih),notLt(n,q))
const hitResult=both(intro(via(s(j),hitEq,['congrS',leftIH])),intro(via(s(j),hitEq,s(n),['congrS',leftIH],eqLE(s(n),q,'hyp','hyp'))))
const missResult=both(intro(absurd(conflict(n,q,'hyp',notLt(n,q)))),intro(via(j,missEq,rightIH)))
const step=gen(K,intro(obtain(j,C(n,j),use('scope_div_card_count_total',a,b,n),cases(prop(s(n),K),lt(n,q),hitResult,missResult))))
lemma('scope_div_card_prefix',[a,b,q],hs,all(n,whole(n)),induct(n,base,step))
const prefix=invoke([h0],[C(n,h0)],prop(n,h0),[k],['hyp'],spec(i,whole(i),n,apply('scope_div_card_prefix',[a,b,q])))
lemma('scope_div_card_claim',[a,b,q,n,k],[...hs,le(q,n),C(n,k)],eq(q,k),sym(mp(le(q,n),right(imp(le(n,q),eq(k,n)),prefix))))
const append=entries.get('beta_append')
const claim=every([a,b,q,n,k],impl(...hs,le(q,n),C(n,k),eq(q,k)))
const appendFormula=every(append.xs,impl(append.goal))
lemma('scope_div_eq_filter_card',[],[],and(appendFormula,claim),both(gens(append.xs,use('beta_append',...append.xs)),gens([a,b,q,n,k],intros(4,apply('scope_div_card_claim',[a,b,q,n,k])))))
await finish(process.argv[2]??'scope_div_eq_filter_card','.work/qr-division-card')
