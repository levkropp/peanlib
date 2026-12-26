import './pell-approx-final.mjs'
import {vars,v,add,mul,eq,lt,le,conj,exists,ex,all,every,impl,imp,lemma,apply,use,pack,entries} from '../tools/calculus.mjs'
import {power as P} from '../tools/graphs.mjs'
const [a,n,x,y]=vars('base n x y')
const tot=every([a,n],ex(x,P(a,n,x)))
const zero=every([a,x],imp(P(a,0,x),eq(x,1)))
const next=every([a,n,x,y],impl(P(a,n,x),P(a,['s',n],y),eq(y,mul(x,a))))
const full=entries.get('scope_pell_nonsquare_exists_bounded').formula
lemma('pell_existence_power_cert',[],[],conj(tot,zero,next),pack(use('power_total'),use('power_at_zero'),use('power_at_succ')))
lemma('scope_pell_nonsquare_existence',[],[],conj(conj(tot,zero,next),full),pack(use('pell_existence_power_cert'),use('scope_pell_nonsquare_exists_bounded')))
