import './pell-approx-quotient.mjs'
import {B,C} from './pell-approx-interval.mjs'
import {len,ns} from './pell-approx-collision.mjs'
import {Knorm} from './pell-approx-label.mjs'
import {vars,v,add,mul,eq,lt,le,conj,exists,obtainAll,unpack,lemma,apply} from '../tools/calculus.mjs'
import {sq} from '../tools/sqrt.mjs'
import {division as D} from '../tools/graphs.mjs'
const [d,T,x,y,X,Y,p,n,r,t,q,w,Q,W,u,vv]=vars('d bound x y X Y normpos normneg rx ry q w Q W u v')
const m=add(p,n),limit=mul(add(add(sq(d),mul(2,d)),2),sq(T))
const joint=[lt(y,Y),le(y,T),le(Y,T),le(x,mul(d,y)),le(X,mul(d,Y)),Knorm(d,x,y,p,n),Knorm(d,X,Y,p,n),D(x,m,q,r),D(y,m,w,t),D(X,m,Q,r),D(Y,m,W,t)]
const vs=[x,y,X,Y,p,n,r,t,q,w,Q,W]
lemma('scope_pell_nonsquare_exists_bounded',[d,T],[lt(0,d),ns(d),B(d,len(d),T)],exists([u,vv],conj(le(u,limit),le(vv,limit),lt(0,vv),eq(sq(u),add(mul(d,sq(vv)),1)))),
 obtainAll(vs,conj(...joint),apply('pell_approx_same_norm_residue',[d,T]),unpack(joint,'hyp',apply('pell_ratio_bounded_solution',[d,T,...vs]))))
