import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,
  intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,
  via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr} from './calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,
  ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,
  posSucc,posPred,posMul} from './order.mjs'
import {distance as D,sub,minimum,maximum} from './graphs.mjs'
import {subZero,subEq,pick} from './truncated.mjs'

const [n,m,k,l,x,y,z,w,t]=vars('n m k l x y z w temporary')
const sum=(a,b,d)=>eq(add(a,d),b)
const forward=(a,b,d,p='hyp')=>intro(absurd(mp(sum(a,b,d),'hyp',p)))
const backward=(a,b,d,p='hyp')=>intro(p)
const other=(a,b,d,p='hyp',e='hyp')=>mp(neg(sum(a,b,d)),p,e)
const unique=(a,b,c,d,p,q)=>apply('distance_unique',[a,b,c,d],[p,q])
const atZero=(a,b,d)=>mp(D(a,b,0),left(imp(eq(a,b),D(a,b,0)),use('distance_zero',a,b)),d)
const zeroAt=(a,b,d)=>mp(eq(a,b),right(imp(D(a,b,0),eq(a,b)),use('distance_zero',a,b)),d)
lemma('distance_reverse',[n,m,x],[D(n,m,x)],D(m,n,x),
  intro(['dne',intro(mp(sum(m,n,x),'hyp',other(n,m,x)))]))
const flip=(a,b,d,p)=>apply('distance_reverse',[a,b,d],[p])
lemma('nat_dist_comm',[n,m,x,y],[D(n,m,x),D(m,n,y)],eq(x,y),
  unique(m,n,x,y,flip(n,m,x)))
lemma('nat_dist_self',[n,x],[D(n,n,x)],eq(x,0),unique(n,n,x,0,'hyp',zeroAt(n,n,'rfl')))
const allZero=(a,b,x)=>all(x,imp(D(a,b,x),eq(x,0)))
lemma('nat_eq_of_dist_eq_zero',[n,m],[allZero(n,m,t)],eq(n,m),
  obtain(x,D(n,m,x),use('distance_total',n,m),
    atZero(n,m,change(u=>D(n,m,u),x,0,mp(D(n,m,x),spec(t,imp(D(n,m,t),eq(t,0)),x)),'hyp'))))
lemma('nat_dist_eq_zero',[n,m],[eq(n,m)],allZero(n,m,x),
  gen(x,intro(unique(n,m,x,0,'hyp',zeroAt(n,m)))))
const asSub=(a,b,d,q,h)=>unique(a,b,d,q,'hyp',forward(a,b,q,subEq(b,a,q,h)))
const onLeft=(a,b,d,q,h)=>unique(a,b,d,q,'hyp',backward(a,b,q,subEq(a,b,q,h)))
lemma('nat_dist_eq_sub_of_le',[n,m],[le(n,m)],
  every([x,y],impl(D(n,m,x),sub(m,n,y),eq(x,y))),
  gens([x,y],intros(2,asSub(n,m,x,y))))
lemma('nat_dist_eq_sub_of_le_right',[n,m],[le(m,n)],
  every([x,y],impl(D(n,m,x),sub(n,m,y),eq(x,y))),
  gens([x,y],intros(2,onLeft(n,m,x,y))))

// A separate PA proof connects the distance graph to n-m + (m-n).
const dsum=add(x,y)
lemma('distance_sub_sum',[n,m,x,y],[sub(n,m,x),sub(m,n,y)],D(n,m,dsum),
  cases(D(n,m,dsum),le(n,m),
    forward(n,m,dsum,via(add(n,y),rw(x,0,subZero(n,m,x)),subEq(m,n,y))),
    backward(n,m,dsum,via(add(m,x),rw(y,0,subZero(m,n,y,opposite(n,m))),subEq(n,m,x,opposite(n,m))))))
lemma('distance_def',[n,m,z,x,y],[D(n,m,z),sub(n,m,x),sub(m,n,y)],eq(z,dsum),
  unique(n,m,z,dsum,'hyp',apply('distance_sub_sum',[n,m,x,y])))

lemma('nat_dist_tri_right',[n,m,x],[D(n,m,x)],le(m,add(n,x)),
  cases(le(m,add(n,x)),sum(n,m,x),fromEq(m,add(n,x),sym()),
    trans(m,n,add(n,x),witness(x,other(n,m,x)),witness(x,'rfl'))))
const tri=(a,b,u,d)=>apply('nat_dist_tri_right',[a,b,u],[d])
const swap=(a,b,u,d)=>trans(b,add(a,u),add(u,a),tri(a,b,u,d),fromEq(add(a,u),add(u,a)))
lemma('nat_dist_tri_left',[n,m,x],[D(n,m,x)],le(m,add(x,n)),swap(n,m,x))
lemma('nat_dist_tri_left_rev',[n,m,x],[D(n,m,x)],le(n,add(x,m)),swap(m,n,x,flip(n,m,x)))
lemma('nat_dist_tri_right_rev',[n,m,x],[D(n,m,x)],le(n,add(m,x)),tri(m,n,x,flip(n,m,x)))
lemma('nat_dist_zero_right',[n,x],[D(n,0,x)],eq(x,n),
  unique(n,0,x,n,'hyp',backward(n,0,n,use('zero_add',n))))
lemma('nat_dist_zero_left',[n,x],[D(0,n,x)],eq(x,n),
  unique(0,n,x,n,'hyp',forward(0,n,n,use('zero_add',n))))
lemma('nat_dist_pos_of_ne',[n,m],[neg(eq(n,m))],all(x,imp(D(n,m,x),lt(0,x))),
  gen(x,intro(strict(0,x,zero(x),intro(mp(eq(n,m),'hyp',
    atZero(n,m,change(u=>D(n,m,u),x,0,sym(),'hyp'))))))))

// Order estimates characterize distance without choosing an orientation.
const bound=(a,b,d,u,e)=>cancel(d,u,a,
  convert(add(d,a),add(u,a),b,add(a,u),'hyp',via(add(a,d),'ring',e)))
lemma('distance_bound',[n,m,x,y],[D(n,m,x),le(m,add(n,y)),le(n,add(m,y))],le(x,y),
  cases(le(x,y),sum(n,m,x),bound(n,m,x,y,'hyp'),bound(m,n,x,y,other(n,m,x))))
const chain=(a,b,c,v,w,p,q)=>trans(c,add(b,w),add(a,add(y,z)),tri(b,c,w,q),
  convert(add(b,w),add(a,add(y,z)),add(b,w),add(add(a,v),w),
    plus(b,add(a,v),w,w,tri(a,b,v,p),refl(w))))
lemma('nat_dist_triangle_inequality',[n,m,k,x,y,z],[D(n,k,x),D(n,m,y),D(m,k,z)],le(x,add(y,z)),
  apply('distance_bound',[n,k,x,add(y,z)],['hyp',
    chain(n,m,k,y,z),chain(k,m,n,z,y,flip(m,k,z),flip(n,m,y))]))

// Translation and scaling preserve the two difference equations.
function preserve(f,g){
  const F=f(n),G=f(m),H=g(y)
  const one=(a,b,d)=>via(f(add(a,y)),'ring',congr(t,f(t),add(a,y),b,d))
  return unique(F,G,x,H,'hyp',cases(D(F,G,H),sum(n,m,y),
    forward(F,G,H,one(n,m,'hyp')),backward(F,G,H,one(m,n,other(n,m,y)))))
}
for(const [tag,xs,f,g] of [
  ['add_add_right',[n,k,m],a=>add(a,k),a=>a],['add_add_left',[k,n,m],a=>add(k,a),a=>a],
  ['mul_right',[n,k,m],a=>mul(a,k),a=>mul(a,k)],['mul_left',[k,n,m],a=>mul(k,a),a=>mul(k,a)],
  ['succ_succ',[n,m],s,a=>a]]){
  lemma('nat_dist_'+tag,[...xs,x,y],[D(f(n),f(m),x),D(n,m,y)],eq(x,g(y)),preserve(f,g))
}

const balanced=eq(add(n,m),add(k,l))
const canc=(a,b,c,d)=>mp(eq(add(a,b),add(a,c)),use('add_left_cancel',b,c,a),d)
const moved=(a,b,c,d,e,h)=>canc(a,add(d,x),b,
  via(add(add(a,x),d),'ring',add(c,d),congr(t,add(t,d),add(a,x),c,e),h))
lemma('nat_dist_eq_intro',[n,m,k,l],[balanced],every([x,y],impl(D(n,k,x),D(l,m,y),eq(x,y))),
  gens([x,y],intros(2,unique(l,m,x,y,cases(D(l,m,x),sum(n,k,x),
    forward(l,m,x,moved(n,m,k,l,'hyp',sym())),
    backward(l,m,x,moved(k,l,n,m,other(n,k,x),'hyp')))))))

const extremes=(a,b,side,h)=>{
  const graph=change(u=>sub(b,u,w),z,a,pick('min',n,m,z,side,h),
    change(u=>sub(u,z,w),y,b,pick('max',n,m,y,side,h),'hyp'))
  return have(sub(b,a,w),graph,side?asSub(n,m,x,w,h):onLeft(n,m,x,w,h))
}
lemma('nat_dist_eq_max_sub_min',[n,m,x,y,z,w],[D(n,m,x),maximum(n,m,y),minimum(n,m,z),sub(y,z,w)],eq(x,w),
  cases(eq(x,w),le(n,m),extremes(n,m,true,'hyp'),extremes(m,n,false,opposite(n,m))))
