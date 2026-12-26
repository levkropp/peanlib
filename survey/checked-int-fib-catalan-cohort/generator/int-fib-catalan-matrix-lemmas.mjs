import '../tools/proofs.mjs';import '../tools/signed-codes.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries} from '../tools/calculus.mjs'
import {change} from '../tools/order.mjs'
import {fib as F,even as E} from '../tools/graphs.mjs'
import {fibSum,readFib,fibZero,fibOne,setFib,sameFib} from '../tools/fibonacci.mjs'
import {addition} from '../tools/fib-add.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const ad=(a,b)=>a===0?b:b===0?a:add(a,b),mu=(a,b)=>a===0||b===0?0:a===1?b:b===1?a:mul(a,b),N=x=>[x,0],D=(x,y)=>[x,y],A=(a,b)=>[ad(a[0],b[0]),ad(a[1],b[1])],M=(a,b)=>[ad(mu(a[0],b[0]),mu(a[1],b[1])),ad(mu(a[1],b[0]),mu(a[0],b[1]))],G=a=>[a[1],a[0]],S=(a,b)=>A(a,G(b)),Q=a=>M(a,a),Z=(a,b)=>eq(ad(a[0],b[1]),ad(a[1],b[0]));
// For general abstract signed pair symbols we need literal raw pair operations matching existing signed_eq recipes.
const rawZ=(a,b)=>eq(add(a[0],b[1]),add(a[1],b[0]))
const [a,b,c,d,u,v,w,z]=vars('a b c d u v w z')
const combine=(X,Y)=>[D(ad(mu(X[0],Y[1]),mu(X[1],Y[0])),mu(X[0],Y[0])),N(ad(mu(X[0],Y[0]),mu(X[1],Y[1])))];
const L=(a,b,c,d)=>S(M(a,d),M(b,c)),T=(a,b,c,d)=>S(S(M(b,d),M(b,c)),M(a,c)),H=(u,v,w,z)=>S(S(M(v,z),M(u,w)),M(u,z));
const det=(a,b)=>S(S(Q(b),M(a,b)),Q(a));
const X=[N(a),N(b)],Y=[N(c),N(d)],U=[N(u),N(v)],V=[N(w),N(z)];const P=combine([a,b],[u,v]),R=combine([c,d],[w,z]);const l=L(...X,...Y),t=T(...X,...Y),h=H(...U,...V),g=L(...U,...V),l1=L(...P,...R),t1=T(...P,...R);
lemma('scope_catalan_graph_l1',[a,b,c,d,u,v,w,z],[],Z(l1,A(M(l,h),M(t,g))),'ring');
lemma('scope_catalan_graph_t1',[a,b,c,d,u,v,w,z],[],Z(t1,A(M(t,h),M(A(l,t),g))),'ring');
lemma('scope_catalan_graph_det',[a,b,c,d],[],Z(det(l,t),M(det(...X),det(...Y))),'ring');
lemma('scope_catalan_graph_poly_base',[a,b,c,d,u,v,w,z],[],conj(Z(l1,A(M(l,h),M(t,g))),Z(t1,A(M(t,h),M(A(l,t),g))),Z(det(l,t),M(det(...X),det(...Y)))),both(use('scope_catalan_graph_l1',a,b,c,d,u,v,w,z),both(use('scope_catalan_graph_t1',a,b,c,d,u,v,w,z),use('scope_catalan_graph_det',a,b,c,d))));
