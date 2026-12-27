import './faulhaber-complete.mjs'
import {Uniform,UniformConv,USum} from './faulhaber-uniform.mjs'
import {SignedUniform,SignedConv} from './faulhaber-sign.mjs'
import {entries,vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witnesses,via,sym,rw,lemma,apply,use,have,invoke} from '../tools/calculus.mjs'
import {choose as C,sub as Sub} from '../tools/graphs.mjs'
import {readSub} from '../tools/log-division.mjs'
import {subEq} from '../tools/truncated.mjs'
import {readChoose} from '../tools/pascal.mjs'
import {refl} from '../tools/order.mjs'
const [n,i,k,a,b,c,z,q,F,A,B,D,E,X,Y,r,x,y]=vars('n i k a b c z q F A B D E X Y r x y')
const coefficient=(n,i,k,a,b,c)=>[Sub(n,i,k),C(n,i,a),C(n,k,b),C(s(n),i,c),eq(mul(s(k),c),mul(s(n),b))]
export const SpecCoefficients=n=>all(i,imp(le(i,n),exists([k,a,b,c],conj(...coefficient(n,i,k,a,b,c)))))
const eqGap=eq(add(i,k),n),symChoose=invoke([z,q],[C(n,i,z),C(n,k,q)],eq(z,q),[a,b],['hyp','hyp'],apply('nat_choose_symm_of_eq_add',[n,i,k],[sym('hyp')]))
const adjacent=apply('bernoulli_choose_adjacent',[n,i,k,a,c])
const cProof=via(mul(s(n),a),adjacent,rw(a,b,symChoose,'ring'))
lemma('faulhaber_spec_coefficients',[n],[],SpecCoefficients(n),gen(i,intro(readSub(n,i,k,have(eqGap,subEq(n,i,k),readChoose(n,i,a,readChoose(n,k,b,readChoose(s(n),i,c,witnesses([k,a,b,c],pack('hyp','hyp','hyp','hyp',cProof))))))))))
const m=s(n),positiveEq=eq(X,add(Y,mul(m,F)))
const posfields=[Uniform(m,F,A,B,D,E),USum(A,B,m,m,X),USum(D,E,m,m,Y),positiveEq,SpecCoefficients(n)]
const pEq=invoke([r,x,y],[le(r,m),USum(A,B,r,r,x),USum(D,E,r,r,y)],eq(x,add(y,mul(r,F))),[m,X,Y],[refl(m),'hyp','hyp'],apply('faulhaber_uniform_conv_project',[m,F,A,B,D,E]))
lemma('faulhaber_spec_positive_graph',[n],[],exists([F,A,B,D,E,X,Y],conj(...posfields)),obtainAll([F,A,B,D,E],Uniform(m,F,A,B,D,E),apply('faulhaber_uniform_bundle_total',[m]),obtain(X,USum(A,B,m,m,X),use('faulhaber_uniform_total',A,B,m,m),obtain(Y,USum(D,E,m,m,Y),use('faulhaber_uniform_total',D,E,m,m),witnesses([F,A,B,D,E,X,Y],pack('hyp','hyp','hyp',pEq,apply('faulhaber_spec_coefficients',[n])))))))
const signedEq=and(imp(eq(m,1),eq(X,add(Y,F))),imp(neg(eq(m,1)),eq(X,Y)))
const sfields=[SignedUniform(m,F,A,B,D,E),USum(A,B,m,m,X),USum(D,E,m,m,Y),signedEq,SpecCoefficients(n)]
const sEq=invoke([r,x,y],[le(r,m),USum(A,B,r,r,x),USum(D,E,r,r,y)],and(imp(eq(r,1),eq(x,add(y,F))),imp(neg(eq(r,1)),eq(x,y))),[m,X,Y],[refl(m),'hyp','hyp'],apply('faulhaber_signed_uniform_project',[m,F,A,B,D,E]))
lemma('faulhaber_spec_signed_graph',[n],[],exists([F,A,B,D,E,X,Y],conj(...sfields)),obtainAll([F,A,B,D,E],SignedUniform(m,F,A,B,D,E),apply('faulhaber_signed_uniform_total',[m]),obtain(X,USum(A,B,m,m,X),use('faulhaber_uniform_total',A,B,m,m),obtain(Y,USum(D,E,m,m,Y),use('faulhaber_uniform_total',D,E,m,m),witnesses([F,A,B,D,E,X,Y],pack('hyp','hyp','hyp',sEq,apply('faulhaber_spec_coefficients',[n])))))))
