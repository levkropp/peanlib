import {Uniform} from './faulhaber-uniform.mjs'
import {SignedUniform,SignedConv,Swap} from './faulhaber-sign.mjs'
import {Poly,PowerSum,Difference} from './faulhaber-telescope.mjs'
import './faulhaber-poly-difference.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
const [p,n,m,Fm,A,B,Cc,D,SA,SB,SC,SD,X,Y,S,a0,b0,c0,d0]=vars('p n m Fm A B C D SA SB SC SD X Y S a0 b0 c0 d0')
const fu=[Uniform(m,Fm,A,B,Cc,D),Swap(A,B,Cc,D,m,SA,SB),Swap(Cc,D,A,B,m,SC,SD),SignedConv(SA,SB,SC,SD,m,Fm)]
lemma('faulhaber_signed_uniform_project',[m,Fm,SA,SB,SC,SD],[SignedUniform(m,Fm,SA,SB,SC,SD)],SignedConv(SA,SB,SC,SD,m,Fm),obtainAll([A,B,Cc,D],conj(...fu),'hyp',unpack(fu,'hyp','hyp')))
const M=s(p),D0=mul(M,Fm),terms=(n,X,Y,S)=>[Poly(SA,SB,M,n,M,X),Poly(SC,SD,M,n,M,Y),PowerSum(p,n,S),eq(X,add(Y,mul(D0,S)))]
const [N,x,y,z]=vars('n x y z')
const telescope=invoke([x,y,z],terms(n,x,y,z).slice(0,3),terms(n,x,y,z)[3],[X,Y,S],['hyp','hyp','hyp'],spec(N,every([x,y,z],impl(...terms(N,x,y,z))),n,apply('faulhaber_polynomial_telescope',[SA,SB,SC,SD,p,Fm],[apply('faulhaber_discrete_difference',[SA,SB,SC,SD,p,Fm],[apply('faulhaber_signed_uniform_project',[M,Fm,SA,SB,SC,SD])])])) )
const inner=gen(n,obtain(X,Poly(SA,SB,M,n,M,X),use('faulhaber_poly_total',SA,SB,M,n,M),obtain(Y,Poly(SC,SD,M,n,M,Y),use('faulhaber_poly_total',SC,SD,M,n,M),obtain(S,PowerSum(p,n,S),use('faulhaber_powers_total',p,n),witnesses([X,Y,S],pack('hyp','hyp','hyp',telescope))))))
const target=exists([Fm,SA,SB,SC,SD],and(SignedUniform(M,Fm,SA,SB,SC,SD),all(n,exists([X,Y,S],conj(...terms(n,X,Y,S))))))
lemma('faulhaber_full',[p],[],target,obtainAll([Fm,SA,SB,SC,SD],SignedUniform(M,Fm,SA,SB,SC,SD),apply('faulhaber_signed_uniform_total',[M]),witnesses([Fm,SA,SB,SC,SD],both('hyp',inner))))
