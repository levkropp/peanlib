import {vars,mul,eq,lt,neg,imp,impl,and,all,every,ex,gens,intros,both,unpack,obtain,witness,
  via,lemma,apply,use,invoke} from './calculus.mjs'
import {zero,leLt} from './order.mjs'
import {coprime as C,gcd as G,modEq as M,remainder as R} from './graphs.mjs'
import {divides as dvd} from './sequence.mjs'
import {pos,factor} from './divisibility.mjs'
import {readR,sameRemainder,remBound,residuesEqual} from './mod-order.mjs'
import {sameG,useG,selfDvd} from './euclid.mjs'
import {gcdOne} from './scaling.mjs'
import {mtrans,changeM} from './modular.mjs'
import {remIs,readRem} from './parity.mjs'

const [a,b,c,g,x,q,t,r,u,h]=vars(
  'modulus coefficient target gcd solution factor inverse remainder other secondGcd')

// Normalize a Bézout coefficient to a solution strictly below the modulus.
export const residueSolution=(b,a,c,x)=>and(lt(x,a),M(a,mul(b,x),c))
const lifted=mul(t,q),bx=mul(b,x),bt=mul(b,t)
const fromInverse=apply('nat_mod_eq_mul_right',[a,bt,g,q])
const toC=changeM(a,mul(b,lifted),c,mul(bt,q),mul(g,q),fromInverse,'ring','hyp')
const residue=apply('nat_mod_eq_mul_left',[a,x,lifted,b],[sameRemainder(lifted,a,x)])
lemma('solve_linear_congruence',[b,a,g,c],[G(b,a,g),dvd(g,c),lt(0,a)],
  ex(x,residueSolution(b,a,c,x)),
  factor(g,c,q,obtain(t,M(a,bt,g),apply('bezout_mod',[b,a,g]),readR(lifted,a,x,
    witness(x,both(remBound(lifted,a,x),mtrans(a,bx,mul(b,lifted),c,residue,toC)))))))

const limited=all(h,imp(G(b,a,h),lt(h,a)))
const target=every([r,h],impl(R(bx,a,r),G(b,a,h),eq(r,h)))
const small=invoke([u],[G(b,a,u)],lt(u,a),[g])
const gcdRem=apply('nat_mod_eq_of_mod_eq',[bx,g,a],['hyp',small])
const solve=(c,g,p,q,z)=>apply('solve_linear_congruence',[b,a,g,c],[p,q,z])
const finish=(c,d,body)=>obtain(x,residueSolution(b,a,c,x),d,
  unpack([lt(x,a),M(a,bx,c)],'hyp',witness(x,both('hyp',body))))
lemma('nat_exists_mul_mod_eq_gcd',[a,b],[limited],ex(x,and(lt(x,a),target)),
  useG(b,a,g,finish(g,solve(g,g,'hyp',selfDvd(g),leLt(0,g,a,zero(g),small)),
    gens([r,h],intros(2,via(g,readRem(bx,a,g,r,gcdRem),sameG(b,a,g,h)))))))

const cp=(c,z)=>solve(c,1,gcdOne(b,a),use('one_divides',c),z)
const sameRes=every([r,u],impl(R(bx,a,r),R(c,a,u),eq(r,u)))
lemma('nat_exists_mul_mod_eq_of_coprime',[a,b,c],[C(b,a),neg(eq(a,0))],
  ex(x,and(lt(x,a),sameRes)),finish(c,cp(c,pos(a)),
    gens([r,u],intros(2,residuesEqual(a,bx,c,r,u)))))
lemma('nat_exists_mul_mod_eq_one_of_coprime',[a,b],[C(b,a),lt(1,a)],
  ex(x,and(lt(x,a),remIs(bx,a,1))),finish(1,cp(1,leLt(0,1,a,zero(1))),
    apply('nat_mod_eq_of_mod_eq',[bx,1,a])))
