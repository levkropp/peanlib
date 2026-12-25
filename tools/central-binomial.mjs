import {vars,s,add,mul,eq,lt,le,neg,imp,all,ex,gen,intro,mp,both,obtain,witness,via,sym,rw,
  lemma,apply,use,invoke,absurd,congr} from './calculus.mjs'
import {refl,convert,plusLt,posSucc,posPred} from './order.mjs'
import {choose as B,centralBinom as Z} from './graphs.mjs'
import {divides as dvd} from './sequence.mjs'
import {inc} from './log-division.mjs'
import {nonzero} from './prime.mjs'
import {chooseRow,chooseCol,sameChoose,firstChoose,choosePos} from './choose.mjs'
import {readChoose,stepChoose} from './pascal.mjs'
import {raise,columnStep} from './choose-step.mjs'
import {exactSub} from './multichoose.mjs'
import {reflect} from './choose-factorial.mjs'

const [a,n,x,y,z,j,r]=vars('column index first next value half pred')
const twice=mul(2,n),mid=s(twice),next=mul(2,inc(n))

// These three laws record totality, uniqueness and the defining
// equation. The center of row 2n is column n, including at n=0.
lemma('central_binom_total',[n],[],ex(x,Z(n,x)),use('choose_total',twice,n))
lemma('central_binom_unique',[n,x,y],[Z(n,x),Z(n,y)],eq(x,y),sameChoose(twice,n,x,y))
lemma('nat_central_binom_eq_two_mul_choose',[n,x,y],[Z(n,x),B(twice,n,y)],eq(x,y),
  apply('central_binom_unique',[n,x,y]))
lemma('nat_central_binom_pos',[n,x],[Z(n,x)],lt(0,x),choosePos(twice,n,x,witness(n)))
const known=all(x,imp(Z(n,x),eq(x,0)))
lemma('nat_central_binom_ne_zero',[n],[],neg(known),
  intro(readChoose(twice,n,z,mp(eq(z,0),nonzero(z,apply('nat_central_binom_pos',[n,z])),
    invoke([j],[Z(n,j)],eq(j,0),[z])))))
lemma('nat_central_binom_zero',[x],[Z(0,x)],eq(x,1),firstChoose(mul(2,0),x))
const half=both(intro(absurd(mp(eq(2,0),['nz',1]))),
  intro(witness(0,both(posSucc(1),'ring'))))
lemma('nat_choose_le_central_binom',[a,n,x,z],[B(twice,a,x),Z(n,z)],le(x,z),
  apply('nat_choose_le_middle',[a,twice,x,n,z],['hyp',half]))
const inner=convert(s(n),twice,s(add(0,n)),add(n,n),plusLt(0,n,n,n,'hyp',refl(n)))
lemma('nat_two_le_central_binom',[n],[lt(0,n)],all(x,imp(Z(n,x),le(2,x))),
  gen(x,intro(apply('choose_interior',[twice,n,x],['hyp',inner]))))

// Symmetric neighbors in an odd row coincide. Pascal's rule
// doubles either neighbor in the next even row.
const rightHalf=B(mid,s(n),y)
const leftHalf=reflect(mid,s(n),n,y,'ring')
const atNext=chooseRow(next,s(mid),inc(n),z,'ring')
const byPascal=stepChoose(mid,n,z,y,y,chooseCol(s(mid),inc(n),s(n),z,'ring',atNext),leftHalf)
lemma('central_binom_double',[n,y,z],[rightHalf,Z(inc(n),z)],eq(z,mul(2,y)),
  via(add(y,y),byPascal,'ring'))
const twiceNext=apply('central_binom_double',[n,y,z])
const shifted=raise(twice,n,x,y)
const product=mul(mul(2,inc(twice)),x)
const difference=via(mul(inc(n),mul(2,y)),rw(z,mul(2,y),twiceNext),mul(2,mul(y,s(n))),'ring',
  mul(2,mul(mid,x)),congr(j,mul(2,j),mul(y,s(n)),mul(mid,x),sym(shifted)),'ring')
lemma('nat_succ_mul_central_binom_succ',[n,z,x],[Z(inc(n),z),Z(n,x)],eq(mul(inc(n),z),product),
  readChoose(mid,s(n),y,difference))
lemma('nat_two_dvd_central_binom_succ',[n,z],[Z(inc(n),z)],dvd(2,z),
  readChoose(mid,s(n),y,witness(y,sym(twiceNext))))
const predecessor=chooseRow(twice,mul(2,inc(r)),n,x,rw(n,s(r),'hyp'))
lemma('nat_two_dvd_central_binom_of_one_le',[n],[lt(0,n)],all(x,imp(Z(n,x),dvd(2,x))),
  gen(x,intro(obtain(r,eq(n,s(r)),posPred(n),
    apply('nat_two_dvd_central_binom_succ',[r,x],[chooseCol(mul(2,inc(r)),n,inc(r),x,
      via(s(r),'hyp','ring'),predecessor)])))))

// (n+1) divides n times the central term, and it divides (n+1)
// times that term. Subtract the first multiple by cancellation.
const col=columnStep(twice,n,x,y,n,'hyp','hyp',exactSub(twice,n,n))
const part=witness(y,via(mul(y,s(n)),'ring',col))
lemma('nat_succ_dvd_central_binom',[n,x],[Z(n,x)],dvd(inc(n),x),
  readChoose(twice,s(n),y,apply('dvd_remove_left',[inc(n),mul(x,n),x],[part,witness(x)])))
