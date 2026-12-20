import {vars,s,mul,eq,lt,le,neg,impl,and,conj,all,exists,ex,gen,intro,intros,mp,pack,both,
  unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,have,invoke,absurd,cases} from './calculus.mjs'
import {refl,strict,ne,weaken,convert,change,timesLt} from './order.mjs'
import {coprime as C} from './graphs.mjs'
import {divides as dvd,either,prime as Pr} from './sequence.mjs'
import {pos,iff,factor,forward,reverse,dvdLE} from './divisibility.mjs'
import {commonOne,selfDvd} from './euclid.mjs'
import {factorLeft} from './scaling.mjs'
import {mulCancel} from './mod-cancel.mjs'
import {bound,nonunitDvd,nonunit,nonzero,reverseNe,primeNz} from './prime.mjs'

const [n,d,e,a,b]=vars('n d other a b')
const unit=x=>eq(x,1),proper=(n,d)=>[dvd(d,n),neg(unit(d)),neg(eq(d,n))]
export const factors=(n,d)=>[dvd(d,n),le(2,d),lt(d,n)]
const bad=(n,d)=>ex(d,conj(...proper(n,d))),small=(n,d)=>ex(d,conj(...factors(n,d)))
lemma('divisor_nonzero',[d,n],[dvd(d,n),neg(eq(n,0))],neg(eq(d,0)),
  intro(mp(eq(n,0),'hyp',apply('dvd_zero_left',[n],[change(k=>dvd(k,n),d,0,'hyp','hyp')]))))
export const divisorNZ=(d,n,h,e)=>apply('divisor_nonzero',[d,n],[h,e])
export const nz2=(n,h)=>nonzero(n,weaken(1,n,h))
export const atLeastTwo=(d,h,e)=>strict(1,d,pos(d,h),reverseNe(d,1,e))
lemma('nat_not_prime_of_dvd_of_ne',[d,n],proper(n,d),neg(Pr(n)),
  intro(mp(eq(d,n),'hyp',nonunitDvd(n,d))))
lemma('nat_not_prime_of_dvd_of_lt',[d,n],factors(n,d),neg(Pr(n)),
  apply('nat_not_prime_of_dvd_of_ne',[d,n],['hyp',nonunit(d),ne(d,n)]))
// Failure of the universal divisor property yields a concrete proper divisor
// in the classical object calculus, with both weak and strict presentations.
const complete=gen(d,intros(2,['dne',intro(mp(bad(n,e),'hyp',witness(d,pack('hyp','hyp','hyp'))))]))
lemma('nat_exists_dvd_of_not_prime',[n],[le(2,n),neg(Pr(n))],bad(n,d),
  ['dne',intro(mp(Pr(n),'hyp',both('hyp',complete)))])
export const withDivisor=(n,d,body,h,e)=>obtain(d,conj(...factors(n,d)),
  apply('nat_exists_dvd_of_not_prime2',[n],[h,e]),unpack(factors(n,d),'hyp',body))
const bounds=witness(d,pack('hyp',atLeastTwo(d,divisorNZ(d,n,'hyp',nz2(n))),
  strict(d,n,dvdLE(d,n,'hyp',nz2(n)),'hyp')))
lemma('nat_exists_dvd_of_not_prime2',[n],[le(2,n),neg(Pr(n))],small(n,d),
  obtain(d,conj(...proper(n,d)),apply('nat_exists_dvd_of_not_prime',[n]),unpack(proper(n,d),'hyp',bounds)))
for(const [tag,hs,existsD,suffix] of [['ne',proper(n,d),bad(n,d),''],['lt',factors(n,d),small(n,d),'2']]){
  lemma('nat_not_prime_iff_exists_dvd_'+tag,[n],[le(2,n)],iff(neg(Pr(n)),existsD),
    both(intro(apply('nat_exists_dvd_of_not_prime'+suffix,[n])),
      intro(obtain(d,conj(...hs),'hyp',unpack(hs,'hyp',apply('nat_not_prime_of_dvd_of_'+tag,[d,n]))))))
}

const test=all(d,impl(lt(d,n),dvd(d,n),unit(d)))
const properIsUnit=['dne',intro(mp(eq(d,n),ne(d,n),nonunitDvd(n,d)))]
const toPrime=criterion=>both(intro(both(bound(n),criterion[0])),
  intro(unpack([le(2,n),criterion[1]],'hyp',
    ['dne',intro(withDivisor(n,d,criterion[2]))])))
lemma('nat_prime_def_lt',[n],[],iff(Pr(n),and(le(2,n),test)),
  toPrime([gen(d,intros(2,properIsUnit)),test,
    mp(unit(d),nonunit(d),invoke([e],[lt(e,n),dvd(e,n)],unit(e),[d]))]))
const test2=all(d,impl(le(2,d),lt(d,n),neg(dvd(d,n))))
lemma('nat_prime_def_lt_prime',[n],[],iff(Pr(n),and(le(2,n),test2)),
  toPrime([gen(d,intros(3,mp(Pr(n),apply('nat_not_prime_of_dvd_of_lt',[d,n])))),test2,
    invoke([e],[le(2,e),lt(e,n),dvd(e,n)],'bot',[d])]))
const smallCoprime=all(d,impl(lt(d,n),neg(eq(d,0)),C(n,d)))
const forD=invoke([e],[lt(e,n),neg(eq(e,0))],C(n,e),[d],['hyp',nz2(d)])
lemma('nat_prime_of_coprime',[n],[lt(1,n),smallCoprime],Pr(n),
  ['dne',intro(withDivisor(n,d,mp(unit(d),nonunit(d),commonOne(n,d,d,'hyp',selfDvd(d),forD))))])

// The quotient is smaller as well. Positivity of the product is needed
// to exclude the zero quotient before multiplying a strict inequality.
const product=mul(d,e),pair=[lt(d,n),lt(e,n),eq(product,n)]
const split=exists([d,e],conj(...pair))
const eNz=divisorNZ(e,n,witness(d,via(product,'ring','hyp')),nz2(n))
const eLt=convert(s(e),n,s(mul(1,e)),product,timesLt(1,d,e,e,'hyp',pos(e,eNz),refl(e)),'ring','hyp')
const composite=withDivisor(n,d,factor(d,n,e,witnesses([d,e],pack('hyp',eLt,'hyp'))))
const deDvd=witness(e,'hyp')
const dOne=['dne',intro(mp(eq(d,n),ne(d,n),nonunitDvd(n,d,'hyp',deDvd)))]
const smallerImpossible=mp(eq(e,n),ne(e,n),via(product,sym(rw(d,1,dOne)),'hyp'))
lemma('nat_not_prime_iff_exists_mul_eq',[n],[le(2,n)],iff(neg(Pr(n)),split),
  both(intro(composite),intro(obtainAll([d,e],conj(...pair),'hyp',unpack(pair,'hyp',intro(smallerImpossible))))))
const view=apply('nat_not_prime_iff_exists_mul_eq',[n])
lemma('nat_prime_iff_not_exists_mul_eq',[n],[],iff(Pr(n),and(le(2,n),neg(split))),
  both(intro(both(bound(n),intro(mp(Pr(n),
    reverse(neg(Pr(n)),split,apply('nat_not_prime_iff_exists_mul_eq',[n],[bound(n)])))))),
    intro(unpack([le(2,n),neg(split)],'hyp',
      ['dne',intro(mp(split,'hyp',forward(neg(Pr(n)),split,view)))]))))

const ab=mul(a,b),ha=and(Pr(a),unit(b)),hb=and(Pr(b),unit(a))
const aWhole=nonunitDvd(ab,a,'hyp',factorLeft(a,b))
const aNZ=divisorNZ(a,ab,factorLeft(a,b),primeNz(ab))
const bUnit=mulCancel(b,1,a,via(ab,'ring',a,sym(aWhole),'ring'),aNZ)
lemma('nat_not_prime_mul',[a,b],[neg(unit(a)),neg(unit(b))],neg(Pr(ab)),intro(mp(unit(b),'hyp',bUnit)))
lemma('nat_not_prime_of_mul_eq',[a,b,n],[eq(ab,n),neg(unit(a)),neg(unit(b))],neg(Pr(n)),
  change(k=>neg(Pr(k)),ab,n,'hyp',apply('nat_not_prime_mul',[a,b])))
const whenUnit=(x,y)=>change(Pr,ab,x,rw(y,1,'hyp'),'hyp')
const productPrime=cases(hb,unit(a),both(whenUnit(b,a),'hyp'),
  absurd(mp(ha,'hyp',have(unit(b),bUnit,both(whenUnit(a,b),'hyp')))))
const oneIsPrime=cases(Pr(ab),ha,unpack([Pr(a),unit(b)],'hyp',
  change(Pr,a,ab,sym(rw(b,1,'hyp')),'hyp')),unpack([Pr(b),unit(a)],mp(neg(ha),'hyp'),
  change(Pr,b,ab,sym(rw(a,1,'hyp')),'hyp')))
lemma('nat_prime_mul_iff',[a,b],[],iff(Pr(ab),either(ha,hb)),both(intros(2,productPrime),intro(oneIsPrime)))
