// Gödel's β graph. Selecting array cell i means taking the remainder of
// code modulo 1+(i+1)c. Neither remainder nor division is a PA primitive.
import {vars,v,add,mul,s,eq,le,lt,neg,imp,and,all,ex,lemma,apply,use,mp,
  witness,obtain,intro,gen,induct,via,rw,sym,have,pack,left,right,cases,
  absurd,unpack} from './calculus.mjs'
import {zero,refl,trans,times,plus,plusLt,ltLe,fromEq,strict,eqLE,conflict,
  notLe,change,posSucc,opposite} from './order.mjs'

export const stride=(c,i)=>mul(s(i),c)
const divEq=(z,m,a,k)=>eq(add(mul(s(m),k),a),z)
const divisible=(z,m,a)=>{
  const k=v('k')
  return ex(k,divEq(z,m,a,k))
}
export const rem=(z,m,a)=>and(lt(a,s(m)),divisible(z,m,a))
export const at=(z,c,i,a)=>rem(z,stride(c,i),a)
export const readAt=(z,c,i)=>use('rp_rem_total',stride(c,i),z)
export const sameAt=(z,c,i,a,b,p,q)=>apply('rp_rem_unique',[z,stride(c,i),a,b],[p,q])

const [m,z,a,b,k,j,c,i]=vars('m z a b k j c i')
const M=s(m),K=mul(M,k),J=mul(M,j)
const next=ex(b,rem(s(z),m,b))
const carry=witness(0,pack(posSucc(m),witness(s(k),via(
  add(K,M),via(mul(M,s(k)),['add0',mul(M,s(k))],['mulS',M,k]),
  add(K,s(a)),rw(M,s(a),sym(),'rfl'),s(add(K,a)),['addS',K,a],['congrS','hyp']))))
const advance=witness(s(a),pack(strict(s(a),M),witness(k,via(
  s(add(K,a)),['addS',K,a],['congrS','hyp']))))
lemma('rp_rem_total',[m],[],all(z,ex(a,rem(z,m,a))),
  induct(z,witness(0,pack(posSucc(m),witness(0,via(mul(M,0),['add0',mul(M,0)],['mul0',M])))),
    obtain(a,rem(z,m,a),'hyp',
      have(lt(a,M),left(divisible(z,m,a)),
        obtain(k,divEq(z,m,a,k),right(lt(a,M)),cases(next,eq(s(a),M),carry,advance))))))
// If k < j then the largest remainder in block k precedes every value
// in block j, so two decompositions of the same number have equal quotients.
const shift=trans(add(K,M),mul(M,s(k)),J,fromEq(add(K,M),mul(M,s(k)),sym(['mulS',M,k])),
  times(M,M,s(k),j,refl(M)))
const before=ltLe(add(K,a),add(K,M),add(J,b),
  trans(s(add(K,a)),add(K,s(a)),add(K,M),fromEq(s(add(K,a)),add(K,s(a)),sym(['addS',K,a])),
    plus(K,K,s(a),M,refl(K))),
  trans(add(K,M),J,add(J,b),shift,witness(b,'rfl')))
lemma('rp_quot_le',[z,m,a,b,k,j],[lt(a,M),divEq(z,m,a,k),divEq(z,m,b,j)],le(j,k),
  ['dne',intro(have(lt(k,j),notLe(j,k),
    conflict(add(K,a),add(J,b),before,fromEq(add(J,b),add(K,a),via(z,'hyp',sym())))))])
const quotient=eqLE(k,j,apply('rp_quot_le',[z,m,b,a,j,k]),apply('rp_quot_le',[z,m,a,b,k,j]))
const remainder=mp(eq(add(K,a),add(K,b)),use('add_left_cancel',a,b,K),via(z,'hyp',
  add(J,b),sym(),rw(j,k,sym(quotient),'rfl')))
lemma('rp_rem_unique',[z,m,a,b],[rem(z,m,a),rem(z,m,b)],eq(a,b),
  unpack([lt(a,M),divisible(z,m,a)],'hyp',
    unpack([lt(b,M),divisible(z,m,b)],'hyp',
      obtain(k,divEq(z,m,a,k),'hyp',obtain(j,divEq(z,m,b,j),'hyp',remainder)))))
lemma('beta_entry',[z,c,i],[],ex(a,and(at(z,c,i,a),all(b,imp(at(z,c,i,b),eq(a,b))))),
  obtain(a,at(z,c,i,a),readAt(z,c,i),witness(a,pack('hyp',gen(b,intro(sameAt(z,c,i,a,b)))))))
