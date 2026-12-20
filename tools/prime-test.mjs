import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,all,gen,intro,intros,mp,both,unpack,witness,
  via,sym,rw,lemma,apply,use,have,invoke,cases} from './calculus.mjs'
import {refl,fromEq,trans,times,opposite,conflict,strict,ne,leLt,eqLE,change,notLt} from './order.mjs'
import {sqrt} from './graphs.mjs'
import {divides as dvd,prime as Pr} from './sequence.mjs'
import {iff,factor,reverse,dvdLE} from './divisibility.mjs'
import {factorLeft} from './scaling.mjs'
import {bound,reverseNe} from './prime.mjs'
import {withDivisor,nz2,divisorNZ,atLeastTwo} from './prime-factors.mjs'
import {sq,readRoot,toRoot,fromRoot} from './sqrt.mjs'

// Trial division in PA. A proper factorization of n supplies a nonunit
// factor whose square is at most n. The total square-root graph turns
// that bound into exactly the search limit in the translated test.
const [n,d,e,k,r,t,u]=vars('n d e limit root candidate output')
const atMost=(d,n)=>all(u,imp(sqrt(n,u),le(d,u)))
const test=(n,d)=>all(d,impl(le(2,d),atMost(d,n),neg(dvd(d,n))))
const bounded=(n,k,d)=>all(d,impl(le(2,d),le(d,k),neg(dvd(d,n))))
const rootSmall=invoke([u],[sqrt(n,u)],lt(u,n),[r],[],apply('nat_sqrt_lt_self',[n],[bound(n)]))
const dSmall=invoke([u],[sqrt(n,u)],le(d,u),[r])
const sound=gen(d,intros(3,readRoot(n,r,mp(Pr(n),apply('nat_not_prime_of_dvd_of_lt',[d,n],
  ['hyp','hyp',leLt(d,r,n,dSmall,rootSmall)])))))
const reaches=(x,h)=>gen(r,intro(toRoot(x,n,r,h)))
const reject=(x,lo,hi,dvdProof)=>invoke([t],[le(2,t),atMost(t,n),dvd(t,n)],'bot',
  [x],[lo,reaches(x,hi),dvdProof])
const eDvd=witness(d,via(mul(d,e),'ring','hyp'))
const eNe=divisorNZ(e,n,eDvd,nz2(n))
const eUnit=intro(mp(eq(d,n),ne(d,n),via(mul(d,e),sym(rw(e,1,'hyp')),'hyp')))
const factorBound=cases('bot',le(d,e),
  reject(d,'hyp',trans(sq(d),mul(d,e),n,times(d,d,d,e,refl(d),'hyp'),fromEq(mul(d,e),n,'hyp')),'hyp'),
  reject(e,atLeastTwo(e,eNe,eUnit),
    trans(sq(e),mul(d,e),n,times(e,d,e,e,opposite(d,e),refl(e)),fromEq(mul(d,e),n,'hyp')),eDvd))
lemma('nat_prime_def_le_sqrt',[n],[],iff(Pr(n),and(le(2,n),test(n,d))),
  both(intro(both(bound(n),sound)),intro(unpack([le(2,n),test(n,d)],'hyp',
    ['dne',intro(withDivisor(n,d,factor(d,n,e,factorBound)))]))))
const limit=notLt(k,d,intro(readRoot(n,r,conflict(n,sq(s(k)),'hyp',
  fromRoot(s(k),n,r,trans(s(k),d,r,'hyp',dSmall))))))
lemma('prime_of_no_small_divisor',[n,k],[le(2,n),lt(n,sq(s(k))),bounded(n,k,d)],Pr(n),
  reverse(Pr(n),and(le(2,n),test(n,d)),use('nat_prime_def_le_sqrt',n),both('hyp',
    gen(d,intros(3,invoke([t],[le(2,t),le(t,k),dvd(t,n)],'bot',[d],['hyp',limit]))))))

// These small instances use explicit bounds and exclusions. All
// computations below produce ordinary witnesses and equality proofs.
const oddExclusion=n=>mp(dvd(2,n),
  change(t=>neg(dvd(2,t)),add(mul(2,(n-1)/2),1),n,'ring',use('nat_not_two_dvd_bit1',(n-1)/2)),
  change(t=>dvd(t,n),d,2,'hyp','hyp'))
const notThree=conflict(2,3,refl(3),dvdLE(3,2,apply('dvd_remove_left',[3,mul(3,3),2],[
  factorLeft(3,3),change(t=>dvd(3,t),11,add(mul(3,3),2),'ring',change(t=>dvd(t,11),d,3,'hyp','hyp'))]),
  ['nz',1]))
for(const [n,name,k] of [[2,'two',1],[3,'three',1],[5,'five',2],[7,'seven',2],[11,'eleven',3]]){
  const rejectD=k===1?conflict(1,d):
    k===2?have(eq(d,2),eqLE(d,2),oddExclusion(n)):
      cases('bot',eq(d,2),oddExclusion(n),
        have(eq(d,3),eqLE(d,3,'hyp',strict(2,d,'hyp',reverseNe(d,2))),notThree))
  lemma('nat_prime_'+name,[],[],Pr(n),apply('prime_of_no_small_divisor',[n,k],
    [witness(n-2),witness((k+1)*(k+1)-n-1),gen(d,intros(3,rejectD))]))
}
