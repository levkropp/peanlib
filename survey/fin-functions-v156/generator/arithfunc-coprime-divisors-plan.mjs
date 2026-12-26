import '../../tools/proofs.mjs'
import {vars,mul,eq,neg,and,both,lemma,request,apply,use,pack,entries,via,sym,congr} from '../../tools/calculus.mjs'
import {coprime as C} from '../../tools/graphs.mjs'
import {divides as dvd} from '../../tools/sequence.mjs'
import {factorLeft,factorRight,cancelCoprime} from '../../tools/scaling.mjs'
import {change} from '../../tools/order.mjs'
import {commonOne,selfDvd,dvdZero} from '../../tools/euclid.mjs'
import {mulCancel} from '../../tools/mod-cancel.mjs'
import {flipC} from '../../tools/coprime.mjs'
import fs from 'node:fs'
const [m,n,x,y,z,w,t]=vars('dcM dcN dcX dcY dcZ dcW dcT')
// Complete injectivity: positive first factor, all four actual divisor hypotheses.
const cp=(a,b)=>apply('nat_coprime_of_dvd_right',[a,b,n],['hyp',apply('nat_coprime_of_dvd_left',[a,m,n])])
const xDz=cancelCoprime(x,z,w,change(v=>dvd(x,v),mul(x,y),mul(z,w),'hyp',factorLeft(x,y)),cp(x,w))
const zDx=cancelCoprime(z,x,y,change(v=>dvd(z,v),mul(z,w),mul(x,y),sym(),factorLeft(z,w)),cp(z,y))
const sameX=apply('dvd_antisymm',[x,z],[xDz,zDx])
const sameY=mulCancel(y,w,x,via(mul(x,y),'ring',mul(z,w),'hyp',mul(x,w),congr(t,mul(t,w),z,x,sym(sameX)),'ring'))
lemma('scope_divisor_cartesian_mul_injective',[m,n,x,y,z,w],[C(m,n),dvd(x,m),dvd(y,n),dvd(z,m),dvd(w,n),neg(eq(x,0)),eq(mul(x,y),mul(z,w))],and(eq(x,z),eq(y,w)),both(sameX,sameY))
lemma('scope_coprime_zero_left_unit',[n],[C(0,n)],eq(n,1),commonOne(0,n,n,dvdZero(n),selfDvd(n)))
lemma('scope_coprime_zero_right_unit',[n],[C(n,0)],eq(n,1),commonOne(n,0,n,selfDvd(n),dvdZero(n)))
lemma('scope_mul_one_components',[x,y],[eq(mul(x,y),1)],and(eq(x,1),eq(y,1)),both(apply('dvd_one',[x],[change(t=>dvd(x,t),mul(x,y),1,'hyp',factorLeft(x,y))]),apply('dvd_one',[y],[change(t=>dvd(y,t),mul(x,y),1,'hyp',factorRight(x,y))])))
const ids=['scope_divisor_cartesian_mul_injective','scope_coprime_zero_left_unit','scope_coprime_zero_right_unit','scope_mul_one_components'];lemma('scope_coprime_divisor_cartesian_and_mult_one_bundle',[],[],ids.map(n=>entries.get(n).formula).reduceRight((b,a)=>and(a,b)),pack(...ids.map(n=>use(n))))
const req=request('scope_coprime_divisor_cartesian_and_mult_one_bundle');fs.mkdirSync('.work/arithfunc-coprime-divisors-plan',{recursive:true});fs.writeFileSync('.work/arithfunc-coprime-divisors-plan/plan.json',JSON.stringify(req));console.log('proof bytes',JSON.stringify(req).length)
