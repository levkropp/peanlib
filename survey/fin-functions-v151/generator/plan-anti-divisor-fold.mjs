import '../../../tools/proofs.mjs'
import {entries,vars,mul,eq,lt,le,neg,and,conj,pack,lemma,request,use,apply,mp,intro,both,witness,via,sym,congr} from '../../../tools/calculus.mjs'
import {divides as dvd} from '../../../tools/sequence.mjs'
import {quotient as Q} from '../../../tools/graphs.mjs'
import {iff,pos,dvdLE} from '../../../tools/divisibility.mjs'
import {change,timesLt,notLt} from '../../../tools/order.mjs'
import {mulCancel} from '../../../tools/mod-cancel.mjs'
import fs from 'node:fs'
const [n,a,b,q,t,x,y,z]=vars('antiN antiA antiB antiQ antiT antiX antiY antiZ')
const prod=(a,q)=>apply('mul_quotient_of_dvd',[a,n,q])
const qNz=(a,q)=>intro(mp(eq(n,0),'hyp',via(mul(a,q),sym(prod(a,q)),mul(a,0),congr(z,mul(a,z),q,0),'ring')))
const qDvd=(a,q)=>witness(a,via(mul(a,q),'ring',prod(a,q)))
lemma('scope_divisor_quot_product_iff',[n,a,q],[Q(n,a,q)],iff(dvd(a,n),eq(mul(a,q),n)),
  both(intro(prod(a,q)),intro(witness(q,'hyp'))))
const tProd=apply('mul_quotient_of_dvd',[q,n,t],[qDvd(a,q),'hyp'])
const inverse=mulCancel(t,a,q,via(mul(q,t),'ring',n,tProd,sym(prod(a,q))),qNz(a,q))
lemma('scope_divisor_quot_involution',[n,a,q,t],[neg(eq(n,0)),dvd(a,n),Q(n,a,q),Q(n,q,t)],
  conj(lt(0,q),dvd(q,n),le(q,n),eq(t,a)),
  pack(pos(q,qNz(a,q)),qDvd(a,q),dvdLE(q,n,qDvd(a,q),'hyp'),inverse))
const less=timesLt(a,b,x,y,'hyp',pos(x,qNz(a,x)),notLt(y,x,'hyp'))
const bad=change(z=>lt(z,n),mul(a,x),n,prod(a,x),change(z=>lt(mul(a,x),z),mul(b,y),n,prod(b,y),less))
lemma('scope_divisor_quot_strict_reverse',[n,a,b,x,y],[neg(eq(n,0)),lt(a,b),dvd(a,n),dvd(b,n),Q(n,a,x),Q(n,b,y)],lt(y,x),
  ['dne',intro(mp(lt(n,n),use('lt_irrefl',n),bad))])
const ids=['scope_divisor_quot_product_iff','scope_divisor_quot_involution','scope_divisor_quot_strict_reverse']
lemma('scope_divisor_antidiag_fold_bundle',[],[],ids.map(n=>entries.get(n).formula).reduceRight((b,a)=>and(a,b)),pack(...ids.map(n=>use(n))))
const req=request('scope_divisor_antidiag_fold_bundle')
fs.mkdirSync('.work/anti-divisor-fold-build',{recursive:true});fs.writeFileSync('.work/anti-divisor-fold-build/plan.json',JSON.stringify(req))
console.log('proof bytes',JSON.stringify(req).length)

