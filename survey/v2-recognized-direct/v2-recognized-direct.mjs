import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,le,lt,neg,imp,and,all,intro,gen,both,lemma,request,apply,use,mp,v,witness,sym} from '../../tools/calculus.mjs'
import {coprime as C,odd as O,descFactorial as D} from '../../tools/graphs.mjs'
import {divides as dvd,either,prime as Pr} from '../../tools/sequence.mjs'
import {iff,forward,pos} from '../../tools/divisibility.mjs'
import {change,conflict,strict} from '../../tools/order.mjs'
import {json,here,line,sha} from '../../tools/environment.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {translation} from '../../survey/translate.mjs'
import {readFileSync} from 'node:fs'
import assert from 'node:assert/strict'
const [a,b,p,z]=vars('a b prime result')
const specs=[]
const addGoal=(name,xs,hs,goal,proof)=>{
 const id='v2_'+name.toLowerCase().replaceAll('.','_').replaceAll("'",'_prime')
 lemma(id,xs,hs,goal,proof);specs.push([name,id])
}
addGoal('Nat.Coprime.odd_of_left',[a],[C(2,a)],O(a),forward(C(2,a),O(a),use('nat_coprime_two_left',a)))
addGoal('Nat.Coprime.odd_of_right',[a],[C(a,2)],O(a),forward(C(a,2),O(a),use('nat_coprime_two_right',a)))
addGoal('Nat.Prime.dvd_or_dvd',[p,a,b],[Pr(p),dvd(p,mul(a,b))],either(dvd(p,a),dvd(p,b)),forward(dvd(p,mul(a,b)),either(dvd(p,a),dvd(p,b)),apply('nat_prime_dvd_mul',[p,a,b])))
addGoal('Nat.descFactorial_of_lt',[a,b],[lt(a,b)],all(z,imp(D(a,b,z),eq(z,0))),gen(z,intro(apply('desc_factorial_empty',[a,b,z]))))
const eqNext=eq(a,s(b)), less=le(a,b)
addGoal('Nat.of_le_succ',[a,b],[le(a,s(b))],either(less,eqNext),intro(['dne',intro(mp(less,'hyp',mp(neg(eqNext),forward(le(a,s(b)),either(eqNext,less),use('nat_le_succ_iff_eq_or_le',a,b)),'hyp')))]))
const x=eq(a,0),y=eq(a,1), L=le(2,a)
addGoal('Nat.two_le_iff',[a],[],iff(L,and(neg(x),neg(y))),both(
 intro(both(intro(conflict(0,2,witness(1),change(t=>le(2,t),a,0,'hyp','hyp'))),intro(conflict(1,2,witness(0),change(t=>le(2,t),a,1,'hyp','hyp'))))),
 intro(strict(1,a,pos(a),intro(mp(y,'hyp',sym()))))))
const index=json('.work/latest-public-v2/targets.json')
const data=readFileSync(here('.work/latest-public-v2/Data.js'),'utf8')
const rows=JSON.parse('['+data.slice('globalThis.PeanlibIndex.add('.length,-2)+']')[1]
const targets=new Map(rows.flatMap(([path,blob,imports,decls])=>decls.map(d=>[d[0],d])))
const worker=prover([])
let bad=0
try{
 for(const [name,id] of specs){
  if(process.argv.length>2&&!process.argv.slice(2).includes(name))continue
  const req=request(id), task=[req[0],req[1],'?']
  try{
   assert.deepEqual(task,translation(targets.get(name)[3]).task,'registered task mismatch')
   assert.equal(sha(line(task)),index.find(x=>x[0]===name)[1])
   const r=await worker.verify(task,req)
   if(!r.ok||!r.kernel){console.log(name,'FAILED',JSON.stringify(r.trial?.issues?.slice(0,1)));bad++;continue}
   saveResult(r,here('.work/int-prime-reuse/v2-direct/'+id))
   console.log(name,'OK')
  }catch(e){console.log(name,'ERROR',e.message);bad++}
 }
}finally{await worker.close()}
process.exitCode=bad?1:0
