// Independent PNat prime/capped arithmetic PA evidence.
import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,le,lt,neg,imp,and,ex,lemma,apply,use,request,both,intro,mp,left,right,via,sym,congr,obtain,witness,have,cases} from '../../tools/calculus.mjs'
import {iff,pos,addCan,forward} from '../../tools/divisibility.mjs'
import {refl,fromEq,trans,succLe,unsucc,posSucc,ne,conflict,eqLE,weaken,opposite,notLe,convert,plus,prev,change} from '../../tools/order.mjs'
import {sub} from '../../tools/graphs.mjs'
import {divides as D} from '../../tools/sequence.mjs'
import {subEq} from '../../tools/truncated.mjs'
import {arithmeticFor} from '../../tools/natural.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {mkdirSync,readFileSync,writeFileSync,existsSync} from 'node:fs'
import {join,dirname} from 'node:path'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
const [a,b,q,r,d,z,t]=vars('a b quotient remainder diff result temp')
const rows=['nat_prime_one_lt','nat_prime_two','nat_prime_three','nat_prime_five','nat_dvd_prime','nat_prime_ne_one','nat_not_prime_one','nat_prime_not_dvd_one']
function L(id,xs,hs,goal,proof){lemma(id,xs,hs,goal,proof);rows.push(id)}
const cap=(a,z)=>and(imp(eq(a,0),eq(z,1)),imp(lt(0,a),eq(z,a)))
L('pnat_cap_spec',[a,z],[cap(a,z)],and(imp(eq(a,0),eq(z,1)),imp(neg(eq(a,0)),eq(z,a))),
  both(left(imp(lt(0,a),eq(z,a))),intro(mp(lt(0,a),right(imp(eq(a,0),eq(z,1))),pos(a)))))
const PS=(a,b,z)=>and(imp(lt(b,a),eq(add(b,z),a)),imp(le(a,b),eq(z,1)))
const psEq=(a,b,z,h='hyp',p='hyp')=>mp(lt(b,a),left(imp(le(a,b),eq(z,1)),p),h)
const psLE=(a,b,z,h='hyp',p='hyp')=>mp(le(a,b),right(imp(lt(b,a),eq(add(b,z),a)),p),h)
L('pnat_sub_coe',[a,b,d,z],[sub(a,b,d),PS(a,b,z)],and(imp(lt(b,a),eq(z,d)),imp(le(a,b),eq(z,1))),
  both(intro(addCan(z,d,b,via(a,psEq(a,b,z),sym(subEq(a,b,d,weaken(b,a,'hyp')))))),right(imp(lt(b,a),eq(add(b,z),a)))))
L('pnat_sub_le',[a,b,z],[lt(0,a),PS(a,b,z)],le(z,a),
 cases(le(z,a),le(a,b),change(t=>le(t,a),1,z,sym(psLE(a,b,z)),'hyp'),witness(b,via(add(b,z),use('add_comm',z,b),psEq(a,b,z,notLe(a,b))))))
const oneLtB=trans(s(1),s(a),b,succLe(1,a,'hyp'),'hyp')
L('pnat_le_sub_one_of_lt',[a,b,z],[lt(0,a),lt(a,b),PS(b,1,z)],le(a,z),
 unsucc(a,z,trans(s(a),b,s(z),'hyp',fromEq(b,s(z),via(add(1,z),sym(psEq(b,1,z,oneLtB)),'ring')))))
L('pnat_add_sub_of_lt',[a,b,z],[lt(a,b),PS(b,a,z)],eq(add(a,z),b),psEq(b,a,z))
L('pnat_add_sub',[a,b,z],[lt(0,a),PS(add(a,b),b,z)],eq(z,a),
 addCan(z,a,b,via(add(a,b),psEq(add(a,b),b,z,convert(s(b),add(a,b),add(b,1),add(b,a),plus(b,b,1,a,refl(b),'hyp'))),use('add_comm',a,b))))
L('pnat_exists_prev',[a],[neg(eq(s(a),1))],ex(z,eq(s(a),s(s(z)))),
 obtain(z,eq(a,s(z)),prev(a,intro(mp(eq(s(a),1),'hyp',congr(t,s(t),a,0)))),witness(z,congr(t,s(t),a,s(z)))))
L('pnat_eq_one_of_lt_two',[a],[lt(s(a),2)],eq(s(a),1),eqLE(s(a),1,unsucc(s(a),1,'hyp'),posSucc(a)))
const PD=(a,b,q,r)=>and(lt(0,r),and(le(r,b),eq(add(mul(b,q),r),a)))
const pdPos=(a,b,q,r,p='hyp')=>left(and(le(r,b),eq(add(mul(b,q),r),a)),p)
const pdUpper=(a,b,q,r,p='hyp')=>left(eq(add(mul(b,q),r),a),right(lt(0,r),p))
const pdEq=(a,b,q,r,p='hyp')=>right(le(r,b),right(lt(0,r),p))
L('pnat_mod_add_div',[a,b,q,r],[PD(a,b,q,r)],eq(add(r,mul(b,q)),a),via(add(mul(b,q),r),'ring',pdEq(a,b,q,r)))
L('pnat_mod_le',[a,b,q,r],[PD(a,b,q,r)],and(le(r,a),le(r,b)),both(witness(mul(b,q),via(add(mul(b,q),r),'ring',pdEq(a,b,q,r))),pdUpper(a,b,q,r)))
const remDvd=apply('dvd_remove_left',[b,mul(b,q),r],[witness(q,'rfl'),change(t=>D(b,t),a,add(mul(b,q),r),sym(pdEq(a,b,q,r)),'hyp')])
const rNz=intro(mp(eq(0,r),ne(0,r,pdPos(a,b,q,r)),sym()))
L('pnat_dvd_iff_mod',[a,b,q,r],[PD(a,b,q,r)],iff(D(b,a),eq(r,b)),both(
 intro(eqLE(r,b,pdUpper(a,b,q,r),apply('dvd_le',[b,r],[remDvd,rNz]))),
 intro(witness(s(q),via(add(mul(b,q),b),'ring',add(mul(b,q),r),congr(t,add(mul(b,q),t),b,r,sym()),pdEq(a,b,q,r))))))
const rEq=forward(D(b,a),eq(r,b),apply('pnat_dvd_iff_mod',[a,b,q,r]))
L('pnat_mul_div_exact',[a,b,q,r],[PD(a,b,q,r),D(b,a)],eq(mul(b,s(q)),a),via(add(mul(b,q),b),'ring',add(mul(b,q),r),congr(t,add(mul(b,q),t),b,r,sym(rEq)),pdEq(a,b,q,r)))
const root=dirname(fileURLToPath(import.meta.url)),out=join(root,'receipts');mkdirSync(out,{recursive:true})
const selected=process.argv.slice(2),active=rows.filter(id=>!selected.length||selected.includes(id))
for(const id of active){const draft=request(id),task=[draft[0],draft[1],'?'],pin=join(root,'pins',id+'.json');mkdirSync(dirname(pin),{recursive:true});if(!existsSync(pin))writeFileSync(pin,JSON.stringify(task)+'\n',{flag:'wx'});else assert.deepEqual(JSON.parse(readFileSync(pin,'utf8')),task,'Immutable '+id);assert.ok(arithmeticFor(task[1]),id+' no arithmetic sidecar')}
const worker=prover([])
try{for(const id of active){if(existsSync(join(out,id,'evidence.json'))){console.log(id+' already verified');continue}const draft=request(id),task=JSON.parse(readFileSync(join(root,'pins',id+'.json'),'utf8')),result=await worker.verify(task,draft);if(!result.ok){console.error(id,JSON.stringify(result.trial));continue}assert.ok(result.kernel&&result.summary.standalone&&result.summary.theory==='pa'&&result.summary.arithmetic);const saved=saveResult(result,join(out,id));console.log(id+' verified '+saved.zeroAxiomDeclarations.length)}}finally{await worker.close()}