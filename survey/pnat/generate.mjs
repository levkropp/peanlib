// PA certificates for the full representation of PNat as natural successors.
// Assertions about Mathlib source types are separate Lean audits.
import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,le,lt,neg,lemma,apply,use,request,both,intro,mp,via,sym,witness,congr,ex,obtain,have} from '../../tools/calculus.mjs'
import {iff,addCan,pos} from '../../tools/divisibility.mjs'
import {refl,fromEq,trans,succLe,unsucc,posSucc,ne,conflict,eqLE,prev,change} from '../../tools/order.mjs'
import {divides as dvd} from '../../tools/sequence.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {mkdirSync,readFileSync,writeFileSync,existsSync} from 'node:fs'
import {join,resolve,dirname} from 'node:path'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
const [a,b,z]=vars('a b witness')
const rows=[]
function L(name,xs,hs,goal,proof){ const id='pnat_'+name;lemma(id,xs,hs,goal,proof);rows.push(id) }
L('pos_succ',[a],[],lt(0,s(a)),posSucc(a))
L('ne_zero',[a],[],neg(eq(s(a),0)),intro(mp(eq(0,s(a)),ne(0,s(a),posSucc(a)),sym())))
L('one_le',[a],[],le(1,s(a)),posSucc(a))
L('not_lt_one',[a],[],neg(lt(s(a),1)),intro(conflict(s(a),1,'hyp',posSucc(a))))
L('succ_inj',[a,b],[],iff(eq(s(a),s(b)),eq(a,b)),both(intro(addCan(a,b,1,via(s(a),'ring',s(b),'hyp','ring'))),intro(congr(z,s(z),a,b))))
L('succ_le_iff',[a,b],[],iff(le(s(a),s(b)),le(a,b)),both(intro(unsucc(a,b,'hyp')),intro(succLe(a,b,'hyp'))))
L('succ_lt_iff',[a,b],[],iff(lt(s(a),s(b)),lt(a,b)),both(intro(unsucc(s(a),b,'hyp')),intro(succLe(s(a),b,'hyp'))))
L('left_pred_add_one',[a],[],eq(add(1,a),s(a)),'ring')
L('right_pred_add_one',[a],[],eq(add(a,1),s(a)),'ring')
L('lt_add_left',[a,b],[],lt(s(a),add(s(b),s(a))),witness(b,'ring'))
L('lt_add_right',[a,b],[],lt(s(a),add(s(a),s(b))),witness(b,'ring'))
L('lt_succ_self',[a],[],lt(s(a),s(s(a))),witness(0,'ring'))
L('le_one_iff',[a],[],iff(le(s(a),1),eq(s(a),1)),both(intro(eqLE(s(a),1,'hyp',posSucc(a))),intro(fromEq(s(a),1,'hyp'))))
L('one_lt_of_lt',[a,b],[lt(s(a),s(b))],lt(1,s(b)),trans(s(1),s(s(a)),s(b),succLe(1,s(a),posSucc(a)),'hyp'))
L('lt_add_one_iff',[a,b],[],iff(lt(s(a),s(s(b))),le(s(a),s(b))),both(intro(unsucc(s(a),s(b),'hyp')),intro(succLe(s(a),s(b),'hyp'))))
L('add_one_le_iff',[a,b],[],iff(le(s(s(a)),s(b)),lt(s(a),s(b))),both(intro('hyp'),intro('hyp')))
const [c,t]=vars('factor temp')
const positiveDvd=(a,b)=>ex(z,eq(mul(s(a),s(z)),s(b)))
const snz=x=>intro(mp(eq(0,s(x)),ne(0,s(x),posSucc(x)),sym()))
const factorPos=have(neg(eq(c,0)),intro(mp(eq(0,s(b)),ne(0,s(b),posSucc(b)),
  via(mul(s(a),0),sym(use('mul_zero',s(a))),mul(s(a),c),congr(t,mul(s(a),t),0,c,sym()),'hyp'))),
  obtain(t,eq(c,s(t)),prev(c),witness(t,via(mul(s(a),c),congr(z,mul(s(a),z),s(t),c,sym()),'hyp'))))
L('dvd_iff',[a,b],[],iff(positiveDvd(a,b),dvd(s(a),s(b))),both(
  intro(obtain(c,eq(mul(s(a),s(c)),s(b)),'hyp',witness(s(c),'hyp'))),
  intro(obtain(c,eq(mul(s(a),c),s(b)),'hyp',factorPos))))
L('le_of_dvd',[a,b],[dvd(s(a),s(b))],le(s(a),s(b)),apply('dvd_le',[s(a),s(b)],['hyp',snz(b)]))
L('dvd_antisymm',[a,b],[dvd(s(a),s(b)),dvd(s(b),s(a))],eq(s(a),s(b)),apply('dvd_antisymm',[s(a),s(b)]))
L('dvd_one_iff',[a],[],iff(dvd(s(a),1),eq(s(a),1)),both(intro(apply('dvd_one',[s(a)])),intro(witness(1,via(s(a),use('mul_one',s(a)),'hyp')))))
L('pos_of_div_pos',[a,b],[dvd(a,s(b))],lt(0,a),pos(a,intro(mp(eq(0,s(b)),ne(0,s(b),posSucc(b)),sym(apply('dvd_zero_left',[s(b)],[change(t=>dvd(t,s(b)),a,0,'hyp','hyp')]))))))
const root=dirname(fileURLToPath(import.meta.url)), out=join(root,'receipts')
mkdirSync(out,{recursive:true})
const selected=process.argv.slice(2)
for(const id of rows){if(selected.length&&!selected.includes(id))continue;
  const draft=request(id), task=[draft[0],draft[1],'?'], pin=join(root,'pins',id+'.json');mkdirSync(dirname(pin),{recursive:true});
  if(!existsSync(pin))writeFileSync(pin,JSON.stringify(task)+'\n',{flag:'wx'});else assert.deepEqual(JSON.parse(readFileSync(pin,'utf8')),task,'Immutable target changed: '+id)
}
const worker=prover([])
try {for(const id of rows){if(selected.length&&!selected.includes(id))continue;
 if(existsSync(join(out,id,'evidence.json'))){console.log(id+' already checked');continue}
 const draft=request(id), task=JSON.parse(readFileSync(join(root,'pins',id+'.json'),'utf8'))
 const result=await worker.verify(task,draft)
 if(!result.ok){console.error(id,JSON.stringify(result.trial));continue}
 assert.ok(result.kernel&&result.summary.standalone&&result.summary.theory==='pa')
 assert.ok(result.summary.arithmetic,id+' arithmetic bridge unavailable')
 const saved=saveResult(result,join(out,id));console.log(id+' verified '+saved.zeroAxiomDeclarations.length)
}}finally{await worker.close()}
