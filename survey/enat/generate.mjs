import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,le,lt,neg,imp,and,lemma,apply,use,request,both,intro,mp,left,right,sym,congr,have,via} from '../../tools/calculus.mjs'
import {iff,pos} from '../../tools/divisibility.mjs'
import {fromEq,refl,eqLE,unsucc,succLe,posSucc,ne,cancel,plus,cancelLt,plusLt,convert,change} from '../../tools/order.mjs'
import {arithmeticFor} from '../../tools/natural.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {mkdirSync,readFileSync,writeFileSync,existsSync} from 'node:fs'
import {join,dirname} from 'node:path'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
const [a,b,z,t,n]=vars('a b z t n')
const rows=[]
function L(id,xs,hs,g,d){lemma(id,xs,hs,g,d);rows.push(id)}
const nz=a=>neg(eq(a,0)), finite=a=>lt(0,a)
const nzS=x=>intro(mp(eq(0,s(x)),ne(0,s(x),posSucc(x)),sym()))
const nzFromPos=x=>intro(mp(eq(0,x),ne(0,x,'hyp'),sym()))
L('enat_cast_finite',[a],[],and(nz(s(a)),finite(s(a))),both(nzS(a),posSucc(a)))
L('enat_finite_code',[a],[],iff(nz(a),finite(a)),both(intro(pos(a)),intro(nzFromPos(a))))
L('enat_cast_injective',[a,b],[],iff(eq(s(a),s(b)),eq(a,b)),
  both(intro(eqLE(a,b,unsucc(a,b,fromEq(s(a),s(b),'hyp')),unsucc(b,a,fromEq(s(b),s(a),sym())))),intro(congr(t,s(t),a,b))))
L('enat_cast_le',[a,b],[],iff(le(s(a),s(b)),le(a,b)),both(intro(unsucc(a,b,'hyp')),intro(succLe(a,b,'hyp'))))
L('enat_cast_lt',[a,b],[],iff(lt(s(a),s(b)),lt(a,b)),both(intro(unsucc(s(a),b,'hyp')),intro(succLe(s(a),b,'hyp'))))
L('enat_add_finite',[a,b,z],[imp(eq(a,0),eq(z,0)),imp(eq(b,0),eq(z,0)),imp(and(nz(a),nz(b)),nz(z))],
  iff(nz(z),and(nz(a),nz(b))),
  both(intro(both(intro(mp(eq(z,0),'hyp',mp(eq(a,0),'hyp','hyp'))),intro(mp(eq(z,0),'hyp',mp(eq(b,0),'hyp','hyp'))))),
  intro(mp(and(nz(a),nz(b)),'hyp','hyp'))))
L('enat_succ_zero_value',[a],[],iff(eq(s(a),1),eq(a,0)),
  both(intro(mp(eq(s(a),s(0)),left(imp(eq(a,0),eq(s(a),s(0))),apply('enat_cast_injective',[a,0])),'hyp')),intro(congr(t,s(t),a,0))))
L('enat_tonat_reconstruct',[a,n],[imp(eq(a,0),eq(n,0)),imp(nz(a),eq(a,s(n)))],iff(eq(s(n),a),nz(a)),both(
  intro(intro(mp(eq(s(n),0),nzS(n),via(a,'hyp','hyp')))),intro(sym(mp(nz(a),'hyp','hyp')))))
L('enat_identity',[a],[],eq(a,a),'rfl')
L('enat_add_cast',[a,b],[],eq(s(add(a,b)),s(add(a,b))),'rfl')
L('enat_mul_cast',[a,b],[],eq(s(mul(a,b)),s(mul(a,b))),'rfl')
L('enat_succ_cast',[a],[],eq(s(s(a)),s(add(a,1))),'ring')
L('enat_sub_top_status',[a,b,z],[imp(and(eq(a,0),nz(b)),eq(z,0)),imp(nz(a),nz(z)),imp(eq(b,0),nz(z))],
  iff(eq(z,0),and(eq(a,0),nz(b))),
  both(intro(both(['dne',intro(mp(eq(z,0),mp(nz(a),'hyp','hyp'),'hyp'))],
      intro(mp(eq(z,0),mp(eq(b,0),'hyp','hyp'),'hyp')))),
    intro(mp(and(eq(a,0),nz(b)),'hyp','hyp'))))
L('enat_add_le_cancel_right',[a,b,z],[],iff(le(add(a,z),add(b,z)),le(a,b)),
  both(intro(cancel(a,b,z,'hyp')),intro(plus(a,b,z,z,'hyp',refl(z)))))
L('enat_add_lt_cancel_right',[a,b,z],[],iff(lt(add(a,z),add(b,z)),lt(a,b)),
  both(intro(cancelLt(a,b,z,'hyp')),intro(plusLt(a,b,z,z,'hyp',refl(z)))))
L('enat_add_le_cancel_left',[a,b,z],[],iff(le(add(z,a),add(z,b)),le(a,b)),
  both(intro(cancel(a,b,z,convert(add(a,z),add(b,z),add(z,a),add(z,b),'hyp',use('add_comm',a,z),use('add_comm',z,b)))),
    intro(plus(z,z,a,b,refl(z),'hyp'))))
L('enat_add_lt_cancel_left',[a,b,z],[],iff(lt(add(z,a),add(z,b)),lt(a,b)),
  both(intro(cancelLt(a,b,z,convert(s(add(a,z)),add(b,z),s(add(z,a)),add(z,b),'hyp',congr(t,s(t),add(a,z),add(z,a),use('add_comm',a,z)),use('add_comm',z,b)))),
    intro(change(t=>lt(t,add(z,b)),add(a,z),add(z,a),use('add_comm',a,z),
      change(t=>lt(add(a,z),t),add(b,z),add(z,b),use('add_comm',b,z),plusLt(a,b,z,z,'hyp',refl(z)))))))

const root=dirname(fileURLToPath(import.meta.url)),out=join(root,'receipts');mkdirSync(out,{recursive:true})
const selected=process.argv.slice(2),active=rows.filter(id=>!selected.length||selected.includes(id))
for(const id of active){const draft=request(id),task=[draft[0],draft[1],'?'],pin=join(root,'pins',id+'.json');mkdirSync(dirname(pin),{recursive:true});if(!existsSync(pin))writeFileSync(pin,JSON.stringify(task)+'\n',{flag:'wx'});else assert.deepEqual(JSON.parse(readFileSync(pin,'utf8')),task,'Immutable '+id);assert.ok(arithmeticFor(task[1]),id+' no arithmetic sidecar')}
const worker=prover([])
try{for(const id of active){if(existsSync(join(out,id,'evidence.json'))){console.log(id+' already verified');continue}const draft=request(id),task=JSON.parse(readFileSync(join(root,'pins',id+'.json'),'utf8')),result=await worker.verify(task,draft);if(!result.ok){console.error(id,JSON.stringify(result.trial));continue}assert.ok(result.kernel&&result.summary.standalone&&result.summary.theory==='pa'&&result.summary.arithmetic);const saved=saveResult(result,join(out,id));console.log(id+' verified '+saved.zeroAxiomDeclarations.length)}}finally{await worker.close()}

