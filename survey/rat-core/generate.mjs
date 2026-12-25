import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,le,lt,neg,imp,and,ex,lemma,apply,use,request,both,intro,mp,left,right,via,sym,congr,obtain,witness,have,cases,absurd} from '../../tools/calculus.mjs'
import {refl,zero,ltLe,weaken,ne,posSucc,trans,change,notLe,notLt,opposite,fromEq,eqLE,leLt,timesLt,strict} from '../../tools/order.mjs'
import {coprime as C} from '../../tools/graphs.mjs'
import {divides as D} from '../../tools/sequence.mjs'
import {pos,iff,addCan,forward,reverse} from '../../tools/divisibility.mjs'
import {commonOne,selfDvd,dvdZero} from '../../tools/euclid.mjs'
import {arithmeticFor} from '../../tools/natural.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {mkdirSync,readFileSync,writeFileSync,existsSync} from 'node:fs'
import {join,dirname} from 'node:path'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
const [a,b,d,e,r,x,u]=vars('a b denominator second_den output x rewrite')
const rows=[]
function L(id,xs,hs,goal,proof){lemma(id,xs,hs,goal,proof);rows.push(id)}
L('rat_den_positive',[d],[neg(eq(d,0))],lt(0,d),pos(d))
L('rat_den_nezero',[d],[lt(0,d)],neg(eq(d,0)),intro(mp(eq(0,d),ne(0,d),sym())))
L('rat_zero_den',[d],[C(0,d)],eq(d,1),commonOne(0,d,d,dvdZero(d),selfDvd(d)))
const rel=(a,d,r)=>and(imp(eq(a,0),eq(r,d)),imp(neg(eq(a,0)),eq(r,a)))
L('rat_inverse_den',[a,d,r],[C(a,d),rel(a,d,r)],and(imp(eq(a,0),eq(r,1)),imp(neg(eq(a,0)),eq(r,a))),
  both(intro(via(d,mp(eq(a,0),left(imp(neg(eq(a,0)),eq(r,a))),'hyp'),apply('rat_zero_den',[d],[change(t=>C(t,d),a,0,'hyp','hyp')]))),right(imp(eq(a,0),eq(r,d)))))
L('rat_inv_den_nonzero',[a,d,r],[rel(a,d,r),neg(eq(a,0))],eq(r,a),mp(neg(eq(a,0)),right(imp(eq(a,0),eq(r,d))),'hyp'))
const fields=and(eq(a,b),eq(d,e)),cross=eq(mul(a,e),mul(b,d))
const de=apply('dvd_antisymm',[d,e],[apply('coprime_fraction_dvd',[d,a,b,e],[apply('coprime_symm',[a,d]),via(mul(b,d),'ring',sym())]),apply('coprime_fraction_dvd',[e,b,a,d],[apply('coprime_symm',[b,e]),via(mul(a,e),'ring','hyp')])])
const ade=via(mul(a,e),congr(u,mul(a,u),d,e,de),'hyp')
const ca=intro(mp(eq(mul(a,d),mul(b,d)),ne(mul(a,d),mul(b,d),timesLt(a,b,d,d,'hyp','hyp',refl(d))),ade))
const cb=intro(mp(eq(mul(b,d),mul(a,d)),ne(mul(b,d),mul(a,d),timesLt(b,a,d,d,'hyp','hyp',refl(d))),sym(ade)))
L('rat_cross_unique',[a,b,d,e],[C(a,d),C(b,e),lt(0,d),lt(0,e),cross],fields,both(eqLE(a,b,notLt(b,a,cb),notLt(a,b,ca)),de))
L('rat_cross_of_fields',[a,b,d,e],[fields],cross,via(mul(b,e),congr(u,mul(u,e),a,b,left(eq(d,e))),congr(u,mul(b,u),e,d,sym(right(eq(a,b))))))
L('rat_nat_eq_iff',[a,b],[],iff(eq(a,b),eq(b,a)),both(intro(sym()),intro(sym())))
L('rat_num_abs_zero',[a,b],[eq(add(a,b),0)],and(eq(a,0),eq(b,0)),both(eqLE(a,0,witness(b),zero(a)),eqLE(b,0,witness(a,via(add(a,b),'ring','hyp')),zero(b))))
const root=dirname(fileURLToPath(import.meta.url)),out=join(root,'receipts');mkdirSync(out,{recursive:true})
const selected=process.argv.slice(2),active=rows.filter(id=>!selected.length||selected.includes(id))
for(const id of active){const draft=request(id),task=[draft[0],draft[1],'?'],pin=join(root,'pins',id+'.json');mkdirSync(dirname(pin),{recursive:true});if(!existsSync(pin))writeFileSync(pin,JSON.stringify(task)+'\n',{flag:'wx'});else assert.deepEqual(JSON.parse(readFileSync(pin,'utf8')),task,'Immutable '+id);assert.ok(arithmeticFor(task[1]),id+' no arithmetic sidecar')}
const worker=prover([])
try{for(const id of active){if(existsSync(join(out,id,'evidence.json'))){console.log(id+' already verified');continue}const draft=request(id),task=JSON.parse(readFileSync(join(root,'pins',id+'.json'),'utf8')),result=await worker.verify(task,draft);if(!result.ok){console.error(id,JSON.stringify(result.trial.issues?.map(i=>({path:i.path,reason:i.reason,goal:i.goal,claim:i.claim}))));continue}assert.ok(result.kernel&&result.summary.standalone&&result.summary.theory==='pa'&&result.summary.arithmetic);const saved=saveResult(result,join(out,id));console.log(id+' verified '+saved.zeroAxiomDeclarations.length)}}finally{await worker.close()}