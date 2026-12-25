import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,le,lt,neg,imp,and,ex,lemma,apply,use,request,both,intro,mp,left,right,via,sym,congr,obtain,witness,have,cases,absurd} from '../../tools/calculus.mjs'
import {refl,zero,ltLe,weaken,ne,posSucc,trans,change,notLe,notLt,opposite,fromEq,eqLE,leLt,timesLt,times,posMul,cancelMulLt,conflict} from '../../tools/order.mjs'
import {coprime as C} from '../../tools/graphs.mjs'
import {divides as D} from '../../tools/sequence.mjs'
import {pos,iff} from '../../tools/divisibility.mjs'
import {commonOne,selfDvd,dvdZero} from '../../tools/euclid.mjs'
import {arithmeticFor} from '../../tools/natural.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {mkdirSync,readFileSync,writeFileSync,existsSync} from 'node:fs'
import {join,dirname} from 'node:path'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
const [a,b,g,p,n,d,q,t]=vars('raw1 raw2 factor reduced1 reduced2 denominator common rewrite')
const rows=['coprime_iff_gcd_one']
function L(id,xs,hs,goal,proof){lemma(id,xs,hs,goal,proof);rows.push(id)}
const l=mul(p,g),r=mul(n,g)
const el=via(mul(g,p),'ring','hyp'),er=via(mul(g,n),'ring','hyp')
const transport=(rel,a,b,x,y,e1,e2,k='hyp')=>change(t=>rel(x,t),b,y,e2,change(t=>rel(t,b),a,x,e1,k))
const scaledLt=timesLt(p,n,g,g,'hyp','hyp',refl(g))
const hs=[lt(0,g),eq(mul(g,p),a),eq(mul(g,n),b)]
L('rat_signed_scale_lt',[a,b,g,p,n],hs,iff(lt(p,n),lt(a,b)),both(
  intro(transport(lt,l,r,a,b,el,er,scaledLt)),
  intro(cancelMulLt(p,n,g,transport(lt,a,b,l,r,sym(el),sym(er))))))
L('rat_signed_scale_le',[a,b,g,p,n],hs,iff(le(p,n),le(a,b)),both(
  intro(transport(le,l,r,a,b,el,er,times(p,n,g,g,'hyp',refl(g)))),
  intro(notLt(n,p,intro(conflict(b,a,transport(lt,r,l,b,a,er,el,timesLt(n,p,g,g,'hyp','hyp',refl(g))),'hyp'))))))
const zeroRev=via(mul(g,p),sym(),mul(g,0),congr(t,mul(g,t),p,0),'ring')
const zeroFwd=cases(eq(p,0),eq(p,0),'hyp',
  absurd(mp(eq(0,mul(g,p)),ne(0,mul(g,p),posMul(g,p,'hyp',pos(p))),sym(via(a,'hyp','hyp')))))
L('rat_signed_abs_zero',[a,g,p],[lt(0,g),eq(mul(g,p),a)],iff(eq(a,0),eq(p,0)),both(intro(zeroFwd),intro(zeroRev)))
L('rat_signed_canonical_zero',[a,g,p,d],[lt(0,g),eq(mul(g,p),a),C(p,d),eq(a,0)],and(eq(p,0),eq(d,1)),
  have(eq(p,0),mp(eq(a,0),left(imp(eq(p,0),eq(a,0)),apply('rat_signed_abs_zero',[a,g,p]))),both('hyp',commonOne(p,d,d,witness(0,via(0,'ring',sym())),selfDvd(d)))))
L('rat_signed_factor_dvd',[a,b,g,p,d],[eq(mul(g,p),a),eq(mul(g,d),b)],and(D(p,a),D(d,b)),both(witness(g,via(mul(g,p),'ring','hyp')),witness(g,via(mul(g,d),'ring','hyp'))))
const root=dirname(fileURLToPath(import.meta.url)),out=join(root,'receipts');mkdirSync(out,{recursive:true})
const selected=process.argv.slice(2),active=rows.filter(id=>!selected.length||selected.includes(id))
for(const id of active){const draft=request(id),task=[draft[0],draft[1],'?'],pin=join(root,'pins',id+'.json');mkdirSync(dirname(pin),{recursive:true});if(!existsSync(pin))writeFileSync(pin,JSON.stringify(task)+'\n',{flag:'wx'});else assert.deepEqual(JSON.parse(readFileSync(pin,'utf8')),task,'Immutable '+id);assert.ok(arithmeticFor(task[1]),id+' no arithmetic sidecar')}
const worker=prover([])
try{for(const id of active){if(existsSync(join(out,id,'evidence.json'))){console.log(id+' already verified');continue}const draft=request(id),task=JSON.parse(readFileSync(join(root,'pins',id+'.json'),'utf8')),result=await worker.verify(task,draft);if(!result.ok){console.error(id,JSON.stringify(result.trial.issues?.map(i=>({path:i.path,reason:i.reason,goal:i.goal,claim:i.claim}))));continue}assert.ok(result.kernel&&result.summary.standalone&&result.summary.theory==='pa'&&result.summary.arithmetic);const saved=saveResult(result,join(out,id));console.log(id+' verified '+saved.zeroAxiomDeclarations.length)}}finally{await worker.close()}