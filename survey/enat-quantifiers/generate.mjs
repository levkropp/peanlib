import '../../tools/proofs.mjs'
import {vars,s,eq,le,lt,neg,imp,and,all,ex,lemma,use,request,both,intro,mp,left,right,sym,have,via,gen,obtain,witness,spec,absurd,cases,apply} from '../../tools/calculus.mjs'
import {iff,forward} from '../../tools/divisibility.mjs'
import {fromEq,refl,zero,unsucc,succLe,posSucc,ne,prev,conflict,change,trans,eqLE} from '../../tools/order.mjs'
import {arithmeticFor} from '../../tools/natural.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {mkdirSync,readFileSync,writeFileSync,existsSync} from 'node:fs'
import {join,dirname} from 'node:path'
import {fileURLToPath} from 'node:url'
import assert from 'node:assert/strict'
const [a,b,m,k,t]=vars('a b value bound replacement')
const rows=[]
function L(id,xs,hs,g,d){lemma(id,xs,hs,g,d);rows.push(id)}
const nz=a=>neg(eq(a,0))
const nzS=x=>intro(mp(eq(0,s(x)),ne(0,s(x),posSucc(x)),sym()))
L('enat_ne_top_exists',[a],[],iff(nz(a),ex(m,eq(s(m),a))),
  both(intro(obtain(m,eq(a,s(m)),prev(a),witness(m,sym()))),
    intro(obtain(m,eq(s(m),a),'hyp',intro(mp(eq(s(m),0),nzS(m),via(a,'hyp','hyp')))))))
L('enat_top_forall_ne',[a],[],iff(eq(a,0),all(m,neg(eq(s(m),a)))),
  both(intro(gen(m,intro(mp(eq(s(m),0),nzS(m),via(a,'hyp','hyp'))))),
    intro(['dne',intro(obtain(k,eq(a,s(k)),prev(a),mp(eq(s(k),a),spec(m,neg(eq(s(m),a)),k),sym())))])))
const P=(x,m)=>imp(nz(x),le(s(m),x)), Q=(x,m)=>imp(nz(x),lt(s(m),x))
L('enat_top_forall_ge',[a],[],iff(eq(a,0),all(m,P(a,m))),
  both(intro(gen(m,intro(absurd(mp(eq(a,0),'hyp','hyp'))))),
    intro(['dne',intro(mp(lt(a,a),use('lt_irrefl',a),mp(nz(a),spec(m,P(a,m),a),'hyp')))])))
L('enat_top_forall_gt',[a],[],iff(eq(a,0),all(m,Q(a,m))),
  both(intro(gen(m,intro(absurd(mp(eq(a,0),'hyp','hyp'))))),
    intro(['dne',intro(conflict(s(a),a,mp(nz(a),spec(m,Q(a,m),a),'hyp'),use('le_succ',a)))])))
L('enat_exists_nat_gt',[a],[nz(a)],ex(m,and(le(m,a),lt(a,s(m)))),witness(a,both(refl(a),refl(s(a)))))
const A=(a,k)=>and(nz(a),le(a,s(k)))
L('enat_le_cast_iff',[a,k],[],iff(A(a,k),ex(m,and(le(m,k),eq(s(m),a)))),
  both(intro(obtain(m,eq(a,s(m)),prev(a,left(le(a,s(k)))),
    witness(m,both(unsucc(m,k,change(t=>le(t,s(k)),a,s(m),'hyp',right(nz(a)))),sym())))),
    intro(obtain(m,and(le(m,k),eq(s(m),a)),'hyp',
      both(intro(mp(eq(s(m),0),nzS(m),via(a,right(le(m,k)),'hyp'))),
        trans(a,s(m),s(k),fromEq(a,s(m),sym(right(le(m,k)))),succLe(m,k,left(eq(s(m),a)))))))))
const R=(a,b)=>imp(nz(b),and(nz(a),le(a,b)))
const FL=(a,b)=>all(m,imp(P(a,m),P(b,m)))
const nzAUnder= intro(mp(lt(b,b),use('lt_irrefl',b),
    mp(nz(b),mp(P(a,b),spec(m,imp(P(a,m),P(b,m)),b),
        intro(absurd(mp(eq(a,0),'hyp','hyp')))),'hyp')))
L('enat_forall_cast_le',[a,b],[],iff(FL(a,b),R(a,b)),
  both(intro(intro(have(nz(a),nzAUnder,
    both('hyp',obtain(k,eq(a,s(k)),prev(a),
      change(t=>le(t,b),s(k),a,sym(),
        mp(nz(b),mp(P(a,k),spec(m,imp(P(a,m),P(b,m)),k),intro(fromEq(s(k),a,sym()))),'hyp'))))))),
    intro(gen(m,intro(intro(trans(s(m),a,b,
      mp(nz(a),'hyp',left(le(a,b),mp(nz(b),'hyp','hyp'))),
      right(nz(a),mp(nz(b),'hyp','hyp')))))))))
const ab=gen(m,intro(mp(P(a,m),left(imp(P(b,m),P(a,m)),spec(k,iff(P(a,k),P(b,k)),m)),'hyp')))
const ba=gen(m,intro(mp(P(b,m),right(imp(P(a,m),P(b,m)),spec(k,iff(P(a,k),P(b,k)),m)),'hyp')))
L('enat_eq_of_forall_cast_le',[a,b],[all(k,iff(P(a,k),P(b,k)))],eq(a,b),
  have(R(a,b),forward(FL(a,b),R(a,b),apply('enat_forall_cast_le',[a,b]),ab),
  have(R(b,a),forward(FL(b,a),R(b,a),apply('enat_forall_cast_le',[b,a]),ba),
   cases(eq(a,b),eq(a,0),
    cases(eq(a,b),eq(b,0),via(0,'hyp',sym()),
      absurd(mp(eq(a,0),left(le(a,b),mp(nz(b),'hyp','hyp')),'hyp'))),
    cases(eq(a,b),eq(b,0),
      absurd(mp(eq(b,0),left(le(b,a),mp(nz(a),'hyp','hyp')),'hyp')),
      eqLE(a,b,right(nz(a),mp(nz(b),'hyp','hyp')),right(nz(b),mp(nz(a),'hyp','hyp'))))))))

const root=dirname(fileURLToPath(import.meta.url)),out=join(root,'receipts');mkdirSync(out,{recursive:true})
const selected=process.argv.slice(2),active=rows.filter(id=>!selected.length||selected.includes(id))
for(const id of active){const draft=request(id),task=[draft[0],draft[1],'?'],pin=join(root,'pins',id+'.json');mkdirSync(dirname(pin),{recursive:true});if(!existsSync(pin))writeFileSync(pin,JSON.stringify(task)+'\n',{flag:'wx'});else assert.deepEqual(JSON.parse(readFileSync(pin,'utf8')),task,'Immutable '+id);assert.ok(arithmeticFor(task[1]),id+' no arithmetic sidecar')}
const worker=prover([])
try{for(const id of active){if(existsSync(join(out,id,'evidence.json'))){console.log(id+' already verified');continue}const draft=request(id),task=JSON.parse(readFileSync(join(root,'pins',id+'.json'),'utf8')),result=await worker.verify(task,draft);if(!result.ok){console.error(id,JSON.stringify(result.trial));continue}assert.ok(result.kernel&&result.summary.standalone&&result.summary.theory==='pa'&&result.summary.arithmetic);const saved=saveResult(result,join(out,id));console.log(id+' verified '+saved.zeroAxiomDeclarations.length)}}finally{await worker.close()}

