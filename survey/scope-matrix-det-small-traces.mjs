import '../tools/proofs.mjs'
import {entries,vars,v,s,add,eq,lt,le,neg,imp,impl,and,conj,every,both,pack,left,right,unpack,lemma,request,use,apply,mp,sym,rw,via,have,intro,obtain,cases,absurd} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,unsucc,prev,change,ne} from '../tools/order.mjs'
import {division as D} from '../tools/graphs.mjs'
import {sameR} from '../tools/division.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {json,sha,line} from '../tools/environment.mjs'
import {mkdirSync} from 'node:fs'; import {join,resolve} from 'node:path'
const [x,y]=vars('boundedValue previousValue')
const ns=k=>Array.from({length:k},(_,i)=>i)
for(let n=1;n<=3;n++){
 const name='scope_det_bound_'+n,hs=[lt(x,n),...ns(n).map(i=>neg(eq(x,i)))]
 if(n===1)lemma(name,[x],hs,'bot',mp(eq(x,0),'hyp',apply('rp_zero_equal',[x],[unsucc(x,0)])))
 else{
   const hy=unsucc(s(y),n-1,change(t=>lt(t,n),x,s(y),'hyp','hyp'))
   const neqj=j=>intro(mp(eq(x,j+1),'hyp',via(s(y),'hyp',rw(y,j,'hyp','rfl'))))
   lemma(name,[x],hs,'bot',obtain(y,eq(x,s(y)),prev(x),apply('scope_det_bound_'+(n-1),[y],[hy,...ns(n-1).map(neqj)])))
 }
}
const [a,b,c,u,w,z,q,r]=vars('row0 row1 row2 inv01 inv02 inv12 quotient rem')
const inv=(a,b,t)=>and(imp(lt(b,a),eq(t,1)),imp(le(a,b),eq(t,0)))
function numLe(a,b){if(a===b)return refl(a);if(a>b)throw Error('bad constant order');return trans(a,b-1,b,numLe(a,b-1),use('le_succ',b-1))}
function per(xs){if(xs.length===0)return [[]];return xs.flatMap((x,i)=>per(xs.filter((_,j)=>i!==j)).map(t=>[x,...t]))}
function makeDet(n){
 const xs=[a,b,c].slice(0,n)
 const ps=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)ps.push([i,j])
 const ts=[u,w,z].slice(0,ps.length)
 const sum=ts.reduce((a,b)=>add(a,b),0),args=[...xs,...ts,q,r],rows=per(ns(n))
 const invs=ps.map(([i,j],k)=>inv(xs[i],xs[j],ts[k]))
 const bounds=xs.map(x=>lt(x,n)),distinct=ps.map(([i,j])=>neg(eq(xs[i],xs[j])))
 const division=D(sum,2,q,r)
 const H=[...bounds,...distinct,...invs,division]
 const rowBits=row=>ps.map(([i,j])=>Number(row[i]>row[j]))
 const parity=row=>rowBits(row).reduce((a,b)=>a+b,0)%2
 const clauses=rows.map(row=>conj(...xs.map((x,i)=>eq(x,row[i])),eq(r,parity(row))))
 const negs=clauses.map(neg)
 const lawName=row=>'scope_det_'+n+'_sign_'+row.join('')
 for(const row of rows){
  const rh=xs.map((x,i)=>eq(x,row[i])),bits=rowBits(row),count=bits.reduce((a,b)=>a+b,0),bit=count%2
  const extract=(k)=>{
    const [i,j]=ps[k],A=xs[i],B=xs[j],t=ts[k],ai=row[i],bj=row[j]
    if(bits[k])return mp(lt(B,A),left(imp(le(A,B),eq(t,0)),'hyp'),change(x=>lt(x,A),bj,B,sym(),change(x=>lt(bj,x),ai,A,sym(),numLe(bj+1,ai))))
    return mp(le(A,B),right(imp(lt(B,A),eq(t,1)),'hyp'),change(x=>le(x,B),ai,A,sym(),change(x=>le(ai,x),bj,B,sym(),numLe(ai,bj))))
  }
  const sumEq=ts.reduceRight((body,t,i)=>rw(t,bits[i],'hyp',body),'ring')
  let body=have(eq(sum,count),sumEq,sameR(count,2,q,r,Math.floor(count/2),bit,change(x=>D(x,2,q,r),sum,count,'hyp','hyp'),both(numLe(bit+1,2),'ring')))
  for(let i=ts.length-1;i>=0;i--)body=have(eq(ts[i],bits[i]),extract(i),body)
  lemma(lawName(row),args,[...rh,...invs,division],eq(r,bit),body)
 }
 function leaf(row){
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(row[i]===row[j])return mp(eq(xs[i],xs[j]),'hyp',via(row[i],'hyp',sym()))
  const k=rows.findIndex(r=>r.every((x,i)=>x===row[i]))
  if(k<0)throw Error('not permutation')
  return mp(clauses[k],'hyp',pack(...xs.map(()=> 'hyp'),apply(lawName(row),args)))
 }
 function split(i,row,j=0){
  if(i===n)return leaf(row)
  if(j===n)return apply('scope_det_bound_'+n,[xs[i]])
  return cases('bot',eq(xs[i],j),split(i+1,[...row,j]),split(i,row,j+1))
 }
 const name='scope_det_signed_rows_'+n
 lemma(name,args,H,neg(conj(...negs)),intro(unpack(negs,'hyp',split(0,[]))))
 return name
}
lemma('scope_det_empty_parity',[q,r],[D(0,2,q,r)],eq(r,0),sameR(0,2,q,r,0,0,'hyp',both(numLe(1,2),'ring')))
lemma('scope_det_one_index',[x],[lt(x,1)],eq(x,0),apply('rp_zero_equal',[x],[unsucc(x,0)]))
const ids=['scope_det_empty_parity','scope_det_one_index',makeDet(2),makeDet(3)]
const F=id=>{const d=entries.get(id);return every(d.xs,impl(...d.hs,d.goal))}
const bundle='scope_matrix_det_small';lemma(bundle,[],[],conj(...ids.map(F)),pack(...ids.map(x=>use(x))))
const proof=request(bundle),task=[...proof.slice(0,2),'?'],id='matrix_det_small_'+sha(line(task)).slice(0,16)
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const res=await worker.verify(task,proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{saveResult(res,join(out,id));console.log(id)}}finally{await worker.close()}
