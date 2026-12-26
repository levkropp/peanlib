import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,witnesses,pack,via,sym,rw,lemma,apply,use,have,invoke,request} from '../tools/calculus.mjs'
import {refl,ltLe,change,plusLt,weaken,leLt,plus,times,succLe,trans,strict} from '../tools/order.mjs'
import {entry as E,either,modulus} from '../tools/sequence.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {sha,line} from '../tools/environment.mjs'
import {mkdirSync} from 'node:fs';import {join,resolve} from 'node:path'
const Pair=(a,b,p)=>and(imp(lt(a,b),eq(p,add(mul(b,b),a))),imp(le(b,a),eq(p,add(add(mul(a,a),a),b))))
const tagA=p=>add(mul(2,mul(2,p)),4),tagB=p=>add(mul(2,add(mul(2,p),1)),4),tagC=p=>add(add(mul(2,mul(2,p)),1),4),tagD=p=>add(add(mul(2,add(mul(2,p),1)),1),4)
const Node=(T,i,d,c,n,x)=>conj(E(T[0],T[1],i,d),E(T[2],T[3],i,c),E(T[4],T[5],i,n),E(T[6],T[7],i,x))
const Child=(T,i,d,c,n,x)=>{const j=v('earlierNode');return ex(j,and(lt(j,i),Node(T,j,d,c,n,x)))}
const Rules=(T,i,d,c,n,x)=>{
  const [a,b,p,y,z,u,m,o,t,ca,cb]=vars('pairLeft pairRight nodePair intermediate secondResult inputLeft loopIndex priorInput nestedPair childCodeA childCodeB')
  const rule0=and(eq(c,0),eq(x,0)),rule1=and(eq(c,1),eq(x,s(n)))
  const rule2=exists([a,b],conj(eq(c,2),Pair(a,b,n),eq(x,a)))
  const rule3=exists([a,b],conj(eq(c,3),Pair(a,b,n),eq(x,b)))
  const rule4=exists([ca,cb,p,y,z],conj(Pair(ca,cb,p),eq(c,tagA(p)),Child(T,i,d,ca,n,y),Child(T,i,d,cb,n,z),Pair(y,z,x)))
  const rule5=exists([ca,cb,p,y],conj(Pair(ca,cb,p),eq(c,tagB(p)),Child(T,i,d,cb,n,y),Child(T,i,d,ca,y,x)))
  const rule6=exists([ca,cb,p,u],conj(Pair(ca,cb,p),eq(c,tagC(p)),Pair(u,0,n),Child(T,i,d,ca,u,x)))
  const rule7=exists([ca,cb,p,u,m,o,y,t,z],conj(Pair(ca,cb,p),eq(c,tagC(p)),Pair(u,s(m),n),Pair(u,m,o),Child(T,i,s(d),c,o,y),Pair(m,y,t),Pair(u,t,z),Child(T,i,d,cb,z,x)))
  const rule8=exists([ca,u,m],conj(eq(c,tagD(ca)),Pair(u,m,n),Child(T,i,d,ca,n,0),eq(x,m)))
  const rule9=exists([ca,u,m,y,o],conj(eq(c,tagD(ca)),Pair(u,m,n),Child(T,i,d,ca,n,y),neg(eq(y,0)),Pair(u,s(m),o),Child(T,i,s(d),c,o,x)))
  return [rule0,rule1,rule2,rule3,rule4,rule5,rule6,rule7,rule8,rule9].reduceRight((r,l)=>either(l,r))
}
const law=(T,L,k)=>{const[i,d,c,n,x]=vars('rowIndex spentFuel code input output');return every([i,d,c,n,x],impl(le(i,L),Node(T,i,d,c,n,x),and(lt(add(n,d),k),Rules(T,i,d,c,n,x))))}
const Trace=(k,c,n,x)=>{const T=vars('fuelCode fuelStride codeCode codeStride inputCode inputStride outputCode outputStride'),L=v('lastIndex');return exists([...T,L],and(Node(T,L,0,c,n,x),law(T,L,k)))}
const T=vars('traceFuelCode traceFuelStride traceCodeCode traceCodeStride traceInputCode traceInputStride traceOutputCode traceOutputStride')
const [k,h,c,n,x,L,i,d,a,b,y,j,e,p,q,z]=vars('budget largerBudget rootCode rootInput rootOutput traceEnd rowIndex rowSpent rowCode rowInput rowOutput instI instD instC instN instX')
const open=(k,c,n,x,body)=>obtainAll([...T,L],and(Node(T,L,0,c,n,x),law(T,L,k)),'hyp',unpack([Node(T,L,0,c,n,x),law(T,L,k)],'hyp',body))
const at=(k,i,d,c,n,x,hs=[])=>invoke([j,e,p,q,z],[le(j,L),Node(T,j,e,p,q,z)],and(lt(add(q,e),k),Rules(T,j,e,p,q,z)),[i,d,c,n,x],hs)
const root=left(Rules(T,L,0,c,n,x),at(k,L,0,c,n,x,[refl(L),'hyp']))
lemma('scope_eval_trace_bound',[k,c,n,x],[Trace(k,c,n,x)],lt(n,k),open(k,c,n,x,change(t=>lt(t,k),add(n,0),n,'ring',root)))
const old=at(k,i,d,a,b,y)
const newLaw=gens([i,d,a,b,y],intros(2,both(ltLe(add(b,d),k,h,left(Rules(T,i,d,a,b,y),old),'hyp'),right(lt(add(b,d),k),old))))
lemma('scope_eval_trace_mono',[k,h,c,n,x],[le(k,h),Trace(k,c,n,x)],Trace(h,c,n,x),open(k,c,n,x,witnesses([...T,L],both('hyp',newLaw))))
const freeLaw=(T,L)=>{const[i,d,c,n,x]=vars('freeRow freeSpent freeCode freeInput freeOutput');return every([i,d,c,n,x],impl(le(i,L),Node(T,i,d,c,n,x),Rules(T,i,d,c,n,x)))}
const Free=(c,n,x)=>{const V=vars('freeFuelA freeFuelB freeCodeA freeCodeB freeInputA freeInputB freeOutputA freeOutputB'),j=v('freeEnd');return exists([...V,j],and(Node(V,j,0,c,n,x),freeLaw(V,j)))}
const extract=(i,d,c,n,x)=>invoke([j,e,p,q,z],[le(j,L),Node(T,j,e,p,q,z)],Rules(T,j,e,p,q,z),[i,d,c,n,x])
const bh=(b)=>succLe(mul(s(i),b),mul(s(L),b),times(s(i),s(L),b,b,succLe(i,L,'hyp'),refl(b)))
const [ax,bx,ix,xx,qx]=vars('arrayAA arrayBB arrayII arrayXX arrayQQ')
lemma('scope_entry_bound',[ax,bx,ix,xx],[E(ax,bx,ix,xx)],lt(xx,modulus(bx,ix)),left(ex(qx,eq(ax,add(mul(qx,modulus(bx,ix)),xx)))))
const efuel=apply('scope_entry_bound',[T[0],T[1],i,d],[left(and(E(T[2],T[3],i,a),and(E(T[4],T[5],i,b),E(T[6],T[7],i,y))),'hyp')])
const einput=apply('scope_entry_bound',[T[4],T[5],i,b],[left(E(T[6],T[7],i,y),right(E(T[2],T[3],i,a),right(E(T[0],T[1],i,d),'hyp')))])
const K=add(modulus(T[5],L),modulus(T[1],L))
const fuelBound=ltLe(d,modulus(T[1],i),modulus(T[1],L),efuel,bh(T[1]))
const inputBound=ltLe(b,modulus(T[5],i),modulus(T[5],L),einput,bh(T[5]))
const guard=plusLt(b,modulus(T[5],L),d,modulus(T[1],L),inputBound,weaken(d,modulus(T[1],L),fuelBound))
const unfoldFree=body=>obtainAll([...T,L],and(Node(T,L,0,c,n,x),freeLaw(T,L)),'hyp',unpack([Node(T,L,0,c,n,x),freeLaw(T,L)],'hyp',body))
lemma('scope_eval_free_of_bounded',[k,c,n,x],[Trace(k,c,n,x)],Free(c,n,x),open(k,c,n,x,witnesses([...T,L],both('hyp',gens([i,d,a,b,y],intros(2,right(lt(add(b,d),k),at(k,i,d,a,b,y))))))))
lemma('scope_eval_free_bounded',[c,n,x],[Free(c,n,x)],ex(k,Trace(k,c,n,x)),unfoldFree(witness(K,witnesses([...T,L],both('hyp',gens([i,d,a,b,y],intros(2,both(guard,extract(i,d,a,b,y)))))))))
const ids=['scope_eval_free_of_bounded','scope_eval_free_bounded']
const full=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
const bundle='scope_eval_free';lemma(bundle,[],[],conj(...ids.map(full)),pack(...ids.map(id=>use(id))))
const proof=request(bundle),task=[...proof.slice(0,2),'?'],id='partrec_eval_free_'+sha(line(task)).slice(0,16)
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const res=await worker.verify(task,proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{saveResult(res,join(out,id));console.log(id)}}finally{await worker.close()}