import '../tools/proofs.mjs'
import {entries,vars,v,s,add,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,witnesses,pack,via,sym,rw,lemma,apply,use,have,invoke,request} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,eqLE,notLe,posSucc,ne,prev,unsucc,succLe,convert,change,cancel} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {sha,line} from '../tools/environment.mjs'
import {mkdirSync} from 'node:fs';import {join,resolve} from 'node:path'
const [a,b,c,j,n,k]=vars('a b c j n k')
lemma('scope_path_add_step',[a,b],[],eq(add(a,s(b)),s(add(a,b))),'ring')
lemma('scope_path_succ_nonzero',[a],[],neg(eq(s(a),0)),intro(mp(eq(0,s(a)),ne(0,s(a),posSucc(a)),sym())))
const ale=convert(a,add(a,b),add(a,0),add(a,b),plus(a,a,0,b,refl(a),zero(b)))
const ble=convert(b,add(a,b),add(0,b),add(a,b),plus(0,a,b,b,zero(a),refl(b)))
lemma('scope_path_zero_sum',[a,b],[eq(add(a,b),0)],and(eq(a,0),eq(b,0)),both(eqLE(a,0,change(x=>le(a,x),add(a,b),0,'hyp',ale),zero(a)),eqLE(b,0,change(x=>le(b,x),add(a,b),0,'hyp',ble),zero(b))))
const e=change(x=>eq(x,add(a,c)),add(a,b),add(b,a),'ring','hyp')
const e2=change(x=>eq(add(b,a),x),add(a,c),add(c,a),'ring',e)
lemma('scope_path_add_cancel',[a,b,c],[eq(add(a,b),add(a,c))],eq(b,c),eqLE(b,c,cancel(b,c,a,fromEq(add(b,a),add(c,a),e2)),cancel(c,b,a,fromEq(add(c,a),add(b,a),sym(e2)))))
lemma('scope_path_le_zero',[n],[le(n,0)],eq(n,0),eqLE(n,0,'hyp',zero(n)))
lemma('scope_path_cut_step',[n,k],[le(n,s(k))],either(le(n,k),eq(n,s(k))),intro(eqLE(n,s(k),'hyp',notLe(n,k,'hyp'))))
lemma('scope_path_pred',[n],[neg(eq(n,0))],ex(k,eq(n,s(k))),prev(n))
lemma('scope_path_end_index',[a,b],[],lt(a,s(add(a,b))),succLe(a,add(a,b),ale))
lemma('scope_path_lt_succ_le',[n,k],[lt(n,s(k))],le(n,k),unsucc(n,k,'hyp'))
const ids=['scope_path_add_step','scope_path_succ_nonzero','scope_path_zero_sum','scope_path_add_cancel','scope_path_le_zero','scope_path_cut_step','scope_path_pred','scope_path_end_index','scope_path_lt_succ_le']
const full=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
const bundle='scope_quiver_path';lemma(bundle,[],[],conj(...ids.map(full)),pack(...ids.map(id=>use(id))))
const proof=request(bundle),task=[...proof.slice(0,2),'?'],id='quiver_path_'+sha(line(task)).slice(0,16)
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const res=await worker.verify(task,proof);if(!res.ok){console.log(JSON.stringify(res.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{saveResult(res,join(out,id));console.log(id)}}finally{await worker.close()}
