import '../tools/proofs.mjs'
import {entries,vars,s,eq,lt,impl,every,conj,lemma,invoke,both,use,request} from '../tools/calculus.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [a,b,c,d,e,f,L,i,u,v,j,x]=vars('originalCode originalStride nestedCode nestedStride denestedCode denestedStride length index up down instIndex instValue')
const shiftA=every([j,x],impl(lt(j,L),E(a,b,j,x),E(c,d,s(j),x))),shiftB=every([j,x],impl(lt(j,L),E(e,f,j,x),E(c,d,s(j),x)))
const x1=invoke([j,x],[lt(j,L),E(a,b,j,x)],E(c,d,s(j),x),[i,u]),x2=invoke([j,x],[lt(j,L),E(e,f,j,x)],E(c,d,s(j),x),[i,v])
lemma('scope_dyck_shift_inverse',[a,b,c,d,e,f,L,i,u,v],[shiftA,shiftB,lt(i,L),E(a,b,i,u),E(e,f,i,v)],eq(u,v),sameEntry(c,d,s(i),u,v,x1,x2))
const ids=['beta_append','scope_dyck_shift_inverse']
const Formula=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
const id='scope_dyck_shift';lemma(id,[],[],conj(...ids.map(Formula)),both(use(ids[0]),use(ids[1])))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
