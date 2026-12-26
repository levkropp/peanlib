// Weighted divisor sums as explicit finite beta-coded first-order PA graphs.
// All predicates and partial sums are ordinary natural arithmetic.
import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries,lower} from '../../tools/calculus.mjs'
import {entry as E,prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {power as P,even as Ev,odd as Od,coprime as Cop} from '../../tools/graphs.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {appendCode,copyEntry} from '../../tools/append.mjs'
import {readBack} from '../../tools/tabulate.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul} from '../../tools/order.mjs'
import {pos,dvdLE,forward,reverse,iff} from '../../tools/divisibility.mjs'
import {nonzero} from '../../tools/prime.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [a,b,c,d,l,i,j,x,y,z,n,h,t,A,B,oldA,oldB,m,p,q,k,u,v,w]=vars('code stride newCode newStride len idx j x y z num prev repl A B oldA oldB middle p q k u v w')
const initial=both(witness(0),witness(0))
export const once=(R,A,B,L)=>{const [i,x,y]=vars('idx x y');return every([i,x,y],impl(lt(i,L),E(A,B,i,x),E(A,B,s(i),y),R(i,x,y)))}
export const parts=(R,A,B,L,X)=>[E(A,B,0,0),E(A,B,L,X),once(R,A,B,L)]
export const trace=(R,L,X)=>{const [A,B]=vars('traceCode traceStride');return exists([A,B],conj(...parts(R,A,B,L,X)))}
export const readTrace=(R,L,X,A,B,body,proof='hyp')=>obtainAll([A,B],conj(...parts(R,A,B,L,X)),proof,unpack(parts(R,A,B,L,X),'hyp',body))
export const stepAt=(R,A,B,L,i,x,y,ds=[])=>{const [j,h,t]=vars('stepIdx stepL stepR');return invoke([j,h,t],[lt(j,L),E(A,B,j,h),E(A,B,s(j),t)],R(j,h,t),[i,x,y],ds)}
export const POrd=n=>i=>dvd(s(i),n)
export const POdd=n=>i=>and(dvd(s(i),n),Od(s(i)))
export const sumR=Pred=>(i,x,y)=>and(imp(Pred(i),eq(y,add(x,s(i)))),imp(neg(Pred(i)),eq(y,x)))
export const ordR=n=>sumR(POrd(n)),oddR=n=>sumR(POdd(n))
export const Sum=(n,l,x)=>trace(ordR(n),l,x), OddSum=(n,l,x)=>trace(oddR(n),l,x)
export const Sigma=(n,x)=>Sum(n,n,x), OddSigma=(n,x)=>OddSum(n,n,x)
export const stepYes=(Pred,i,x,y,step='hyp',hit='hyp')=>mp(Pred(i),left(imp(neg(Pred(i)),eq(y,x)),step),hit)
export const stepNo=(Pred,i,x,y,step='hyp',miss='hyp')=>mp(neg(Pred(i)),right(imp(Pred(i),eq(y,add(x,s(i)))),step),miss)
const initTrace=(R)=>witnesses([0,0],pack(initial,initial,gens([i,x,y],intros(3,absurd(conflict(i,0,'hyp',zero(i)))))))
function declareSum(id,Pred){
 const R=sumR(Pred),base=initTrace(R)
 const lastX=sameEntry(c,d,l,x,h,copyEntry(a,b,c,d,s(l),l,x,refl(s(l))),'hyp')
 const lastY=sameEntry(c,d,s(l),y,t,'hyp',change(q=>E(c,d,s(q),t),i,l,'hyp','hyp'))
 const last=change(q=>R(q,h,t),l,i,sym(),change(q=>R(l,h,q),y,t,lastY,change(q=>R(l,q,y),x,h,lastX,'hyp')))
 const prevFixed=have(lt(i,l),strict(i,l,unsucc(i,l),'hyp'),stepAt(R,a,b,l,i,h,t,['hyp',readBack(a,b,c,d,s(l),i,h,'hyp',ltLe(i,l,s(l),'hyp',use('le_succ',l)),'hyp'),readBack(a,b,c,d,s(l),s(i),t,'hyp',succLe(s(i),l),'hyp')]))
 const eqX=change(q=>E(c,d,q,h),i,l,'hyp','hyp')
 const extend=gens([i,h,t],intros(3,cases(R(i,h,t),eq(i,l),have(E(c,d,l,h),eqX,last),prevFixed)))
 const out=appendCode(a,b,s(l),y,c,d,witnesses([c,d],pack(copyEntry(a,b,c,d,s(l),0,0,posSucc(l)),'hyp',extend)))
 lemma(id+'_start',[n],[],trace(R,0,0),base)
 lemma(id+'_step',[n,l,x,y],[trace(R,l,x),R(l,x,y)],trace(R,s(l),y),readTrace(R,l,x,a,b,out))
 const total=cases(exists([y],R(l,x,y)),Pred(l),witness(add(x,s(l)),both(intro('rfl'),intro(absurd(mp(Pred(l),'hyp','hyp'))))),witness(x,both(intro(absurd(mp(Pred(l),'hyp','hyp'))),intro('rfl'))))
 const next=obtain(y,R(l,x,y),total,witness(y,apply(id+'_step',[n,l,x,y])))
 lemma(id+'_total',[n],[],all(l,exists([x],trace(R,l,x))),induct(l,witness(0,use(id+'_start',n)),obtain(x,trace(R,l,x),'hyp',next)))
 // Exact unique value and prefix restriction.
 const prop=i=>{const [x,y]=vars('sumX sumY');return every([x,y],impl(le(i,l),E(a,b,i,x),E(c,d,i,y),eq(x,y)))}
 const start=gens([A,B],intros(3,via(0,sameEntry(a,b,0,A,0),sym(sameEntry(c,d,0,B,0)))))
 const ih=invoke([u,v],[le(i,l),E(a,b,i,u),E(c,d,i,v)],eq(u,v),[oldA,oldB],[weaken(i,l),'hyp','hyp'])
 const s1=stepAt(R,a,b,l,i,oldA,A)
 const s2=stepAt(R,c,d,l,i,oldB,B)
 const yes=via(add(oldA,s(i)),stepYes(Pred,i,oldA,A,s1),add(oldB,s(i)),congr(t,add(t,s(i)),oldA,oldB,ih),sym(stepYes(Pred,i,oldB,B,s2)))
 const no=via(oldA,stepNo(Pred,i,oldA,A,s1),oldB,ih,sym(stepNo(Pred,i,oldB,B,s2)))
 const advance=gens([A,B],intros(3,obtain(oldA,E(a,b,i,oldA),readEntry(a,b,i),obtain(oldB,E(c,d,i,oldB),readEntry(c,d,i),cases(eq(A,B),Pred(i),yes,no)))))
 const end=invoke([u,v],[le(l,l),E(a,b,l,u),E(c,d,l,v)],eq(u,v),[x,y],[refl(l),'hyp','hyp'],spec(i,prop(i),l,induct(i,start,advance)))
 lemma(id+'_unique',[n,l,x,y],[trace(R,l,x),trace(R,l,y)],eq(x,y),readTrace(R,l,x,a,b,readTrace(R,l,y,c,d,end)))
 const [px,py]=vars('prefixLeft prefixRight')
 const prefixSteps=gens([i,px,py],intros(3,stepAt(R,a,b,l,i,px,py,[ltLe(i,k,l),'hyp','hyp'])))
 lemma(id+'_prefix',[n,l,z,k,x,a,b],[le(k,l),...parts(R,a,b,l,z),E(a,b,k,x)],trace(R,k,x),witnesses([a,b],pack('hyp','hyp',prefixSteps)))
 // Step monotonicity and strict increase on hit.
 const monotone=cases(le(x,y),Pred(i),change(t=>le(x,t),add(x,s(i)),y,sym(stepYes(Pred,i,x,y)),witness(s(i),'rfl')),fromEq(x,y,sym(stepNo(Pred,i,x,y))))
 lemma(id+'_mono_step',[n,i,x,y],[R(i,x,y)],le(x,y),monotone)
 const at=i=>{const [x]=vars('value');return every([x],impl(le(i,l),E(a,b,i,x),le(h,i),le(t,x)))}
 const baseEq=gen(x,intros(3,have(eq(h,0),eqLE(h,0,'hyp',zero(h)),fromEq(t,x,sameEntry(a,b,0,t,x,change(q=>E(a,b,q,t),h,0,'hyp','hyp'),'hyp')))))
 const advanceM=gen(x,intros(3,cases(le(t,x),eq(h,s(i)),fromEq(t,x,sameEntry(a,b,s(i),t,x,change(q=>E(a,b,q,t),h,s(i),'hyp','hyp'),'hyp')),obtain(y,E(a,b,i,y),readEntry(a,b,i),trans(t,y,x,invoke([u],[le(i,l),E(a,b,i,u),le(h,i)],le(t,u),[y],[weaken(i,l),'hyp',unsucc(h,i,strict(h,s(i),'hyp','hyp'))]),apply(id+'_mono_step',[n,i,y,x],[stepAt(R,a,b,l,i,y,x)]))))))
 const monoEnd=invoke([u],[le(l,l),E(a,b,l,u),le(h,l)],le(t,u),[z],[refl(l),'hyp','hyp'],spec(i,at(i),l,induct(i,baseEq,advanceM)))
 lemma(id+'_prefix_mono',[n,l,h,t,z,a,b],[E(a,b,h,t),E(a,b,l,z),le(h,l),once(R,a,b,l)],le(t,z),monoEnd)
}
declareSum('scope_euler_sigma',POrd(n));declareSum('scope_euler_odd_sigma',POdd(n))
export const formula=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
const ids=['scope_euler_sigma_total','scope_euler_sigma_unique','scope_euler_sigma_prefix_mono','scope_euler_odd_sigma_total','scope_euler_odd_sigma_unique','scope_euler_odd_sigma_prefix_mono']
lemma('scope_euler_sum_trace_bundle',[],[],conj(...ids.map(formula)),pack(...ids.map(id=>use(id))))
export async function finish(id,dirname){const req=request(id),task=[req[0],req[1],'?'];if(process.env.BUILD_ONLY){console.log(id,JSON.stringify(task).length,JSON.stringify(req).length);process.exit(0)}if(process.env.DUMP_DIR){const fs=await import('node:fs');fs.mkdirSync(process.env.DUMP_DIR,{recursive:true});fs.writeFileSync(process.env.DUMP_DIR+'/task.json',JSON.stringify(task)+'\n');fs.writeFileSync(process.env.DUMP_DIR+'/proof.json',JSON.stringify(req)+'\n');process.exit(0)}const worker=prover([]);try{if(process.env.TRIAL_ONLY){const r=await worker.trials(task,[req[2]]);console.log(JSON.stringify(r.results?.[0]?.issues?.slice(0,8)),r.ok)}else{const r=await worker.verify(task,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,2)));if(r.ok&&r.kernel)saveResult(r,here(dirname+'/graph-'+id))}}finally{await worker.close()}}
if(!process.env.EULER_SIGMA_LIB)await finish(process.argv[2]??'scope_euler_sum_trace_bundle','.work/euclid-euler')
