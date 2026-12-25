import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gen,gens,intro,intros,mp,both,lemma,apply,use,request,witness,via,sym,rw,cases,absurd,have,invoke,spec,induct,obtain} from '../tools/calculus.mjs'
import {refl,zero,change,weaken} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {fib as F,choose as C} from '../tools/graphs.mjs'
import {fibOne,readFib,fibSum} from '../tools/fibonacci.mjs'
import {readChoose,pascal} from '../tools/pascal.mjs'
import {chooseRow,chooseValue} from '../tools/choose.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'

{
const [a,b,L,end,z,i,x,y,p,u,w,ti,tx,ty,j]=vars('code stride length final fibonacci index prefix nextFib previousPrefix currentFib previousFib stepI stepPrefix stepFib j')
const step=every([ti,tx,ty],impl(lt(ti,L),E(a,b,ti,tx),F(ti,ty),E(a,b,s(ti),add(tx,ty))))
const goal=(i,x,y)=>eq(add(x,1),y)
const S=i=>imp(le(i,L),every([x,y],impl(E(a,b,i,x),F(s(i),y),goal(i,x,y))))
const base=intro(gens([x,y],intros(2,via(1,rw(x,0,sameEntry(a,b,0,x,0),'ring'),sym(fibOne(y))))))
const prevLe=mp(le(i,L),'hyp',weaken(i,L))
const ih=invoke([tx,ty],[E(a,b,i,tx),F(s(i),ty)],goal(i,tx,ty),[p,w],['hyp','hyp'],prevLe)
const now=invoke([ti,tx,ty],[lt(ti,L),E(a,b,ti,tx),F(ti,ty)],E(a,b,s(ti),add(tx,ty)),[i,p,u])
const ex=sameEntry(a,b,s(i),x,add(p,u),'hyp',now)
const result=via(add(u,add(p,1)),rw(x,add(p,u),ex,'ring'),add(u,w),rw(add(p,1),w,ih),sym(fibSum(i,u,w,y,'hyp','hyp','hyp')))
const advance=intro(gens([x,y],intros(2,obtain(p,E(a,b,i,p),readEntry(a,b,i),readFib(i,u,readFib(s(i),w,result))))))
const claim=have(all(i,S(i)),induct(i,base,advance),invoke([tx,ty],[E(a,b,L,tx),F(s(L),ty)],goal(L,tx,ty),[end,z],['hyp','hyp'],mp(le(L,L),spec(j,S(j),L),refl(L))))
lemma('fib_prefix_sum',[a,b,L,end,z],[E(a,b,0,0),E(a,b,L,end),F(s(L),z),step],eq(add(end,1),z),claim)
}

{
const [a,b,L,k,end,i,x,p,u,ti,tx,ty,j]=vars('code stride length column final index prefix previousPrefix coefficient stepI stepPrefix stepCoeff j')
const step=every([ti,tx,ty],impl(lt(ti,L),E(a,b,ti,tx),C(add(ti,k),k,ty),E(a,b,s(ti),add(tx,ty))))
const Cprefix=(i,x)=>C(add(i,k),s(k),x)
const S=i=>imp(le(i,L),all(x,imp(E(a,b,i,x),Cprefix(i,x))))
const empty=apply('choose_empty',[k,s(k)],[refl(s(k))])
const base=intro(gen(x,intro(chooseValue(add(0,k),s(k),0,x,sym(sameEntry(a,b,0,x,0)),chooseRow(k,add(0,k),s(k),0,'ring',empty)))))
const prevLe=mp(le(i,L),'hyp',weaken(i,L))
const ih=invoke([tx],[E(a,b,i,tx)],Cprefix(i,tx),[p],['hyp'],prevLe)
const now=invoke([ti,tx,ty],[lt(ti,L),E(a,b,ti,tx),C(add(ti,k),k,ty)],E(a,b,s(ti),add(tx,ty)),[i,p,u])
const ex=sameEntry(a,b,s(i),add(p,u),x,now,'hyp')
const row=pascal(add(i,k),k,u,p,'hyp',ih)
const moved=chooseRow(s(add(i,k)),add(s(i),k),s(k),add(u,p),'ring',row)
const result=chooseValue(add(s(i),k),s(k),add(u,p),x,via(add(p,u),'ring',ex),moved)
const advance=intro(gen(x,intro(obtain(p,E(a,b,i,p),readEntry(a,b,i),readChoose(add(i,k),k,u,result)))))
const claim=have(all(i,S(i)),induct(i,base,advance),invoke([tx],[E(a,b,L,tx)],Cprefix(L,tx),[end],['hyp'],mp(le(L,L),spec(j,S(j),L),refl(L))))
lemma('choose_prefix_hockey',[a,b,L,k,end],[E(a,b,0,0),E(a,b,L,end),step],Cprefix(L,end),claim)
}
const ids=['beta_append','factorial_total','choose_prefix_hockey','nat_choose_symm_add']
const Fm=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
lemma('scope_choose_multichoose_prefix',[],[],conj(...ids.map(Fm)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request('scope_choose_multichoose_prefix'),result=await worker.verify([...proof.slice(0,2),'?'],proof);if(!result.ok){console.log(JSON.stringify(result.trial).slice(0,5000));process.exitCode=1}else{const rec=saveResult(result,join(out,'scope_choose_multichoose_prefix'));console.log(rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
