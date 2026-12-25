import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gen,gens,intro,intros,mp,both,lemma,apply,use,request,witness,via,sym,rw,cases,absurd,have,invoke,spec,induct,obtain} from '../tools/calculus.mjs'
import {refl,zero,ltLe,leLt,conflict,convert,times,strict,timesLt,notLe,change,weaken,plus,succLe,trans,unsucc} from '../tools/order.mjs'
import {entry as E,divides as dvd} from '../tools/sequence.mjs'
import {quotient as Q,power as P} from '../tools/graphs.mjs'
import {pos,dvdLE} from '../tools/divisibility.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [n,m,d,q]=vars('number middle divisor quotient')
const dNonzero=intro(mp(eq(n,0),'hyp',apply('dvd_zero_left',[n],[change(t=>dvd(t,n),d,0,'hyp','hyp')])))
lemma('sigma_divisor_bounds',[n,d],[neg(eq(n,0)),dvd(d,n)],conj(lt(0,d),le(d,n)),both(pos(d,dNonzero),dvdLE(d,n)))
lemma('sigma_divisor_active',[n,d],[lt(0,d),le(d,n)],neg(eq(n,0)),intro(conflict(0,d,'hyp',change(t=>le(d,t),n,0,'hyp','hyp'))))
lemma('sigma_divisor_one',[n],[],dvd(1,n),use('one_divides',n))
lemma('sigma_divisor_self',[n],[],dvd(n,n),use('divides_self',n))
lemma('sigma_reflexive',[n],[],eq(n,n),'rfl')

{
const [a,b,L,B,i,x,y,prev,end,ti,tx,ty,j]=vars('code stride length bound index state successor prior end instIndex instState instNext j')
const step=every([ti,tx,ty],impl(lt(ti,L),E(a,b,ti,tx),E(a,b,s(ti),ty),le(ty,add(tx,B))))
const S=i=>imp(le(i,L),all(x,imp(E(a,b,i,x),le(x,mul(i,B)))))
const base=intro(gen(x,intro(convert(x,mul(0,B),0,0,refl(0),sameEntry(a,b,0,x,0),'ring'))))
const prevLe=mp(le(i,L),'hyp',weaken(i,L))
const ih=invoke([tx],[E(a,b,i,tx)],le(tx,mul(i,B)),[prev],['hyp'],prevLe)
const current=invoke([ti,tx,ty],[lt(ti,L),E(a,b,ti,tx),E(a,b,s(ti),ty)],le(ty,add(tx,B)),[i,prev,x])
const nextBound=trans(x,add(prev,B),mul(s(i),B),current,convert(add(prev,B),mul(s(i),B),add(prev,B),add(mul(i,B),B),plus(prev,mul(i,B),B,B,ih,refl(B)),'ring','ring'))
const advance=intro(gen(x,intro(obtain(prev,E(a,b,i,prev),readEntry(a,b,i),nextBound))))
const claim=have(all(i,S(i)),induct(i,base,advance),invoke([tx],[E(a,b,L,tx)],le(tx,mul(L,B)),[end],[],mp(le(L,L),spec(j,S(j),L),refl(L))))
lemma('sigma_fold_upper_trace',[a,b,L,B,end],[E(a,b,0,0),E(a,b,L,end),step],le(end,mul(L,B)),claim)
}
{
const [a,b,c,d,L,i,x,y,u,vv,endL,endR,ti,tx,ty,tu,tv,j]=vars('leftCode leftStride rightCode rightStride length index left right prevLeft prevRight finalLeft finalRight instI instLeft instRight instNextLeft instNextRight j')
const step=every([ti,tx,ty,tu,tv],impl(lt(ti,L),E(a,b,ti,tx),E(c,d,ti,ty),E(a,b,s(ti),tu),E(c,d,s(ti),tv),le(tx,ty),le(tu,tv)))
const S=i=>imp(le(i,L),every([x,y],impl(E(a,b,i,x),E(c,d,i,y),le(x,y))))
const base=intro(gens([x,y],intros(2,convert(x,y,0,0,refl(0),sameEntry(a,b,0,x,0),sym(sameEntry(c,d,0,y,0))))))
const prevLe=mp(le(i,L),'hyp',weaken(i,L))
const ih=invoke([tx,ty],[E(a,b,i,tx),E(c,d,i,ty)],le(tx,ty),[u,vv],['hyp','hyp'],prevLe)
const current=invoke([ti,tx,ty,tu,tv],[lt(ti,L),E(a,b,ti,tx),E(c,d,ti,ty),E(a,b,s(ti),tu),E(c,d,s(ti),tv),le(tx,ty)],le(tu,tv),[i,u,vv,x,y],['hyp','hyp','hyp','hyp','hyp',ih])
const advance=intro(gens([x,y],intros(2,obtain(u,E(a,b,i,u),readEntry(a,b,i),obtain(vv,E(c,d,i,vv),readEntry(c,d,i),current)))))
const claim=have(all(i,S(i)),induct(i,base,advance),invoke([tx,ty],[E(a,b,L,tx),E(c,d,L,ty)],le(tx,ty),[endL,endR],[],mp(le(L,L),spec(j,S(j),L),refl(L))))
lemma('sigma_fold_mono_trace',[a,b,c,d,L,endL,endR],[E(a,b,0,0),E(c,d,0,0),E(a,b,L,endL),E(c,d,L,endR),step],le(endL,endR),claim)
}
{
const [a,b,c,d,L,i,x,y,z,w,j,q,end,ti,tj,tx,ty]=vars('sumCode sumStride itemCode itemStride length index state query prior input queryIndex queryValue end instIndex instQuery instState instItem')
const step=every([i,x,y],impl(lt(i,L),E(a,b,i,x),E(c,d,i,y),E(a,b,s(i),add(x,y))))
const member=(i,x)=>{const [j,y]=vars('memberIndex memberValue');return every([j,y],impl(lt(j,i),E(c,d,j,y),le(y,x)))}
const S=i=>imp(le(i,L),all(x,imp(E(a,b,i,x),member(i,x))))
const base=intro(gen(x,intro(gens([j,y],intros(2,absurd(conflict(j,0,'hyp',zero(j))))))))
const stepNow=invoke([ti,tx,ty],[lt(ti,L),E(a,b,ti,tx),E(c,d,ti,ty)],E(a,b,s(ti),add(tx,ty)),[i,z,w])
const eqState=sameEntry(a,b,s(i),add(z,w),x,stepNow,'hyp')
const old=mp(le(i,L),'hyp',weaken(i,L))
const inv=invoke([tx],[E(a,b,i,tx)],member(i,tx),[z],['hyp'],old)
const before=invoke([tj,ty],[lt(tj,i),E(c,d,tj,ty)],le(ty,z),[j,y],[strict(j,i,unsucc(j,i,'hyp'),'hyp'),'hyp'],inv)
const extra=witness(w,'ring')
const oldCase=change(t=>le(y,t),add(z,w),x,eqState,trans(y,z,add(z,w),before,extra))
const eqQuery=change(t=>E(c,d,t,y),j,i,'hyp','hyp')
const eqItem=sameEntry(c,d,i,y,w,eqQuery,'hyp')
const newCase=change(t=>le(t,x),w,y,sym(eqItem),change(t=>le(w,t),add(z,w),x,eqState,witness(z,'ring')))
const advance=intro(gen(x,intro(gens([j,y],intros(2,obtain(z,E(a,b,i,z),readEntry(a,b,i),obtain(w,E(c,d,i,w),readEntry(c,d,i),cases(le(y,x),eq(j,i),newCase,oldCase))))))))
const claim=have(all(i,S(i)),induct(i,base,advance),invoke([tx],[E(a,b,L,tx)],member(L,tx),[end],[],mp(le(L,L),spec(ti,S(ti),L),refl(L))))
lemma('sigma_member_sum_lower',[a,b,c,d,L,end],[E(a,b,0,0),E(a,b,L,end),step],member(L,end),claim)
}
const ids=['beta_append','sigma_divisor_bounds','sigma_divisor_active','sigma_divisor_one','sigma_divisor_self','sigma_reflexive','sigma_fold_upper_trace','sigma_fold_mono_trace','sigma_member_sum_lower','power_pos','power_mono_exponent','power_mono_base','power_one_base','power_at_zero','power_at_one']
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
lemma('scope_divisor_sigma_trace',[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const id='scope_divisor_sigma_trace',proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}

