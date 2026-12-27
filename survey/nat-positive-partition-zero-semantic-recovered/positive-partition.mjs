// Reconstructed proof recipe for all positive finite natural partition parts.
// Use actual first-order PA induction over prefix values; raw Multiset carrier
// equivalence is independently checked and counted only as semantic.
import '../../peanlib-release-cloud/tools/proofs.mjs'
import {entries,vars,v,s,add,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gen,gens,intro,intros,mp,both,unpack,obtain,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,absurd,cases,request} from '../../peanlib-release-cloud/tools/calculus.mjs'
import {refl,zero,trans,plus,weaken,change,convert,eqLE,strict,unsucc,conflict,notLt,ne} from '../../peanlib-release-cloud/tools/order.mjs'
import {entry as E} from '../../peanlib-release-cloud/tools/sequence.mjs'
import {readEntry,sameEntry} from '../../peanlib-release-cloud/tools/entry.mjs'
import {writeFileSync} from 'node:fs'
const [a,b,c,d,n,z,k,x,i,j,p,q,y,ii,xx,yy,t]=vars('acc stride input scale length sum selected value index j previous part curr ii xx yy t')
const step=(n)=>every([ii,xx,yy],impl(lt(ii,n),E(a,b,ii,xx),E(c,d,ii,yy),E(a,b,s(ii),add(xx,yy))))
const pos=(n)=>every([ii,yy],impl(lt(ii,n),E(c,d,ii,yy),le(1,yy)))
const initial=E(a,b,0,0),end=(z)=>E(a,b,n,z)
const at=(n,i,p,q)=>invoke([ii,xx,yy],[lt(ii,n),E(a,b,ii,xx),E(c,d,ii,yy)],E(a,b,s(ii),add(xx,yy)),[i,p,q])
const posAt=(n,i,q)=>invoke([ii,yy],[lt(ii,n),E(c,d,ii,yy)],le(1,yy),[i,q])
const prem=z=>[initial,end(z),step(n)]
const memAt=i=>impl(le(i,n),lt(k,i),all(y,imp(E(a,b,i,y),le(x,y))))
const memBase=intros(2,gen(y,intro(absurd(conflict(k,0,'hyp',zero(k))))))
const memIH=invoke([yy],[E(a,b,i,yy)],le(x,yy),[p],['hyp'],
  mp(lt(k,i),mp(le(i,n),'hyp',weaken(i,n)),strict(k,i,unsucc(k,i))))
const eqCur=sameEntry(c,d,i,q,x,'hyp',change(t=>E(c,d,t,x),k,i,'hyp','hyp'))
const hit=change(t=>le(x,add(p,t)),x,q,sym(eqCur),convert(x,add(p,x),add(0,x),add(p,x),plus(0,p,x,x,zero(p),refl(x))))
const later=trans(x,p,add(p,q),memIH,convert(p,add(p,q),add(p,0),add(p,q),plus(p,p,0,q,refl(p),zero(q))))
const memStep=intros(2,gen(y,intro(obtain(p,E(a,b,i,p),readEntry(a,b,i),
  obtain(q,E(c,d,i,q),readEntry(c,d,i),
    change(t=>le(x,t),add(p,q),y,sameEntry(a,b,s(i),add(p,q),y,at(n,i,p,q),'hyp'),
      cases(le(x,add(p,q)),eq(k,i),hit,later)))))))
const memProof=have(all(i,memAt(i)),induct(i,memBase,memStep),
  invoke([yy],[E(a,b,n,yy)],le(x,yy),[z],['hyp'],
    mp(lt(k,n),mp(le(n,n),spec(i,memAt(i),n),refl(n)))))
lemma('partition_trace_member_le',[a,b,c,d,n,z,k,x],[...prem(z),lt(k,n),E(c,d,k,x)],le(x,z),memProof)

const prog=i=>imp(le(i,n),all(y,imp(E(a,b,i,y),le(i,y))))
const base=intro(gen(y,intro(zero(y))))
const ih=invoke([yy],[E(a,b,i,yy)],le(i,yy),[p],['hyp'],mp(le(i,n),'hyp',weaken(i,n)))
const bound=convert(s(i),add(p,q),add(i,1),add(p,q),plus(i,p,1,q,ih,posAt(n,i,q)))
const advance=intro(gen(y,intro(obtain(p,E(a,b,i,p),readEntry(a,b,i),
  obtain(q,E(c,d,i,q),readEntry(c,d,i),change(t=>le(s(i),t),add(p,q),y,
    sameEntry(a,b,s(i),add(p,q),y,at(n,i,p,q),'hyp'),bound))))))
const proof=have(all(i,prog(i)),induct(i,base,advance),
  invoke([yy],[E(a,b,n,yy)],le(n,yy),[z],['hyp'],mp(le(n,n),spec(i,prog(i),n),refl(n))))
lemma('partition_trace_length_le',[a,b,c,d,n,z],[...prem(z),pos(n)],le(n,z),proof)
lemma('partition_trace_zero',[a,b,c,d,n],[...prem(0),pos(n)],eq(n,0),eqLE(n,0,apply('partition_trace_length_le',[a,b,c,d,n,0]),zero(n)))
const lenLe=apply('partition_trace_length_le',[a,b,c,d,n,1])
const nonzero=intro(mp(eq(0,1),ne(0,1,use('rp_pos_succ',0)),
  sym(sameEntry(a,b,0,1,0,change(t=>E(a,b,t,1),n,0,'hyp',end(1)),initial))))
const lenGe=notLt(n,1,intro(mp(eq(n,0),nonzero,eqLE(n,0,unsucc(n,0),zero(n)))))
const lenOne=eqLE(n,1,lenLe,lenGe)
const oneInput=obtain(q,E(c,d,0,q),readEntry(c,d,0),
  change(t=>E(c,d,0,t),q,1,
    via(add(0,q),'ring',sameEntry(a,b,1,add(0,q),1,
      invoke([ii,xx,yy],[lt(ii,n),E(a,b,ii,xx),E(c,d,ii,yy)],E(a,b,s(ii),add(xx,yy)),[0,0,q],[lenGe,initial,'hyp']),
      change(t=>E(a,b,t,1),n,1,lenOne,end(1)))),'hyp'))
lemma('partition_trace_one',[a,b,c,d,n],[...prem(1),pos(n)],and(eq(n,1),E(c,d,0,1)),both(lenOne,oneInput))
const append=entries.get('beta_append'),app=every(append.xs,impl(...append.hs,append.goal))
for(const [tag,name] of [['part-le','partition_trace_member_le'],['zero','partition_trace_zero'],['one','partition_trace_one']]){
 const row=entries.get(name);lemma('partition_'+tag.replaceAll('-','_'),[],[],and(app,every(row.xs,impl(...row.hs,row.goal))),both(use('beta_append'),use(name)))
 if(process.argv.slice(2).includes(tag))writeFileSync(tag+'-plan.json',JSON.stringify(request('partition_'+tag.replaceAll('-','_')))+'\n')
}
