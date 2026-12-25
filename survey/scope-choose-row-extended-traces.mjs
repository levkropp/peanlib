import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex as exists1,gen,gens,intro,intros,mp,both,pack,lemma,apply,use,request,witness,witnesses,via,sym,rw,cases,absurd,have,invoke,spec,induct,obtain,obtainAll,unpack} from '../tools/calculus.mjs'
import {refl,zero,change,weaken,ltLe,succLe,posSucc,strict,unsucc,conflict} from '../tools/order.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {choose as C,power as P,quotient as Q} from '../tools/graphs.mjs'
import {readChoose,pascal} from '../tools/pascal.mjs'
import {chooseValue} from '../tools/choose.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {appendCode,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
import {stepPower,zeroPower} from '../tools/power.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const sumStep=(n,a,b,L)=>{
  const [i,x,y]=vars('sumIndex prefix coefficient')
  return every([i,x,y],impl(lt(i,L),E(a,b,i,x),C(n,i,y),E(a,b,s(i),add(x,y))))
}
const at=(n,a,b,L,i,x,y,ps=[],rule='hyp')=>{
  const [j,u,w]=vars('stepIndex stepPrefix stepCoeff')
  return invoke([j,u,w],[lt(j,L),E(a,b,j,u),C(n,j,w)],E(a,b,s(j),add(u,w)),[i,x,y],ps,rule)
}
const pieces=(n,L,e,a,b)=>[E(a,b,0,0),sumStep(n,a,b,L),E(a,b,L,e)]
const S=(n,L,e)=>{const [a,b]=vars('sumCode sumStride');return exists([a,b],conj(...pieces(n,L,e,a,b)))}
{
const [n,L,e,a,b,c,d,i,u,w,x,j]=vars('row length value code stride newCode newStride index prefix coefficient nextValue j')
const initial=both(witness(0),witness(0))
const base=witness(0,witnesses([0,0],pack(initial,gens([i,u,w],intros(3,absurd(conflict(i,0,'hyp',zero(i))))),initial)))
const copy=(i,x,ps)=>copyEntry(a,b,c,d,s(L),i,x,...(ps||[]))
const ex=sameEntry(c,d,L,e,u,copy(L,e,[refl(s(L)),'hyp']),change(t=>E(c,d,t,u),i,L,'hyp','hyp'))
const cw=apply('choose_unique',[n,L,x,w],['hyp',change(t=>C(n,t,w),i,L,'hyp','hyp')])
const last=change(t=>E(c,d,s(t),add(u,w)),L,i,sym(),change(t=>E(c,d,s(L),add(t,w)),e,u,ex,change(t=>E(c,d,s(L),add(e,t)),x,w,cw,'hyp')))
const old=have(lt(i,L),strict(i,L,unsucc(i,L)),copy(s(i),add(u,w),[succLe(s(i),L),at(n,a,b,L,i,u,w,['hyp',readBack(a,b,c,d,s(L),i,u),'hyp'])]))
const next=witnesses([c,d],pack(copy(0,0,[posSucc(L),'hyp']),gens([i,u,w],intros(3,cases(E(c,d,s(i),add(u,w)),eq(i,L),last,old))),'hyp'))
const advance=obtain(e,S(n,L,e),'hyp',obtainAll([a,b],conj(...pieces(n,L,e,a,b)),'hyp',unpack(pieces(n,L,e,a,b),'hyp',readChoose(n,L,x,appendCode(a,b,s(L),add(e,x),c,d,witness(add(e,x),next))))))
lemma('binomial_prefix_total',[n],[],all(L,exists1(e,S(n,L,e))),induct(L,base,advance))
}
{
const [n,L,a,b,c,d,x,y,z,i,p,q,r,u,w,tx,ty,tz,j,x0,y0,z0]=vars('row length code stride nextCode nextStride old oldNext new index prevOld prevOldNext prevNew coefficient nextCoeff tOld tOldNext tNew j endpoint1 endpoint2 endpoint3')
const h=i=>imp(le(i,L),every([x,y,z],impl(E(a,b,i,x),E(a,b,s(i),y),E(c,d,s(i),z),eq(z,add(x,y)))))
const e0=sameEntry(a,b,0,x,0)
const firstA=at(n,a,b,s(L),0,0,1,[posSucc(L),'hyp',use('choose_first',n)])
const firstB=at(s(n),c,d,s(L),0,0,1,[posSucc(L),'hyp',use('choose_first',s(n))])
const eA=sameEntry(a,b,1,y,1,'hyp',change(t=>E(a,b,1,t),add(0,1),1,'ring',firstA))
const eB=sameEntry(c,d,1,z,1,'hyp',change(t=>E(c,d,1,t),add(0,1),1,'ring',firstB))
const base=intro(gens([x,y,z],intros(3,rw(x,0,e0,rw(y,1,eA,rw(z,1,eB,'ring'))))))
const prevLe=mp(le(i,L),'hyp',weaken(i,L))
const prev=invoke([tx,ty,tz],[E(a,b,i,tx),E(a,b,s(i),ty),E(c,d,s(i),tz)],eq(tz,add(tx,ty)),[p,q,r],['hyp','hyp','hyp'],prevLe)
const ix2=ltLe(i,L,s(L),'hyp',use('le_succ',L))
const sx=succLe(s(i),L)
const A1=at(n,a,b,s(L),i,p,u,[ix2,'hyp','hyp'])
const A2=at(n,a,b,s(L),s(i),q,w,[sx,'hyp','hyp'])
const B2=at(s(n),c,d,s(L),s(i),r,add(u,w),[sx,'hyp',pascal(n,i,u,w)])
const ex=sameEntry(a,b,s(i),x,add(p,u),'hyp',A1)
const ey=sameEntry(a,b,s(s(i)),y,add(q,w),'hyp',A2)
const ez=sameEntry(c,d,s(s(i)),z,add(r,add(u,w)),'hyp',B2)
const proof=rw(x,add(p,u),ex,rw(y,add(q,w),ey,rw(z,add(r,add(u,w)),ez,rw(r,add(p,q),prev,'ring'))))
const advance=intro(gens([x,y,z],intros(3,obtain(p,E(a,b,i,p),readEntry(a,b,i),obtain(q,E(a,b,s(i),q),readEntry(a,b,s(i)),obtain(r,E(c,d,s(i),r),readEntry(c,d,s(i)),readChoose(n,i,u,readChoose(n,s(i),w,proof))))))))
const final=have(all(i,h(i)),induct(i,base,advance),invoke([tx,ty,tz],[E(a,b,L,tx),E(a,b,s(L),ty),E(c,d,s(L),tz)],eq(tz,add(tx,ty)),[x0,y0,z0],['hyp','hyp','hyp'],mp(le(L,L),spec(j,h(j),L),refl(L))))
lemma('binomial_prefix_pascal',[n,L,a,b,c,d,x0,y0,z0],[E(a,b,0,0),E(c,d,0,0),sumStep(n,a,b,s(L)),sumStep(s(n),c,d,s(L)),E(a,b,L,x0),E(a,b,s(L),y0),E(c,d,s(L),z0)],eq(z0,add(x0,y0)),final)
}
{
const [n,z,e,a,b,c,d,x,w,i,j,k,q]=vars('row final previous code stride nextCode nextStride earlier coefficient stepIndex temp t j')
const h=n=>all(z,imp(S(n,s(n),z),P(2,n,z)))
const init=at(0,a,b,1,0,0,1,[refl(1),'hyp',use('choose_first',0)])
const baseEq=sameEntry(a,b,1,z,1,'hyp',change(t=>E(a,b,1,t),add(0,1),1,'ring',init))
const base=gen(z,intro(obtainAll([a,b],conj(...pieces(0,1,z,a,b)),'hyp',unpack(pieces(0,1,z,a,b),'hyp',change(t=>P(2,0,t),1,z,sym(baseEq),use('power_start',2))))))
const oldLim=s(s(n))
const lhs=S(n,s(n),x)
const prevSum=witnesses([a,b],pack('hyp',gens([i,w,q],intros(3,at(n,a,b,oldLim,i,w,q,[ltLe(i,s(n),oldLim,'hyp',use('le_succ',s(n))),'hyp','hyp']))),'hyp'))
const prevP=invoke([k],[S(n,s(n),k)],P(2,n,k),[x],[prevSum])
const vanish=apply('choose_empty',[n,s(n)],[refl(s(n))])
const out=at(n,a,b,oldLim,s(n),x,0,[refl(oldLim),'hyp',vanish])
const eqOld=sameEntry(a,b,oldLim,e,add(x,0),'hyp',out)
const sumEq=apply('binomial_prefix_pascal',[n,s(n),a,b,c,d,x,e,z])
const dbl=via(add(x,e),sumEq,add(x,add(x,0)),rw(e,add(x,0),eqOld),'ring')
const pnext=stepPower(2,n,x,prevP)
const advance=gen(z,intro(obtainAll([c,d],conj(...pieces(s(n),s(s(n)),z,c,d)),'hyp',unpack(pieces(s(n),s(s(n)),z,c,d),'hyp',
  obtain(e,S(n,s(s(n)),e),use('binomial_prefix_total',n,s(s(n))),obtainAll([a,b],conj(...pieces(n,s(s(n)),e,a,b)),'hyp',unpack(pieces(n,s(s(n)),e,a,b),'hyp',
  obtain(x,E(a,b,s(n),x),readEntry(a,b,s(n)),change(t=>P(2,s(n),t),mul(x,2),z,sym(dbl),pnext)))))))))
lemma('binomial_full_sum',[],[],all(n,h(n)),induct(n,base,advance))
}
{
const [n,i,x,y]=vars('middle index value central')
const q=apply('division_quotient',[mul(2,n),2,n,0],[both(witness(1,'ring'),'ring')])
lemma('central_choose_bound',[n,i,x,y],[C(mul(2,n),i,x),C(mul(2,n),n,y)],le(x,y),
  apply('nat_choose_le_middle',[i,mul(2,n),x,n,y],['hyp',q,'hyp']))
}
const ids=['beta_append','factorial_total','binomial_full_sum','binomial_prefix_pascal','binomial_prefix_total','nat_add_one_mul_choose_eq','nat_choose_symm_add','power_mul_exponents','central_choose_bound']
const form=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function packAll(ps){return ps.length===1?ps[0]:both(ps[0],packAll(ps.slice(1)))}
lemma('scope_choose_row_extended',[],[],conj(...ids.map(form)),packAll(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request('scope_choose_row_extended'),result=await worker.verify([...proof.slice(0,2),'?'],proof);if(!result.ok){console.log(JSON.stringify({keys:Object.keys(result.trial),issues:result.trial.issues?.map(x=>({reason:x.reason,path:x.path,goal:x.goal?.toString().slice(0,250)})),error:result.trial.error}));process.exitCode=1}else{const rec=saveResult(result,join(out,'scope_choose_row_extended'));console.log(rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}
