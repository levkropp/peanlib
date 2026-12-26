// Exact first-order PA floor-sum graphs and crossing lattice sums.
import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {entry as E,prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {quotient as Q} from '../../tools/graphs.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {appendCode,copyEntry} from '../../tools/append.mjs'
import {readBack} from '../../tools/tabulate.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul} from '../../tools/order.mjs'
import {pos,dvdLE,forward,reverse,iff} from '../../tools/divisibility.mjs'
import {primeNz,primeSplit,primeNotDvd} from '../../tools/prime.mjs'
import {lowerQ,upperQ,toMul,toQuot} from '../../tools/division.mjs'
process.env.EULER_SIGMA_LIB='1'
const {trace,parts,once,readTrace,stepAt,finish,formula}=await import('../euclid-euler/sigma-traces.mjs')
const [p,q,i,j,l,x,y,z,a,b,c,d,h,t,k,u,v,w,A,B,oa,ob,X,Y,I,J]=vars('p q i j len x y z a b c d h t quo u v w A B oldA oldB X Y I J')
const initial=both(witness(0),witness(0))
export const step=(p,q)=>(i,x,y)=>{const [k]=vars('quo');return exists([k],and(Q(mul(s(i),q),p,k),eq(y,add(x,k))))}
export const F=(p,q,l,v)=>trace(step(p,q),l,v)
const R=step(p,q)
const base=witnesses([0,0],pack(initial,initial,gens([i,x,y],intros(3,absurd(conflict(i,0,'hyp',zero(i)))))))
lemma('scope_qr_floor_start',[p,q],[],F(p,q,0,0),base)
const lastX=sameEntry(c,d,l,x,h,copyEntry(a,b,c,d,s(l),l,x,refl(s(l))),'hyp')
const lastY=sameEntry(c,d,s(l),y,t,'hyp',change(q=>E(c,d,s(q),t),i,l,'hyp','hyp'))
const last=change(q=>R(q,h,t),l,i,sym(),change(q=>R(l,h,q),y,t,lastY,change(q=>R(l,q,y),x,h,lastX,'hyp')))
const prevFixed=have(lt(i,l),strict(i,l,unsucc(i,l),'hyp'),stepAt(R,a,b,l,i,h,t,['hyp',readBack(a,b,c,d,s(l),i,h,'hyp',ltLe(i,l,s(l),'hyp',use('le_succ',l)),'hyp'),readBack(a,b,c,d,s(l),s(i),t,'hyp',succLe(s(i),l),'hyp')]))
const extend=gens([i,h,t],intros(3,cases(R(i,h,t),eq(i,l),have(E(c,d,l,h),change(q=>E(c,d,q,h),i,l,'hyp','hyp'),last),prevFixed)))
const out=appendCode(a,b,s(l),y,c,d,witnesses([c,d],pack(copyEntry(a,b,c,d,s(l),0,0,posSucc(l)),'hyp',extend)))
lemma('scope_qr_floor_step',[p,q,l,x,y],[F(p,q,l,x),R(l,x,y)],F(p,q,s(l),y),readTrace(R,l,x,a,b,out))
const next=obtain(k,Q(mul(s(l),q),p,k),use('quotient_total',mul(s(l),q),p),witness(add(x,k),apply('scope_qr_floor_step',[p,q,l,x,add(x,k)],['hyp',witness(k,both('hyp','rfl'))])))
lemma('scope_qr_floor_total',[p,q],[],all(l,exists([x],F(p,q,l,x))),induct(l,witness(0,use('scope_qr_floor_start',p,q)),obtain(x,F(p,q,l,x),'hyp',next)))
const prop=i=>{const [u,v]=vars('sumL sumR');return every([u,v],impl(le(i,l),E(a,b,i,u),E(c,d,i,v),eq(u,v)))}
const uniquenessStart=gens([A,B],intros(3,via(0,sameEntry(a,b,0,A,0),sym(sameEntry(c,d,0,B,0)))))
const ih=invoke([u,v],[le(i,l),E(a,b,i,u),E(c,d,i,v)],eq(u,v),[oa,ob],[weaken(i,l),'hyp','hyp'])
const s1=stepAt(R,a,b,l,i,oa,A),s2=stepAt(R,c,d,l,i,ob,B)
const advance=gens([A,B],intros(3,obtain(oa,E(a,b,i,oa),readEntry(a,b,i),obtain(ob,E(c,d,i,ob),readEntry(c,d,i),obtain(k,and(Q(mul(s(i),q),p,k),eq(A,add(oa,k))),s1,unpack([Q(mul(s(i),q),p,k),eq(A,add(oa,k))],'hyp',obtain(h,and(Q(mul(s(i),q),p,h),eq(B,add(ob,h))),s2,unpack([Q(mul(s(i),q),p,h),eq(B,add(ob,h))],'hyp',via(add(oa,k),'hyp',add(ob,k),congr(t,add(t,k),oa,ob,ih),add(ob,h),congr(t,add(ob,t),k,h,apply('quotient_unique',[mul(s(i),q),p,k,h])),sym('hyp'))))))))))
const end=invoke([u,v],[le(l,l),E(a,b,l,u),E(c,d,l,v)],eq(u,v),[x,y],[refl(l),'hyp','hyp'],spec(i,prop(i),l,induct(i,uniquenessStart,advance)))
lemma('scope_qr_floor_unique',[p,q,l,x,y],[F(p,q,l,x),F(p,q,l,y)],eq(x,y),readTrace(R,l,x,a,b,readTrace(R,l,y,c,d,end)))
const ids=['scope_qr_floor_total','scope_qr_floor_unique']
lemma('scope_qr_floor_graph_bundle',[],[],conj(...ids.map(formula)),pack(...ids.map(id=>use(id))))
if(!process.env.QR_FLOOR_LIB)await finish(process.argv[2]??'scope_qr_floor_graph_bundle','.work/quadratic-reciprocity')
