import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,impl,conj,all,exists,every,intro,intros,mp,both,lemma,apply,use,request,via,rw,sym,invoke,obtain,obtainAll,unpack,witness,gen,gens,induct,spec,congr,cases,absurd} from '../tools/calculus.mjs'
import {refl,zero,weaken,change,posSucc,posMul,ne,eqLE,strict,unsucc,trans} from '../tools/order.mjs'
import {centralBinom as CB,quotient as Q} from '../tools/graphs.mjs'
import {addRightCan} from '../tools/divisibility.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {entry as E,divides as dvd} from '../tools/sequence.mjs'
import {sameEntry,readEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const[a,b,N,n,c,d,z,x,y,u,w,q,ii,cc,dd,zz,jj,kk,xx,yy,tt]=vars('catCode catStride length row sumCode sumStride final first cellValue prev next output instRow instSumCode instSumStride instFinal column remaining leftVal rightVal prevSum')
const rs=(n,c,d)=>every([jj,kk,xx,yy,tt],impl(le(jj,n),eq(add(jj,kk),n),E(a,b,jj,xx),E(a,b,kk,yy),E(c,d,jj,tt),E(c,d,s(jj),add(tt,mul(xx,yy)))))
const CatStep=every([ii,cc,dd,zz],impl(lt(ii,N),E(cc,dd,0,0),rs(ii,cc,dd),E(cc,dd,s(ii),zz),E(a,b,s(ii),zz)))
lemma('scope_catalan_origin',[a,b,x],[E(a,b,0,1),E(a,b,0,x)],eq(x,1),sameEntry(a,b,0,x,1,'hyp','hyp'))
const catStep=invoke([ii,cc,dd,zz],[lt(ii,N),E(cc,dd,0,0),rs(ii,cc,dd),E(cc,dd,s(ii),zz)],E(a,b,s(ii),zz),[n,c,d,z])
lemma('scope_catalan_step',[a,b,N,n,c,d,z,q],[CatStep,lt(n,N),E(c,d,0,0),rs(n,c,d),E(c,d,s(n),z),E(a,b,s(n),q)],eq(q,z),sameEntry(a,b,s(n),q,z,'hyp',catStep))
const rowAt=(n,j,k,x,y,t,lj,he,hx,hy,ht)=>invoke([jj,kk,xx,yy,tt],[le(jj,n),eq(add(jj,kk),n),E(a,b,jj,xx),E(a,b,kk,yy),E(c,d,jj,tt)],E(c,d,s(jj),add(tt,mul(xx,yy))),[j,k,x,y,t],[lj,he,hx,hy,ht])
const step0=rowAt(0,0,0,1,1,0,refl(0),'ring','hyp','hyp','hyp')
lemma('scope_catalan_one_row',[a,b,c,d,z],[E(a,b,0,1),E(c,d,0,0),rs(0,c,d),E(c,d,1,z)],eq(z,1),via(add(0,mul(1,1)),sameEntry(c,d,1,z,add(0,mul(1,1)),'hyp',step0),'ring'))
const s10=rowAt(1,0,1,1,1,0,zero(1),'ring','hyp','hyp','hyp'),s11=rowAt(1,1,0,1,1,add(0,mul(1,1)),refl(1),'ring','hyp','hyp',s10)
lemma('scope_catalan_two_row',[a,b,c,d,z],[E(a,b,0,1),E(a,b,1,1),E(c,d,0,0),rs(1,c,d),E(c,d,2,z)],eq(z,2),via(add(add(0,mul(1,1)),mul(1,1)),sameEntry(c,d,2,z,add(add(0,mul(1,1)),mul(1,1)),'hyp',s11),'ring'))
const t20=add(0,mul(1,2)),t21=add(t20,mul(1,1)),t22=add(t21,mul(2,1))
const s20=rowAt(2,0,2,1,2,0,zero(2),'ring','hyp','hyp','hyp'),s21=rowAt(2,1,1,1,1,t20,use('le_succ',1),'ring','hyp','hyp',s20),s22=rowAt(2,2,0,2,1,t21,refl(2),'ring','hyp','hyp',s21)
lemma('scope_catalan_three_row',[a,b,c,d,z],[E(a,b,0,1),E(a,b,1,1),E(a,b,2,2),E(c,d,0,0),rs(2,c,d),E(c,d,3,z)],eq(z,5),via(t22,sameEntry(c,d,3,z,t22,'hyp',s22),'ring'))

const [i,k,X,V,t,target,U,Y,ci,ck,prevSum,ji,ki,xi,yi,ti,cr,cb,rr,znum]=vars('prefix complement nextCentral lowerCentral nextSum boundaryCentral prevCentral prevComplement catLeft catRight prevSum instPrefix instComplement instLeft instRight instSum catCell cbValue catIndex zeroCentral')
const L=s(n),scale=mul(mul(2,L),s(L)),fact=j=>mul(2,add(mul(2,j),1)),AP=mul(U,Y),AN=mul(X,V)
const closed=every([rr,cr,cb],impl(le(rr,n),E(a,b,rr,cr),CB(rr,cb),eq(mul(s(rr),cr),cb)))
const lhs=(j,x,y,t)=>add(mul(scale,t),mul(L,mul(x,y)))
const rhs=(j,x,y)=>add(mul(mul(2,j),mul(x,y)),mul(L,target))
const inv=i=>{const [k,x,y,t]=vars('comp cLeft cRight sum');return impl(le(i,L),every([k,x,y,t],impl(eq(add(i,k),L),CB(i,x),CB(k,y),E(c,d,i,t),eq(lhs(i,x,y,t),rhs(i,x,y)))))}
const readCB=(n,x,body)=>obtain(x,CB(n,x),use('central_binom_total',n),body)
const baseX=apply('nat_central_binom_zero',[X]);const baseK=via(add(0,k),'ring','hyp')
const baseY=apply('central_binom_unique',[L,V,target],[change(j=>CB(j,V),k,L,baseK,'hyp'),'hyp'])
const baseT=sameEntry(c,d,0,t,0,'hyp','hyp')
const baseInv=intro(gens([k,X,V,t],intros(4,rw(X,1,baseX,rw(V,target,baseY,rw(t,0,baseT,'ring'))))))
const ijEq=addRightCan(add(i,k),n,1,via(add(s(i),k),'ring',L,'hyp','ring'))
const iLe=change(j=>le(i,j),add(i,k),n,ijEq,witness(k))
const kLe=change(j=>le(k,j),add(i,k),n,ijEq,change(j=>le(k,j),add(k,i),add(i,k),'ring',witness(i)))
const closedI='hyp'
const closedK='hyp'
const recI=apply('nat_succ_mul_central_binom_succ',[i,X,U],[change(j=>CB(j,X),s(i),add(i,1),'ring','hyp'),'hyp'])
const recK=apply('nat_succ_mul_central_binom_succ',[k,Y,V],[change(j=>CB(j,Y),s(k),add(k,1),'ring','hyp'),'hyp'])
const nz=j=>intro(mp(eq(0,s(j)),ne(0,s(j),posSucc(j)),sym()))
const newI=mulCancel(X,mul(fact(i),ci),s(i),via(mul(add(i,1),X),'ring',mul(fact(i),U),recI,rw(U,mul(s(i),ci),sym(closedI),'ring')),nz(i))
const newK=mulCancel(Y,mul(fact(k),ck),s(k),via(mul(add(k,1),Y),'ring',mul(fact(k),V),recK,rw(V,mul(s(k),ck),sym(closedK),'ring')),nz(k))
const prevEq=via(add(s(i),k),'ring','hyp')
const prev=invoke([ki,xi,yi,ti],[eq(add(i,ki),L),CB(i,xi),CB(ki,yi),E(c,d,i,ti)],eq(lhs(i,xi,yi,ti),rhs(i,xi,yi)),[s(k),U,Y,prevSum],[prevEq,'hyp','hyp','hyp'],mp(le(i,L),'hyp',weaken(i,L)))
const tEq=sameEntry(c,d,s(i),t,add(prevSum,mul(ci,ck)),'hyp',rowAt(n,i,k,ci,ck,prevSum,iLe,ijEq,'hyp','hyp','hyp'))
const polyLeft=add(add(mul(mul(2,i),AP),mul(scale,mul(ci,ck))),mul(L,AN))
const polyRight=add(mul(mul(2,s(i)),AN),mul(L,AP))
const a0=mul(s(i),fact(k)),b0=mul(fact(i),s(k)),cc0=mul(ci,ck)
const smallLeft=add(add(mul(mul(2,i),a0),scale),mul(L,b0)),smallRight=add(mul(mul(2,s(i)),b0),mul(L,a0))
const L0=s(add(i,k)),sc0=mul(mul(2,L0),s(L0))
const smallL0=add(add(mul(mul(2,i),a0),sc0),mul(L0,b0)),smallR0=add(mul(mul(2,s(i)),b0),mul(L0,a0))
const [AA,BB,LL]=vars('abstractPrev abstractNext abstractLength')
const guard=eq(add(BB,k),add(AA,i))
const w2=mul(2,i),extra0=add(mul(LL,k),mul(w2,i)),quadL=add(add(mul(w2,k),mul(LL,s(LL))),mul(LL,i)),quadR=add(add(mul(2,BB),mul(LL,k)),mul(w2,i))
const unL=add(add(mul(w2,AA),mul(LL,s(LL))),mul(LL,BB)),unR=add(mul(mul(2,s(i)),BB),mul(LL,AA))
// Reuse a single bound variable in congruence.
const arg=v('argument')
const relII=via(mul(w2,add(BB,k)),'ring',mul(w2,add(AA,i)),congr(arg,mul(w2,arg),add(BB,k),add(AA,i),'hyp'),'ring')
const relLL=via(mul(LL,add(BB,k)),'ring',mul(LL,add(AA,i)),congr(arg,mul(LL,arg),add(BB,k),add(AA,i),'hyp'),'ring')
const stepL=add(add(mul(w2,AA),mul(w2,i)),add(mul(LL,s(LL)),add(mul(LL,BB),mul(LL,k))))
const stepMid=add(add(mul(w2,BB),mul(w2,k)),add(mul(LL,s(LL)),add(mul(LL,AA),mul(LL,i))))
const midFact=add(add(mul(w2,BB),mul(LL,AA)),quadL),midRight=add(add(mul(w2,BB),mul(LL,AA)),quadR)
const solveGuard=addRightCan(unL,unR,extra0,via(stepL,'ring',stepMid,rw(add(mul(w2,AA),mul(w2,i)),add(mul(w2,BB),mul(w2,k)),sym(relII),rw(add(mul(LL,BB),mul(LL,k)),add(mul(LL,AA),mul(LL,i)),relLL,'ring')),midFact,'ring',midRight,rw(quadL,quadR,'hyp','ring'),'ring'))
lemma('scope_catalan_scalar_guarded',[i,k,AA,BB,LL],[guard,eq(quadL,quadR)],eq(unL,unR),solveGuard)
const aa0=mul(s(i),add(mul(2,k),1)),bb0=mul(add(mul(2,i),1),s(k))
const quadl0=add(add(mul(w2,k),mul(L0,s(L0))),mul(L0,i)),quadr0=add(add(mul(2,bb0),mul(L0,k)),mul(w2,i))
const guard0=eq(add(bb0,k),add(aa0,i))
lemma('scope_catalan_guard_relation',[i,k],[],guard0,'ring')
lemma('scope_catalan_guard_quad',[i,k],[],eq(quadl0,quadr0),'ring')
const usl0=add(add(mul(w2,aa0),mul(L0,s(L0))),mul(L0,bb0)),usr0=add(mul(mul(2,s(i)),bb0),mul(L0,aa0))
lemma('scope_catalan_factor_two',[xi,yi],[],eq(mul(xi,mul(2,yi)),mul(2,mul(xi,yi))),'ring')
const fac2=(x,y)=>apply('scope_catalan_factor_two',[x,y],[])
const aaEq=via(mul(2,aa0),'ring','rfl'),bbEq=via(mul(2,bb0),'ring','rfl')
const aaTerm=rw(a0,mul(2,aa0),aaEq,fac2(w2,aa0)),bbTerm=rw(b0,mul(2,bb0),bbEq,fac2(L0,bb0))
const scTerm=use('mul_assoc',2,L0,s(L0))
const l1=mul(w2,aa0),l2=mul(L0,s(L0)),l3=mul(L0,bb0)
const r1=mul(mul(2,s(i)),bb0),r2=mul(L0,aa0)
const leftTwo=rw(mul(w2,a0),mul(2,l1),aaTerm,rw(sc0,mul(2,l2),scTerm,rw(mul(L0,b0),mul(2,l3),bbTerm,rw(add(mul(2,l1),mul(2,l2)),mul(2,add(l1,l2)),sym(use('mul_add',2,l1,l2)),sym(use('mul_add',2,add(l1,l2),l3))))))
const rightTwo=rw(mul(mul(2,s(i)),b0),mul(2,r1),rw(b0,mul(2,bb0),bbEq,fac2(mul(2,s(i)),bb0)),rw(mul(L0,a0),mul(2,r2),rw(a0,mul(2,aa0),aaEq,fac2(L0,aa0)),sym(use('mul_add',2,r1,r2))))
const smallProof=via(mul(2,usl0),leftTwo,mul(2,usr0),congr(arg,mul(2,arg),usl0,usr0,apply('scope_catalan_scalar_guarded',[i,k,aa0,bb0,L0],[apply('scope_catalan_guard_relation',[i,k]),apply('scope_catalan_guard_quad',[i,k])])),sym(rightTwo))
lemma('scope_catalan_gosper_scalar',[i,k],[],eq(smallL0,smallR0),smallProof)
const small=rw(n,add(i,k),sym(ijEq),apply('scope_catalan_gosper_scalar',[i,k]))
const eqAP=rw(U,mul(s(i),ci),sym(closedI),rw(Y,mul(fact(k),ck),newK,'ring'))
const eqAN=rw(X,mul(fact(i),ci),newI,rw(V,mul(s(k),ck),sym(closedK),'ring'))
const A1=mul(mul(2,i),a0),B1=mul(L,b0),C1=mul(mul(2,s(i)),b0),D1=mul(L,a0)
const expandedL=add(add(mul(mul(2,i),mul(a0,cc0)),mul(scale,cc0)),mul(L,mul(b0,cc0)))
const lAssoc=add(add(mul(A1,cc0),mul(scale,cc0)),mul(B1,cc0))
const lFold=add(mul(add(A1,scale),cc0),mul(B1,cc0))
const expandR=add(mul(mul(2,s(i)),mul(b0,cc0)),mul(L,mul(a0,cc0)))
const rAssoc=add(mul(C1,cc0),mul(D1,cc0))
const leftEq=via(lAssoc,rw(mul(mul(2,i),mul(a0,cc0)),mul(A1,cc0),sym(use('mul_assoc',mul(2,i),a0,cc0)),rw(mul(L,mul(b0,cc0)),mul(B1,cc0),sym(use('mul_assoc',L,b0,cc0)),'ring')),lFold,rw(add(mul(A1,cc0),mul(scale,cc0)),mul(add(A1,scale),cc0),sym(use('add_mul',A1,scale,cc0)),'ring'),sym(use('add_mul',add(A1,scale),B1,cc0)))
const rightEq=via(rAssoc,rw(mul(mul(2,s(i)),mul(b0,cc0)),mul(C1,cc0),sym(use('mul_assoc',mul(2,s(i)),b0,cc0)),rw(mul(L,mul(a0,cc0)),mul(D1,cc0),sym(use('mul_assoc',L,a0,cc0)),'ring')),sym(use('add_mul',C1,D1,cc0)))
const poly=via(expandedL,rw(AP,mul(a0,cc0),eqAP,rw(AN,mul(b0,cc0),eqAN,'ring')),mul(smallLeft,cc0),leftEq,mul(smallRight,cc0),rw(smallLeft,smallRight,small,'ring'),expandR,sym(rightEq),rw(AP,mul(a0,cc0),eqAP,rw(AN,mul(b0,cc0),eqAN,'ring')))


lemma('scope_gosper_central_step',[n,i,k,U,V,X,Y,ci,ck],[eq(add(s(i),k),L),CB(i,U),CB(k,V),CB(s(i),X),CB(s(k),Y),eq(mul(s(i),ci),U),eq(mul(s(k),ck),V)],eq(polyLeft,polyRight),poly)
const [central]=vars('boundaryC')
const boundaryL=mul(add(mul(L,central),mul(L,central)),s(L)),boundaryR=mul(scale,central)
lemma('scope_gosper_boundary',[n,central],[],eq(boundaryL,boundaryR),'ring')
const ids=['factorial_total','scope_gosper_central_step','scope_gosper_boundary']
const F=id=>{const r=entries.get(id);return every(r.xs,impl(...r.hs,r.goal))}
function pack(ps){return ps.length===1?ps[0]:both(ps[0],pack(ps.slice(1)))}
const id='scope_gosper_rational';lemma(id,[],[],conj(...ids.map(F)),pack(ids.map(x=>use(x))))
const out=resolve(process.argv[2]);mkdirSync(out,{recursive:true});const worker=prover([])
try{const proof=request(id),task=[...proof.slice(0,2),'?'];const result=await worker.verify(task,proof);if(!result.ok){console.log(JSON.stringify(result.trial.issues.map(({reason,path,goal})=>({reason,path,goal}))));process.exitCode=1}else{const rec=saveResult(result,join(out,id));console.log(id,rec.arithmetic?.statement??'NEGATIVE ONLY')}}finally{await worker.close()}


