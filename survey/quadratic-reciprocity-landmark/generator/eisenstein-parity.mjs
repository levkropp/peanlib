import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {entry as E,cells,prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {remainder as R,quotient as Q,modEq as M} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred} from '../../tools/order.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {tabulate,tabulated,valid,readValid} from '../../tools/tabulate.mjs'
import {permutation,permParts} from '../../tools/permutation.mjs'
import {peel,sum} from '../../tools/sums.mjs'
import {msym,mtrans,changeM,sameMod} from '../../tools/modular.mjs'
import {count} from '../../tools/count-graph.mjs'
import {SF,reorder,permGoal} from './sum-permutation-support.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_GAUSS_FOLD_LIB='1';process.env.QR_TABLE_PRODUCT_LIB='1';process.env.QR_GAUSS_CONG_LIB='1';process.env.QR_FLOOR_LIB='1';
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
const {F}=await import('./floor-sum.mjs')
const {folded}=await import('./gauss-fold.mjs')
await import('./gauss-congruence.mjs')
const [p,a,l,t,b,c,d,e,f,g,i,j,r,r0,x,y,n,z,k,u,v,Z,K,U,V,z0,k0,u0,v0,q,h,j0,x0,h0,h1,h2,h3,h4,h5,h6,h7]=vars('prime coefficient half oddHalf idxCode idxStride liftCode liftStride idCode idStride i j residue other x y n z k u v Z K U V z0 k0 u0 v0 q h j0 x0 h0 h1 h2 h3 h4 h5 h6 h7')
const common=[Pr(p),eq(p,s(add(l,l))),neg(dvd(p,a)),eq(a,s(add(t,t)))]
const fold=folded(p,a,l)
const H=i=>{const [r]=vars('residue');return exists([r],and(R(mul(a,s(i)),p,r),lt(l,r)))}
const Cnt=(n,k)=>count(H,n,k)
const L=(i,x)=>{const [j]=vars('foldIndex');return exists([j],and(E(b,c,i,j),eq(x,s(j))))}
const I=(i,x)=>eq(x,s(i))
const mod1=(x,h)=>witnesses([0,h],via(x,'ring',s(add(h,h)),'hyp','ring'))
const mpA=mod1(a,t),mpP=mod1(p,l)
const mulMod=(x,y,X,Y,h,k)=>apply('nat_mod_eq_mul',[2,x,y,X,Y],[h,k])
const addMod=(x,y,X,Y,h,k)=>apply('nat_mod_eq_add',[2,x,y,X,Y],[h,k])
const qIdentity=apply('quot_rem_identity',[mul(a,s(i)),p,q,r])
const aMul=changeM(2,mul(a,s(i)),s(i),mul(a,s(i)),mul(1,s(i)),mulMod(a,1,s(i),s(i),mpA,use('nat_mod_eq_refl',2,s(i))))
const pMul=changeM(2,mul(p,q),q,mul(p,q),mul(1,q),mulMod(p,1,q,q,mpP,use('nat_mod_eq_refl',2,q)))
const modQuotRem=mtrans(2,s(i),mul(a,s(i)),add(q,r),msym(2,mul(a,s(i)),s(i),aMul),
 change(t=>M(2,t,add(q,r)),add(mul(p,q),r),mul(a,s(i)),qIdentity,addMod(mul(p,q),q,r,r,pMul,use('nat_mod_eq_refl',2,r))))
const fparts=(i,j,r)=>[R(mul(a,s(i)),p,r),imp(le(r,l),eq(r,s(j))),imp(lt(l,r),eq(add(r,s(j)),p))]
const rowGoal=high=>M(2,s(i),high?add(add(q,s(j)),1):add(q,s(j)))
const lowEq=mp(le(r,l),'hyp')
const highEq=mp(lt(l,r),'hyp')
const highWitness=witness(r,both('hyp','hyp'))
const lowNot=intro(obtain(r0,and(R(mul(a,s(i)),p,r0),lt(l,r0)),'hyp',unpack([R(mul(a,s(i)),p,r0),lt(l,r0)],'hyp',
 conflict(l,r,change(h=>lt(l,h),r0,r,apply('remainder_unique',[mul(a,s(i)),p,r0,r]),'hyp'),'hyp'))))
const highModR=mtrans(2,add(r,s(j)),p,add(add(s(j),1),s(j)),sameMod(2,add(r,s(j)),p,highEq),
 mtrans(2,p,1,add(add(s(j),1),s(j)),mpP,witnesses([s(j),0],'ring')))
const highResidue=apply('nat_mod_eq_add_right_cancel_prime',[2,r,add(s(j),1),s(j)],[highModR])
const highRow=mtrans(2,s(i),add(q,r),add(add(q,s(j)),1),modQuotRem,
 change(t=>M(2,add(q,r),t),add(q,add(s(j),1)),add(add(q,s(j)),1),'ring',addMod(q,q,r,add(s(j),1),use('nat_mod_eq_refl',2,q),highResidue)))
const lowRow=change(t=>M(2,s(i),add(q,t)),r,s(j),lowEq,modQuotRem)
const rowProof=cases(and(imp(H(i),rowGoal(true)),imp(neg(H(i)),rowGoal(false))),le(r,l),
 both(intro(absurd(mp(H(i),lowNot,'hyp'))),intro(lowRow)),
 have(lt(l,r),notLe(r,l),both(intro(highRow),intro(absurd(mp(H(i),'hyp',highWitness))))))
lemma('scope_qr_eisenstein_row',[p,a,l,t,i,j,q],[...common,fold(i,j),Q(mul(a,s(i)),p,q)],and(imp(H(i),rowGoal(true)),imp(neg(H(i)),rowGoal(false))),
 obtain(r,conj(...fparts(i,j,r)),'hyp',unpack(fparts(i,j,r),'hyp',rowProof)))

const hh=[...common,valid(fold,b,c,l),valid(L,d,e,l),valid(I,f,g,l)]
const hs=(n,Z,K,U,V)=>[le(n,l),F(p,a,n,Z),Cnt(n,K),SF(f,g,n,U),SF(d,e,n,V)]
const goal=(Z,K,U,V)=>M(2,U,add(add(Z,V),K))
const prop=n=>every([Z,K,U,V],impl(...hs(n,Z,K,U,V),goal(Z,K,U,V)))
const floorAt0=apply('scope_qr_floor_unique',[p,a,0,Z,0],['hyp',use('scope_qr_floor_start',p,a)])
const base=gens([Z,K,U,V],intros(5,rw(Z,0,floorAt0,rw(K,0,apply('scope_qr_gauss_high_count_at_zero',[p,a,l,K]),rw(U,0,apply('array_sum_zero',[f,g,U]),rw(V,0,apply('array_sum_zero',[d,e,V]),sameMod(2,0,add(add(0,0),0),'ring')))))))
const ih=invoke([h0,h1,h2,h3],hs(n,h0,h1,h2,h3),goal(h0,h1,h2,h3),[z0,k0,u0,v0],[weaken(n,l),'hyp','hyp','hyp','hyp'])
const floorNext=apply('scope_qr_floor_step',[p,a,n,z0,add(z0,q)],['hyp',witness(q,both(change(t=>Q(t,p,q),mul(a,s(n)),mul(s(n),a),'ring','hyp'),'rfl'))])
const floorEq=apply('scope_qr_floor_unique',[p,a,s(n),Z,add(z0,q)],['hyp',floorNext])
const countResult=apply('scope_qr_gauss_high_count_at_succ',[p,a,l,n,k0,K])
const row=apply('scope_qr_eisenstein_row',[p,a,l,t,n,j,q],['hyp','hyp','hyp','hyp',readValid(fold,b,c,l,n,j),'hyp'])
const idEq=readValid(I,f,g,l,n,y)
const advance=high=>{
 const kV=high?s(k0):k0
 const kEq=mp(high?H(n):neg(H(n)),high?left(imp(neg(H(n)),eq(K,k0)),countResult):right(imp(H(n),eq(K,s(k0))),countResult))
 const rowVal=high?add(add(q,s(j)),1):add(q,s(j))
 const rowRel=mp(high?H(n):neg(H(n)),high?left(imp(neg(H(n)),M(2,s(n),add(q,s(j)))),row):right(imp(H(n),M(2,s(n),add(add(q,s(j)),1))),row))
 const relation=addMod(u0,add(add(z0,v0),k0),s(n),rowVal,ih,rowRel)
 const final=changeM(2,add(u0,s(n)),add(add(add(z0,q),add(v0,s(j))),kV),add(u0,s(n)),add(add(add(z0,v0),k0),rowVal),relation)
 return rw(Z,add(z0,q),floorEq,rw(K,kV,kEq,rw(U,add(u0,y),'hyp',rw(V,add(v0,x),'hyp',rw(y,s(n),idEq,rw(x,s(j),'hyp',final))))))
}
const step=gens([Z,K,U,V],intros(5,
 obtain(z0,F(p,a,n,z0),use('scope_qr_floor_total',p,a,n),obtain(q,Q(mul(a,s(n)),p,q),use('quotient_total',mul(a,s(n)),p),
 obtain(k0,Cnt(n,k0),use('scope_qr_gauss_high_count_total',p,a,l,n),peel('array_sum',[f,g],cells(f,g),n,U,u0,y,peel('array_sum',[d,e],cells(d,e),n,V,v0,x,
 obtain(j,and(E(b,c,n,j),eq(x,s(j))),readValid(L,d,e,l,n,x),unpack([E(b,c,n,j),eq(x,s(j))],'hyp',cases(goal(Z,K,U,V),H(n),advance(true),advance(false)))))))))))
lemma('scope_qr_eisenstein_prefix',[p,a,l,t,b,c,d,e,f,g],hh,all(n,prop(n)),induct(n,base,step))
const full=[...common,F(p,a,l,z),Cnt(l,k)]
const pref=invoke([h0,h1,h2,h3],hs(l,h0,h1,h2,h3),goal(h0,h1,h2,h3),[z,k,u,v],[refl(l),'hyp','hyp','hyp','hyp'],
 spec(n,prop(n),l,apply('scope_qr_eisenstein_prefix',[p,a,l,t,b,c,d,e,f,g])))
const permEq=invoke([h0,h1,h2,h3,h4,h5,h6,h7],[permutation(h4,h5,l),reorder(h0,h1,h2,h3,h4,h5,l),SF(h0,h1,l,h6),SF(h2,h3,l,h7)],eq(h6,h7),[f,g,d,e,b,c,u,v],['hyp',apply('scope_qr_gauss_reorder',[b,c,d,e,f,g,l]),'hyp','hyp'],
 spec(n,permGoal(n),l,use('qr_sum_array_sum_permutation')))
const step1=apply('nat_mod_eq_add_left_cancel_prime',[2,0,add(z,k),v],[changeM(2,add(v,0),add(v,add(z,k)),u,add(add(z,v),k),pref,rw(u,v,permEq,'ring'),'ring')])
const zeroM=mtrans(2,add(z,k),0,add(k,k),msym(2,0,add(z,k),step1),witnesses([k,0],'ring'))
const final=apply('nat_mod_eq_add_right_cancel_prime',[2,z,k,k],[zeroM])
const complete=obtainAll([b,c],and(valid(fold,b,c,l),permutation(b,c,l)),apply('scope_qr_gauss_fold_permutation',[p,a,l]),unpack([valid(fold,b,c,l),permutation(b,c,l)],'hyp',
 obtainAll([d,e],valid(L,d,e,l),use('scope_qr_gauss_lift_table',b,c,l),obtainAll([f,g],valid(I,f,g,l),use('scope_qr_gauss_id_table',l),
 obtain(u,SF(f,g,l,u),use('array_sum_total',f,g,l),obtain(v,SF(d,e,l,v),use('array_sum_total',d,e,l),final))))))
lemma('scope_qr_eisenstein_parity',[p,a,l,t,z,k],full,M(2,z,k),complete)
await finish(process.argv[2]??'scope_qr_eisenstein_parity','.work/quadratic-reciprocity')
