import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {entry as E,cells,prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {factorial as F,power as Pow,remainder as R,modEq as M,coprime as C} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred} from '../../tools/order.mjs'
import {addRightCan} from '../../tools/divisibility.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {tabulate,tabulated,valid,readValid} from '../../tools/tabulate.mjs'
import {permutation,permParts} from '../../tools/permutation.mjs'
import {peelProduct,product} from '../../tools/product.mjs'
import {readPower,readFact,sameFact,samePower} from '../../tools/recursion.mjs'
import {sameR} from '../../tools/division.mjs'
import {sameRemainder} from '../../tools/mod-order.mjs'
import {msym,mtrans,changeM,sameMod} from '../../tools/modular.mjs'
import {count} from '../../tools/count-graph.mjs'
import {declareCount} from '../../tools/counting.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_GAUSS_FOLD_LIB='1';process.env.QR_TABLE_PRODUCT_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
const {folded}=await import('./gauss-fold.mjs')
await import('./gauss-table-product.mjs')
const [p,a,l,b,c,d,e,n,k,x,y,z,u,v,w,r,t,i,j,K,X,Y,Z,W,V,z0,k0,w0,u0,v0,h,h0,h1,h2,h3,h4,h5]=vars('p coefficient half idxCode idxStride prodCode prodStride n k x y z u v w residue t i j K X Y Z W V z0 k0 w0 u0 v0 h h0 h1 h2 h3 h4 h5')
const common=[Pr(p),eq(p,s(add(l,l))),neg(dvd(p,a))]
const B=add(l,l)
const fold=folded(p,a,l)
const H=i=>{const [r]=vars('r');return exists([r],and(R(mul(a,s(i)),p,r),lt(l,r)))}
const Cnt=(n,k)=>count(H,n,k)
declareCount('scope_qr_gauss_high_count',[p,a,l],H)
const foldParts=(i,x,r)=>[R(mul(a,s(i)),p,r),imp(le(r,l),eq(r,s(x))),imp(lt(l,r),eq(add(r,s(x)),p))]
const lowEq=(i,x,r)=>mp(le(r,l),'hyp')
const highEq=(i,x,r)=>mp(lt(l,r),'hyp')
const modLow=M(p,mul(a,s(i)),s(x)),modHigh=M(p,mul(a,s(i)),mul(B,s(x)))
const remToVal=msym(p,r,mul(a,s(i)),sameRemainder(mul(a,s(i)),p,r))
const lowMod=change(t=>M(p,mul(a,s(i)),t),r,s(x),lowEq(i,x,r),remToVal)
const highEqBalance=addRightCan(add(r,mul(p,x)),mul(B,s(x)),s(x),
 via(add(add(r,s(x)),mul(p,x)),'ring',add(p,mul(p,x)),congr(t,add(t,mul(p,x)),add(r,s(x)),p,highEq(i,x,r)),mul(p,s(x)),'ring',mul(s(B),s(x)),congr(t,mul(t,s(x)),p,s(B),'hyp'),'ring'))
const highM=mtrans(p,mul(a,s(i)),r,mul(B,s(x)),remToVal,witnesses([x,0],via(mul(B,s(x)),highEqBalance,'ring')))
const highWitness=witness(r,both('hyp','hyp'))
const lowNot=intro(obtain(t,and(R(mul(a,s(i)),p,t),lt(l,t)),'hyp',unpack([R(mul(a,s(i)),p,t),lt(l,t)],'hyp',
 conflict(l,r,change(h=>lt(l,h),t,r,apply('remainder_unique',[mul(a,s(i)),p,t,r]),'hyp'),'hyp'))))
const rowProof=cases(and(imp(H(i),modHigh),imp(neg(H(i)),modLow)),le(r,l),
 both(intro(absurd(mp(H(i),lowNot,'hyp'))),intro(lowMod)),
 have(lt(l,r),notLe(r,l),both(intro(highM),intro(absurd(mp(H(i),'hyp',highWitness))))))
lemma('scope_qr_gauss_row',[p,a,l,i,x],[...common,lt(i,l),fold(i,x)],and(imp(H(i),modHigh),imp(neg(H(i)),modLow)),
 obtain(r,conj(...foldParts(i,x,r)),'hyp',unpack(foldParts(i,x,r),'hyp',rowProof)))

const lift=(b,c)=>(i,x)=>{const [j]=vars('foldIndex');return exists([j],and(E(b,c,i,j),eq(x,s(j))))}
const L=lift(b,c),PF=(d,e,n,z)=>product(cells(d,e),n,z)
const pre=[...common,valid(fold,b,c,l),valid(L,d,e,l)]
const prefixHs=(n,z,k,w,u,v)=>[le(n,l),Pow(a,n,z),Cnt(n,k),Pow(B,k,w),F(n,u),PF(d,e,n,v)]
const goal=(z,w,u,v)=>M(p,mul(z,u),mul(w,v))
const prop=n=>every([Z,K,W,V,X],impl(...prefixHs(n,Z,K,W,V,X),goal(Z,W,V,X)))
const base=gens([Z,K,W,V,X],intros(6,
 rw(Z,1,apply('power_at_zero',[a,Z]),rw(V,1,apply('factorial_at_zero',[V]),rw(X,1,apply('array_product_zero',[d,e,X]),
 rw(W,1,apply('power_at_zero',[B,W],[change(t=>Pow(B,t,W),K,0,apply('scope_qr_gauss_high_count_at_zero',[p,a,l,K]),'hyp')]),sameMod(p,mul(1,1),mul(1,1),'rfl')))))))
const ih=invoke([h0,h1,h2,h3,h4],prefixHs(n,h0,h1,h2,h3,h4),goal(h0,h2,h3,h4),[z0,k0,w0,u0,v0],[weaken(n,l),'hyp','hyp','hyp','hyp','hyp'])
const zEq=apply('power_at_succ',[a,n,z0,Z])
const fEq=apply('factorial_at_succ',[n,u0,V])
const countResult=apply('scope_qr_gauss_high_count_at_succ',[p,a,l,n,k0,K])
const row=apply('scope_qr_gauss_row',[p,a,l,n,j],['hyp','hyp','hyp','hyp',readValid(fold,b,c,l,n,j)])
const modRhs=high=>high?mul(B,s(j)):s(j)
const combine=high=>{
 const nex=high?eq(K,s(k0)):eq(K,k0)
 const kEq=mp(high?H(n):neg(H(n)),high?left(imp(neg(H(n)),eq(K,k0)),countResult):right(imp(H(n),eq(K,s(k0))),countResult))
 const wEq=high?apply('power_at_succ',[B,k0,w0,W],['hyp',change(t=>Pow(B,t,W),K,s(k0),kEq,'hyp')]):
 samePower(B,k0,W,w0,change(t=>Pow(B,t,W),K,k0,kEq,'hyp'),'hyp')
 const Wval=high?mul(w0,B):w0
 const pair=apply('nat_mod_eq_mul',[p,mul(z0,u0),mul(w0,v0),mul(a,s(n)),modRhs(high)],[
   ih,mp(high?H(n):neg(H(n)),high?left(imp(neg(H(n)),M(p,mul(a,s(n)),s(j))),row):right(imp(H(n),M(p,mul(a,s(n)),mul(B,s(j)))),row))])
 const congr=changeM(p,mul(mul(z0,a),mul(s(n),u0)),mul(Wval,mul(v0,s(j))),mul(mul(z0,u0),mul(a,s(n))),mul(mul(w0,v0),modRhs(high)),pair)
 return rw(Z,mul(z0,a),zEq,rw(V,mul(s(n),u0),fEq,rw(X,mul(v0,x),'hyp',rw(x,s(j),'hyp',rw(W,Wval,wEq,congr)))))
}
const step=gens([Z,K,W,V,X],intros(6,
 readPower(a,n,z0,obtain(k0,Cnt(n,k0),use('scope_qr_gauss_high_count_total',p,a,l,n),
 readPower(B,k0,w0,readFact(n,u0,peelProduct('array_product',[d,e],cells(d,e),n,X,v0,x,
 obtain(j,and(E(b,c,n,j),eq(x,s(j))),readValid(L,d,e,l,n,x),unpack([E(b,c,n,j),eq(x,s(j))],'hyp',cases(goal(Z,W,V,X),H(n),combine(true),combine(false)))))))))))
lemma('scope_qr_gauss_cong_prefix',[p,a,l,b,c,d,e],pre,all(n,prop(n)),induct(n,base,step))

const full=[...common,Pow(a,l,z),Cnt(l,k),Pow(B,k,w)]
const prefix=invoke([Z,K,W,V,X],prefixHs(l,Z,K,W,V,X),goal(Z,W,V,X),[z,k,w,u,v],[refl(l),'hyp','hyp','hyp','hyp','hyp'],
 spec(n,prop(n),l,apply('scope_qr_gauss_cong_prefix',[p,a,l,b,c,d,e])))
const factV=apply('scope_qr_gauss_lift_product',[b,c,d,e,l,v])
const factEq=sameFact(l,v,u,factV,'hyp')
const halfLt=change(t=>lt(l,t),s(add(l,l)),p,sym(),witness(l,'ring'))
const copF=invoke([h],[F(l,h)],C(p,h),[u],['hyp'],apply('nat_prime_coprime_factorial_of_lt',[p,l],['hyp',halfLt]))
const reduced=changeM(p,mul(u,z),mul(u,w),mul(z,u),mul(w,v),prefix,'ring',rw(v,u,factEq,'ring'))
const cancelFinal=apply('mod_eq_cancel_coprime',[p,z,w,u],[copF,reduced])
const complete=obtainAll([b,c],and(valid(fold,b,c,l),permutation(b,c,l)),apply('scope_qr_gauss_fold_permutation',[p,a,l]),unpack([valid(fold,b,c,l),permutation(b,c,l)],'hyp',
 obtainAll([d,e],valid(L,d,e,l),use('scope_qr_gauss_lift_table',b,c,l),readFact(l,u,obtain(v,PF(d,e,l,v),use('array_product_total',d,e,l),cancelFinal)))))
lemma('scope_qr_gauss_power_congruence',[p,a,l,z,k,w],full,M(p,z,w),complete)
if(!process.env.QR_GAUSS_CONG_LIB)await finish(process.argv[2]??'scope_qr_gauss_power_congruence','.work/quadratic-reciprocity')
