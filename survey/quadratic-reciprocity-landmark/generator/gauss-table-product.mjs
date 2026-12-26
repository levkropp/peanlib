// Turn the signed-min zero-based index permutation into a factorial-product
// equality using the already verified PA array deletion/reordering proof.
import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {entry as E,cells} from '../../tools/sequence.mjs'
import {factorial as F} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred} from '../../tools/order.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {tabulate,tabulated,valid,readValid} from '../../tools/tabulate.mjs'
import {permutation,permParts} from '../../tools/permutation.mjs'
import {mapsInto,maps} from '../../tools/finite.mjs'
import {peelProduct} from '../../tools/product.mjs'
import {stepFact,factValue} from '../../tools/fact.mjs'
import {sameFact} from '../../tools/recursion.mjs'
import {PF,reorder,permGoal} from './euler-permutation-support.mjs'
process.env.EULER_SIGMA_LIB='1'
const {finish,formula}=await import('../euclid-euler/sigma-traces.mjs')
const [b,c,d,e,f,g,l,n,i,j,x,y,z,u,w,z0,j0,x0,h,k]=vars('indexCode indexStride liftCode liftStride idCode idStride L n i j x y z u w z0 j0 x0 h k')
const lift=(b,c)=>(i,x)=>{const [j]=vars('foldIndex');return exists([j],and(E(b,c,i,j),eq(x,s(j))))}
const L=lift(b,c),I=(i,x)=>eq(x,s(i))
tabulate('scope_qr_gauss_lift_tab',[b,c],L)
tabulate('scope_qr_gauss_id_tab',[],I)
const liftTotal=gen(i,intro(obtain(j,E(b,c,i,j),readEntry(b,c,i),witness(s(j),witness(j,both('hyp','rfl'))))))
const idTotal=gen(i,intro(witness(s(i),'rfl')))
lemma('scope_qr_gauss_lift_table',[b,c,l],[],exists([d,e],valid(L,d,e,l)),tabulated('scope_qr_gauss_lift_tab',[b,c],L,l,liftTotal))
lemma('scope_qr_gauss_id_table',[l],[],exists([f,g],valid(I,f,g,l)),tabulated('scope_qr_gauss_id_tab',[],I,l,idTotal))
const prop=n=>all(z,impl(le(n,l),PF(f,g,n,z),F(n,z)))
const base=gen(z,intros(2,factValue(0,1,z,sym(apply('array_product_zero',[f,g,z])),use('factorial_start'))))
const ih=invoke([z0],[le(n,l),PF(f,g,n,z0)],F(n,z0),[x],[weaken(n,l),'hyp'])
const own=readValid(I,f,g,l,n,y,'hyp','hyp')
const step=gen(z,intros(2,peelProduct('array_product',[f,g],cells(f,g),n,z,x,y,
 have(eq(y,s(n)),own,have(F(n,x),ih,
 factValue(s(n),mul(s(n),x),z,via(mul(x,y),rw(y,s(n),'hyp','ring'),sym()),stepFact(n,x)))))))
lemma('scope_qr_gauss_id_factorial',[f,g,l],[valid(I,f,g,l)],all(n,prop(n)),induct(n,base,step))
const reorderProof=gens([i,j,x],intros(3,
 obtain(j0,and(E(b,c,i,j0),eq(x,s(j0))),readValid(L,d,e,l,i,x),unpack([E(b,c,i,j0),eq(x,s(j0))],'hyp',
 have(eq(j0,j),sameEntry(b,c,i,j0,j),obtain(y,E(f,g,j,y),readEntry(f,g,j),
 have(eq(y,s(j)),readValid(I,f,g,l,j,y,maps(b,c,l,l,i,j),'hyp'),change(t=>E(f,g,j,t),y,x,via(s(j),'hyp',s(j0),congr(k,s(k),j,j0,sym()),sym()),'hyp'))))))))
const fs=[permutation(b,c,l),valid(L,d,e,l),valid(I,f,g,l)]
lemma('scope_qr_gauss_reorder',[b,c,d,e,f,g,l],fs,reorder(f,g,d,e,b,c,l),unpack(permParts(b,c,l),'hyp',reorderProof))
const [b0,c0,d0,e0,f0,g0,x1,y1]=vars('permb permc permd perme permf permg permx permy')
const permEq=invoke([f0,g0,d0,e0,b0,c0,x1,y1],[permutation(b0,c0,l),reorder(f0,g0,d0,e0,b0,c0,l),PF(f0,g0,l,x1),PF(d0,e0,l,y1)],eq(x1,y1),[f,g,d,e,b,c,x,y],['hyp',apply('scope_qr_gauss_reorder',[b,c,d,e,f,g,l]),'hyp','hyp'],spec(n,permGoal(n),l,use('euler_array_product_permutation')))
const factSource=invoke([z0],[le(l,l),PF(f,g,l,z0)],F(l,z0),[x],[refl(l),'hyp'],spec(n,prop(n),l,apply('scope_qr_gauss_id_factorial',[f,g,l])))
const productFact=obtainAll([f,g],valid(I,f,g,l),use('scope_qr_gauss_id_table',l),obtain(x,PF(f,g,l,x),use('array_product_total',f,g,l),have(eq(x,y),permEq,change(t=>F(l,t),x,y,'hyp',factSource))))
lemma('scope_qr_gauss_lift_product',[b,c,d,e,l,y],[permutation(b,c,l),valid(L,d,e,l),PF(d,e,l,y)],F(l,y),productFact)
if(!process.env.QR_TABLE_PRODUCT_LIB)await finish(process.argv[2]??'scope_qr_gauss_lift_product','.work/quadratic-reciprocity')
