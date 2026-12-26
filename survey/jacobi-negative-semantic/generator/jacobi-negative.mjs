import '../../tools/proofs.mjs'
import fs from 'node:fs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {entry as Cell,cells,prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {modEq as M,remainder as R} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred,plusLt} from '../../tools/order.mjs'
import {msym,mtrans,changeM,sameMod} from '../../tools/modular.mjs'
import {product,multiply,peelProduct} from '../../tools/product.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_TERMINAL_LIB='1';process.env.JACOBI_SIGN_LIB='1';process.env.LEGENDRE_RESIDUE_LIB='1';process.env.SIGNED_JACOBI_LIB='1';process.env.JACOBI_LIST_LIB='1';process.env.JACOBI_SUPP_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
const {S,J,Good:AllGood}=await import('./jacobi-signed-mul.mjs')
const {Good}=await import('./jacobi-list-products.mjs')
const {C,fav,modeNegOne}=await import('./jacobi-supplements.mjs')
const [a,A,b,B,c,d,n,p,x,y,z,w,u,v0,h0,h1,h2,h3,h4,h5,h6,h7,h8]=vars('a A b B c d n p x y z w u v h0 h1 h2 h3 h4 h5 h6 h7 h8')
function lift(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,lift(a[0],[x,...ctx]))}return [op,...a.map(x=>lift(x,ctx))]}
const raw=path=>JSON.parse(fs.readFileSync(new URL(path,import.meta.url),'utf8'))
const SuppRaw=raw('jacobi-supp-release/survey/jacobi-supplementary-semantic/evidence/full-target.json')
const Supp=lift(SuppRaw),Beta=lift(SuppRaw[1])
const Signed=lift(raw('legendre-residue-release/survey/legendre-signed-laws-semantic/evidence/full-target.json'))
const SignedJacobi=lift(raw('jacobi-signed-release/survey/jacobi-signed-mul-semantic/evidence/full-target.json'))
const F=(c,d,n,z)=>product(cells(c,d),n,z)
const tail=(f,k)=>k===0?f:tail(f[2],k-1)
const projection=(f,k)=>k===0?left(lift(f[2])):projection(f[2],k-1) // only metadata, actual nested below
function proj(raw,k,proof='hyp') {
 if(k===0)return left(lift(raw[2]),proof)
 return proj(raw[2],k-1,right(lift(raw[1]),proof))
}
const Prime=proj(SuppRaw,1)
const Fold=proj(SuppRaw,4)
const primeRow=(p,z)=>[Pr(p),neg(eq(p,2)),S(p,0,1,z)]
const foldHs=(c,d,n,v0,z,w)=>[Good(c,d,n),F(c,d,n,v0),J(0,1,c,d,n,z),C(modeNegOne,v0,w)]
const primeVal=invoke([h0,h1],primeRow(h0,h1),C(modeNegOne,h0,h1),[p,u],[],Prime)
const eqChar=(p,u,w)=>cases(eq(u,w),fav(modeNegOne,p),
 via(1,mp(fav(modeNegOne,p),left(imp(neg(fav(modeNegOne,p)),eq(u,2)))),sym(mp(fav(modeNegOne,p),left(imp(neg(fav(modeNegOne,p)),eq(w,2)))))),
 via(2,mp(neg(fav(modeNegOne,p)),right(imp(fav(modeNegOne,p),eq(u,1)))),sym(mp(neg(fav(modeNegOne,p)),right(imp(fav(modeNegOne,p),eq(w,1)))))))
const pMul=apply('scope_signed_jacobi_row_mul',[p,0,1,a,A,u,x,y],['hyp','hyp','hyp','hyp',
 change(t=>S(p,t,add(mul(0,A),mul(1,a)),y),A,add(mul(0,a),mul(1,A)),'ring',change(t=>S(p,A,t,y),a,add(mul(0,A),mul(1,a)),'ring','hyp'))])
const pGoal=M(3,y,mul(w,x))
const primeNeg=obtain(u,S(p,0,1,u),use('scope_signed_jacobi_row_total',p,0,1),
 have(C(modeNegOne,p,u),primeVal,have(eq(u,w),eqChar(p,u,w),changeM(3,y,mul(w,x),y,mul(u,x),pMul,'rfl',rw(u,w,'hyp','ring')))))
lemma('scope_signed_legendre_neg',[p,a,A,x,y,w],[Supp,Signed,Pr(p),neg(eq(p,2)),S(p,a,A,x),S(p,A,a,y),C(modeNegOne,p,w)],pGoal,primeNeg)

const goodAll=gens([p,b],intros(2,left(neg(eq(b,2)),invoke([h0,h1],[lt(h0,n),Cell(c,d,h0,h1)],and(Pr(h1),neg(eq(h1,2))),[p,b]))))
const jHs=(a,A,b,B,c,d,n,x,y,z)=>[AllGood(c,d,n),J(a,A,c,d,n,x),J(b,B,c,d,n,y),J(add(mul(a,b),mul(A,B)),add(mul(a,B),mul(A,b)),c,d,n,z)]
const jMul=invoke([h0,h1,h2,h3,h4,h5,h6,h7,h8,z],jHs(h0,h1,h2,h3,h4,h5,h6,h7,h8,z),M(3,z,mul(h7,h8)),[0,1,a,A,c,d,n,u,x,y],
 [goodAll,'hyp','hyp',change(t=>J(t,add(mul(0,A),mul(1,a)),c,d,n,y),A,add(mul(0,a),mul(1,A)),'ring',change(t=>J(A,t,c,d,n,y),a,add(mul(0,A),mul(1,a)),'ring','hyp'))])
const fCall=invoke([h0,h1,h2,h3,h4,h5],foldHs(h0,h1,h2,h3,h4,h5),M(3,h4,h5),[c,d,n,v0,u,w],[],Fold)
const jNeg=obtain(u,J(0,1,c,d,n,u),use('scope_signed_jacobi_product_total',0,1,c,d,n),
 mtrans(3,y,mul(u,x),mul(w,x),jMul,apply('nat_mod_eq_mul_right',[3,u,w,x],[fCall])))
lemma('scope_signed_jacobi_neg',[a,A,c,d,n,v0,x,y,w],[Supp,SignedJacobi,Good(c,d,n),F(c,d,n,v0),J(a,A,c,d,n,x),J(A,a,c,d,n,y),C(modeNegOne,v0,w)],M(3,y,mul(w,x)),jNeg)
const primeFull=every([p,a,A,x,y,w],impl(Pr(p),neg(eq(p,2)),S(p,a,A,x),S(p,A,a,y),C(modeNegOne,p,w),pGoal))
const jacobiFull=every([a,A,c,d,n,v0,x,y,w],impl(Good(c,d,n),F(c,d,n,v0),J(a,A,c,d,n,x),J(A,a,c,d,n,y),C(modeNegOne,v0,w),M(3,y,mul(w,x))))
lemma('scope_signed_jacobi_neg_bundle',[],[Supp,Signed,SignedJacobi],conj(Beta,primeFull,jacobiFull),pack(proj(SuppRaw,0),
 gens([p,a,A,x,y,w],intros(5,apply('scope_signed_legendre_neg',[p,a,A,x,y,w]))),
 gens([a,A,c,d,n,v0,x,y,w],intros(5,apply('scope_signed_jacobi_neg',[a,A,c,d,n,v0,x,y,w])))))
await finish(process.argv[2]??'scope_signed_jacobi_neg_bundle','.work/quadratic-reciprocity')
