import '../../tools/proofs.mjs'
import fs from 'node:fs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {entry as Cell,cells,prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {quotient as Q,remainder as R,modEq as M,even as Ev,power as Pow} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred,plusLt} from '../../tools/order.mjs'
import {forward,reverse,iff,addRightCan,dvdLE,pos} from '../../tools/divisibility.mjs'
import {msym,mtrans,changeM,sameMod} from '../../tools/modular.mjs'
import {oneMod,toMod,fromMod} from '../../tools/parity.mjs'
import {product,multiply,peelProduct,uniqueProduct} from '../../tools/product.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_TERMINAL_LIB='1';process.env.JACOBI_SIGN_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
const {L,E}=await import('./jacobi-sign.mjs')
const [a,b,c,d,n,i,p,q,r,x,y,z,u,v0,w,x0,x1,y0,y1,z0,z1,h0,h1,h2,h3]=vars('a b code stride n i p q r x y z u v w x0 x1 y0 y1 z0 z1 h0 h1 h2 h3')
function lift(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,lift(a[0],[x,...ctx]))}return [op,...a.map(x=>lift(x,ctx))]}
const Euler=lift(JSON.parse(fs.readFileSync(new URL('euler-prior-formula.json',import.meta.url),'utf8')))
const QR=lift(JSON.parse(fs.readFileSync(new URL('qr-formal-release/survey/quadratic-reciprocity-landmark/evidence/full-target.json',import.meta.url),'utf8')))
export const Row=(a,c,d)=>(i,x)=>{const [p]=vars('factor');return ex(p,and(Cell(c,d,i,p),L(p,a,x)))}
export const J=(a,c,d,n,z)=>product(Row(a,c,d),n,z)
export const F=(c,d,n,z)=>product(cells(c,d),n,z)
export const Good=(c,d,n)=>{const [i,p]=vars('i factor');return every([i,p],impl(lt(i,n),Cell(c,d,i,p),and(Pr(p),neg(eq(p,2)))))}
const openRow=(a,c,d,i,x,p,body)=>obtain(p,and(Cell(c,d,i,p),L(p,a,x)),'hyp',unpack([Cell(c,d,i,p),L(p,a,x)],'hyp',body))
const totalAt=i=>obtain(p,Cell(c,d,i,p),readEntry(c,d,i),obtain(z,L(p,a,z),use('scope_jacobi_l_total',p,a),witness(z,witness(p,both('hyp','hyp')))))
const uniqueAt=(i,x,y)=>openRow(a,c,d,i,x,p,openRow(a,c,d,i,y,q,
 have(L(p,a,y),change(t=>L(t,a,y),q,p,sameEntry(c,d,i,q,p),'hyp'),apply('scope_jacobi_l_unique',[p,a,x,y]))))
multiply('scope_jacobi_product',[a,c,d],Row(a,c,d),totalAt,uniqueAt)
const goodAt=(c,d,n,i,p,p1='hyp',p2='hyp',h='hyp')=>invoke([h0,h1],[lt(h0,n),Cell(c,d,h0,h1)],and(Pr(h1),neg(eq(h1,2))),[i,p],[p1,p2],h)
const goodPrefix=gens([i,p],intros(2,goodAt(c,d,s(n),i,p,ltLe(i,n,s(n),'hyp',use('le_succ',n)))))
lemma('scope_jacobi_good_prefix',[c,d,n],[Good(c,d,s(n))],Good(c,d,n),goodPrefix)
const lastGood=goodAt(c,d,s(n),n,p,refl(s(n)))
const peelJ=(a,c,d,n,z,x,y,body)=>peelProduct('scope_jacobi_product',[a,c,d],Row(a,c,d),n,z,x,y,body)
const peelF=(c,d,n,z,x,y,body)=>peelProduct('array_product',[c,d],cells(c,d),n,z,x,y,body)
const baseOdd=gen(z,intros(2,
 change(t=>oneMod(t),1,z,sym(apply('array_product_zero',[c,d,z])),fromMod(1,2,1,use('nat_mod_eq_refl',2,1)))))
const propOdd=n=>all(z,impl(Good(c,d,n),F(c,d,n,z),oneMod(z)))
const oldOdd=invoke([h0],[Good(c,d,n),F(c,d,n,h0)],oneMod(h0),[u],[apply('scope_jacobi_good_prefix',[c,d,n]),'hyp'])
const pOdd=reverse(oneMod(p),neg(eq(p,2)),apply('nat_prime_mod_two_eq_one_iff_ne_two',[p]))
const oddNext=change(t=>oneMod(t),mul(u,p),z,sym(),apply('nat_odd_mul_odd',[u,p],[oldOdd,pOdd]))
const stepOdd=gen(z,intros(2,peelF(c,d,n,z,u,p,unpack([Pr(p),neg(eq(p,2))],lastGood,oddNext))))
lemma('scope_jacobi_product_odd',[c,d],[],all(n,propOdd(n)),induct(n,baseOdd,stepOdd))
const oneProp=n=>all(z,impl(Good(c,d,n),J(1,c,d,n,z),eq(z,1)))
const oneBase=gen(z,intros(2,apply('scope_jacobi_product_zero',[1,c,d,z])))
const oneIH=invoke([h0],[Good(c,d,n),J(1,c,d,n,h0)],eq(h0,1),[u],[apply('scope_jacobi_good_prefix',[c,d,n]),'hyp'])
const oneNext=openRow(1,c,d,n,v0,p,unpack([Pr(p),neg(eq(p,2))],lastGood,
 via(mul(u,v0),'hyp',rw(u,1,oneIH,rw(v0,1,apply('scope_jacobi_l_one',[p,v0]),'ring')))))
const oneStep=gen(z,intros(2,peelJ(1,c,d,n,z,u,v0,oneNext)))
lemma('scope_jacobi_product_one_left',[c,d],[],all(n,oneProp(n)),induct(n,oneBase,oneStep))
const prod=mul(a,b)
const jmHs=(n,x,y,z)=>[Good(c,d,n),J(a,c,d,n,x),J(b,c,d,n,y),J(prod,c,d,n,z)]
const jmGoal=(x,y,z)=>M(3,z,mul(x,y))
const jProp=n=>every([x,y,z],impl(...jmHs(n,x,y,z),jmGoal(x,y,z)))
const jmBase=gens([x,y,z],intros(4,rw(x,1,apply('scope_jacobi_product_zero',[a,c,d,x]),rw(y,1,apply('scope_jacobi_product_zero',[b,c,d,y]),rw(z,1,apply('scope_jacobi_product_zero',[prod,c,d,z]),witnesses([0,0],'ring'))))))
const jmIH=invoke([h0,h1,h2],jmHs(n,h0,h1,h2),jmGoal(h0,h1,h2),[x0,y0,z0],[apply('scope_jacobi_good_prefix',[c,d,n]),'hyp','hyp','hyp'])
const rowProof=apply('scope_jacobi_l_mul',[p,a,b,x1,y1,z1])
const jmFinal=changeM(3,z,mul(x,y),mul(z0,z1),mul(mul(x0,y0),mul(x1,y1)),
 apply('nat_mod_eq_mul',[3,z0,mul(x0,y0),z1,mul(x1,y1)],[jmIH,rowProof]),sym(),rw(x,mul(x0,x1),'hyp',rw(y,mul(y0,y1),'hyp','ring')))
const jmRows=openRow(a,c,d,n,x1,p,unpack([Pr(p),neg(eq(p,2))],lastGood,openRow(b,c,d,n,y1,q,openRow(prod,c,d,n,z1,r,
 have(L(p,b,y1),change(t=>L(t,b,y1),q,p,sameEntry(c,d,n,q,p),'hyp'),have(L(p,prod,z1),change(t=>L(t,prod,z1),r,p,sameEntry(c,d,n,r,p),'hyp'),jmFinal))))))
const jmStep=gens([x,y,z],intros(4,peelJ(a,c,d,n,x,x0,x1,peelJ(b,c,d,n,y,y0,y1,peelJ(prod,c,d,n,z,z0,z1,jmRows)))))
lemma('scope_jacobi_product_mul_left',[a,b,c,d],[Euler],all(n,jProp(n)),induct(n,jmBase,jmStep))
if(!process.env.JACOBI_LIST_LIB)await finish(process.argv[2]??'scope_jacobi_product_mul_left','.work/quadratic-reciprocity')
