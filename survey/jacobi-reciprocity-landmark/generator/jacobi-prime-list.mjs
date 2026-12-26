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
process.env.EULER_SIGMA_LIB='1';process.env.QR_TERMINAL_LIB='1';process.env.JACOBI_SIGN_LIB='1';process.env.JACOBI_LIST_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
const {L,E}=await import('./jacobi-sign.mjs')
const {J,F,Good,Row}=await import('./jacobi-list-products.mjs')
const [p,b,c,d,n,i,q,r,x,y,z,u,x0,x1,y0,y1,z0,z1,h0,h1,h2,h3,h4,h5]=vars('p b code stride n i q row x y z previous x0 x1 y0 y1 z0 z1 h0 h1 h2 h3 h4 h5')
function lift(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,lift(a[0],[x,...ctx]))}return [op,...a.map(x=>lift(x,ctx))]}
const Euler=lift(JSON.parse(fs.readFileSync(new URL('euler-prior-formula.json',import.meta.url),'utf8')))
const QR=lift(JSON.parse(fs.readFileSync(new URL('qr-formal-release/survey/quadratic-reciprocity-landmark/evidence/full-target.json',import.meta.url),'utf8')))
const op=(x,y,z)=>M(3,x,mul(z,y))
const lhs=(n,b,x,y,z)=>[Good(c,d,n),F(c,d,n,b),J(p,c,d,n,x),L(p,b,y),E(p,b,z)]
const prop=n=>every([b,x,y,z],impl(...lhs(n,b,x,y,z),op(x,y,z)))
const baseB=apply('array_product_zero',[c,d,b])
const baseX=apply('scope_jacobi_product_zero',[p,c,d,x])
const baseY=apply('scope_jacobi_l_one',[p,y])
const baseZ=apply('scope_jacobi_e_one_left',[p,z],[apply('scope_jacobi_e_comm',[p,1,z])])
const base=gens([b,x,y,z],intros(5,have(eq(b,1),baseB,have(L(p,1,y),change(t=>L(p,t,y),b,1,'hyp','hyp'),have(E(p,1,z),change(t=>E(p,t,z),b,1,'hyp','hyp'),
 rw(x,1,baseX,rw(y,1,baseY,rw(z,1,baseZ,witnesses([0,0],'ring')))))))))
const peelF=(c,d,n,z,x,y,body)=>peelProduct('array_product',[c,d],cells(c,d),n,z,x,y,body)
const peelJ=(a,c,d,n,z,x,y,body)=>peelProduct('scope_jacobi_product',[a,c,d],Row(a,c,d),n,z,x,y,body)
const openRow=(a,c,d,i,x,r,body)=>obtain(r,and(Cell(c,d,i,r),L(r,a,x)),'hyp',unpack([Cell(c,d,i,r),L(r,a,x)],'hyp',body))
const lastGood=invoke([h0,h1],[lt(h0,s(n)),Cell(c,d,h0,h1)],and(Pr(h1),neg(eq(h1,2))),[n,q],[refl(s(n)),'hyp'])
const pref=apply('scope_jacobi_good_prefix',[c,d,n])
const oddU=invoke([h0],[Good(c,d,n),F(c,d,n,h0)],oneMod(h0),[u],[pref,'hyp'],spec(h1,all(h0,impl(Good(c,d,h1),F(c,d,h1,h0),oneMod(h0))),n,use('scope_jacobi_product_odd',c,d)))
const oddQ=reverse(oneMod(q),neg(eq(q,2)),apply('nat_prime_mod_two_eq_one_iff_ne_two',[q]))
const ih=invoke([h0,h1,h2,h3],lhs(n,h0,h1,h2,h3),op(h1,h2,h3),[u,x0,y0,z0],[pref,'hyp','hyp','hyp','hyp'])
const last=apply('scope_jacobi_prime_reciprocity',[p,q,x1,y1,z1])
const xCong=changeM(3,x,mul(mul(z0,z1),mul(y0,y1)),mul(x0,x1),mul(mul(z0,y0),mul(z1,y1)),
 apply('nat_mod_eq_mul',[3,x0,mul(z0,y0),x1,mul(z1,y1)],[ih,last]),sym(),'ring')
const yCong=apply('scope_jacobi_l_mul',[p,u,q,y0,y1,y])
const swap=(a,b,z)=>apply('scope_jacobi_e_comm',[a,b,z])
const zCong=apply('scope_jacobi_e_mul',[u,q,p,z0,z1,z],[oddU,oddQ,swap(p,u,z0),swap(p,q,z1),swap(p,mul(u,q),z)])
const leftCong=apply('nat_mod_eq_mul',[3,z,mul(z0,z1),y,mul(y0,y1)],[zCong,yCong])
const final=mtrans(3,x,mul(mul(z0,z1),mul(y0,y1)),mul(z,y),xCong,msym(3,mul(z,y),mul(mul(z0,z1),mul(y0,y1)),leftCong))
const step=gens([b,x,y,z],intros(5,peelF(c,d,n,b,u,q,unpack([Pr(q),neg(eq(q,2))],lastGood,
 peelJ(p,c,d,n,x,x0,x1,openRow(p,c,d,n,x1,r,have(L(q,p,x1),change(t=>L(t,p,x1),r,q,sameEntry(c,d,n,r,q),'hyp'),
 have(L(p,mul(u,q),y),change(t=>L(p,t,y),b,mul(u,q),'hyp','hyp'),have(E(p,mul(u,q),z),change(t=>E(p,t,z),b,mul(u,q),'hyp','hyp'),
 obtain(y0,L(p,u,y0),use('scope_jacobi_l_total',p,u),obtain(y1,L(p,q,y1),use('scope_jacobi_l_total',p,q),
 obtain(z0,E(p,u,z0),use('scope_jacobi_e_total',p,u),obtain(z1,E(p,q,z1),use('scope_jacobi_e_total',p,q),final)))))))))))))
lemma('scope_jacobi_prime_list_reciprocity',[p,c,d],[Euler,QR,Pr(p),neg(eq(p,2))],all(n,prop(n)),induct(n,base,step))
const bundled=every([p,c,d],impl(Pr(p),neg(eq(p,2)),all(n,prop(n))))
lemma('scope_jacobi_prime_list_bundle',[],[Euler,QR],bundled,gens([p,c,d],intros(2,apply('scope_jacobi_prime_list_reciprocity',[p,c,d]))))
if(!process.env.JACOBI_PRIME_LIST_LIB)await finish(process.argv[2]??'scope_jacobi_prime_list_bundle','.work/quadratic-reciprocity')
