import '../../tools/proofs.mjs'
import fs from 'node:fs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {entry as Cell,cells,prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {modEq as M} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred,plusLt} from '../../tools/order.mjs'
import {forward,reverse,iff,addRightCan,dvdLE,pos} from '../../tools/divisibility.mjs'
import {factorLeft,factorRight} from '../../tools/scaling.mjs'
import {msym,mtrans,changeM,sameMod} from '../../tools/modular.mjs'
import {product,multiply,peelProduct} from '../../tools/product.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_TERMINAL_LIB='1';process.env.JACOBI_SIGN_LIB='1';process.env.LEGENDRE_RESIDUE_LIB='1';process.env.SIGNED_JACOBI_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
const {L}=await import('./jacobi-sign.mjs')
const {S,Row,J,Good}=await import('./jacobi-signed-mul.mjs')
const [a,A,b,B,c,d,n,i,p,q,r,t,x,y,z,u,v0,w,x0,x1,y0,y1,h0,h1,h2,h3]=vars('a A b B c d n i p q r t x y z u v w x0 x1 y0 y1 h0 h1 h2 h3')
const bal=(p,a,A,r)=>M(p,a,add(A,r))
const input=(p)=>M(p,add(a,B),add(b,A))
const baseCommon=add(A,B)
const LR=changeM(p,add(a,B),add(baseCommon,r),add(a,B),add(add(A,r),B),apply('nat_mod_eq_add_right',[p,a,add(A,r),B]))
const RR=changeM(p,add(b,A),add(baseCommon,t),add(b,A),add(add(B,t),A),apply('nat_mod_eq_add_right',[p,b,add(B,t),A]))
const C=mtrans(p,add(baseCommon,r),add(a,B),add(baseCommon,t),msym(p,add(a,B),add(baseCommon,r),LR),mtrans(p,add(a,B),add(b,A),add(baseCommon,t),'hyp',RR))
lemma('scope_signed_mod_congr',[p,a,A,b,B,r,t],[input(p),bal(p,a,A,r),bal(p,b,B,t)],M(p,r,t),apply('nat_mod_eq_add_left_cancel_prime',[p,r,t,baseCommon],[C]))
const existsRow=(p,a,A,z)=>{const rr=v('residue');return ex(rr,and(bal(p,a,A,rr),L(p,rr,z)))}
const getS=(p,a,A,z)=>mp(neg(eq(p,0)),right(imp(eq(p,0),eq(z,0))))
const openS=(p,a,A,z,r,body)=>obtain(r,and(bal(p,a,A,r),L(p,r,z)),getS(p,a,A,z),unpack([bal(p,a,A,r),L(p,r,z)],'hyp',body))
const rowEq=openS(p,a,A,x,r,openS(p,b,B,y,t,apply('scope_legendre_sign_congr',[p,r,t,x,y],[apply('scope_signed_mod_congr',[p,a,A,b,B,r,t]),'hyp','hyp'])))
lemma('scope_signed_row_congr',[p,a,A,b,B,x,y],[input(p),Pr(p),S(p,a,A,x),S(p,b,B,y)],eq(x,y),have(neg(eq(p,0)),apply('nat_prime_ne_zero',[p]),rowEq))
const F=(c,d,n,z)=>product(cells(c,d),n,z)
const H=(n,v0,x,y)=>[Good(c,d,n),F(c,d,n,v0),input(v0),J(a,A,c,d,n,x),J(b,B,c,d,n,y)]
const prop=n=>every([v0,x,y],impl(...H(n,v0,x,y),eq(x,y)))
const base=gens([v0,x,y],intros(5,via(1,apply('scope_signed_jacobi_product_zero',[a,A,c,d,x]),sym(apply('scope_signed_jacobi_product_zero',[b,B,c,d,y])))))
const dPrefix=change(k=>dvd(u,k),mul(u,p),v0,sym(),factorLeft(u,p))
const dEnd=change(k=>dvd(p,k),mul(u,p),v0,sym(),factorRight(u,p))
const mPrefix=apply('nat_mod_eq_of_dvd',[u,v0,add(a,B),add(b,A)],[dPrefix,'hyp'])
const mEnd=apply('nat_mod_eq_of_dvd',[p,v0,add(a,B),add(b,A)],[dEnd,'hyp'])
const ih=invoke([h0,h1,h2],H(n,h0,h1,h2),eq(h1,h2),[u,x0,y0],[apply('scope_signed_jacobi_good_prefix',[c,d,n]),'hyp',mPrefix,'hyp','hyp'])
const goodAt=(c,d,n,i,p,p1='hyp',p2='hyp',h='hyp')=>invoke([h0,h1],[lt(h0,n),Cell(c,d,h0,h1)],Pr(h1),[i,p],[p1,p2],h)
const lastGood=goodAt(c,d,s(n),n,p,refl(s(n)))
const openRow=(a,A,c,d,i,x,q,body)=>obtain(q,and(Cell(c,d,i,q),S(q,a,A,x)),'hyp',unpack([Cell(c,d,i,q),S(q,a,A,x)],'hyp',body))
const peelJ=(a,A,c,d,n,z,x,y,body)=>peelProduct('scope_signed_jacobi_product',[a,A,c,d],Row(a,A,c,d),n,z,x,y,body)
const rowLaw=apply('scope_signed_row_congr',[p,a,A,b,B,x1,y1],[mEnd,'hyp','hyp','hyp'])
const final=via(mul(x0,x1),'hyp',mul(y0,y1),rw(x0,y0,ih,rw(x1,y1,rowLaw,'rfl')),sym())
const rows=openRow(a,A,c,d,n,x1,q,openRow(b,B,c,d,n,y1,r,
 have(S(p,a,A,x1),change(t=>S(t,a,A,x1),q,p,sameEntry(c,d,n,q,p),'hyp'),
 have(S(p,b,B,y1),change(t=>S(t,b,B,y1),r,p,sameEntry(c,d,n,r,p),'hyp'),final))))
const step=gens([v0,x,y],intros(5,peelProduct('array_product',[c,d],cells(c,d),n,v0,u,p,
 have(Pr(p),lastGood,peelJ(a,A,c,d,n,x,x0,x1,peelJ(b,B,c,d,n,y,y0,y1,rows))))))
lemma('scope_signed_jacobi_congr',[a,A,b,B,c,d],[],all(n,prop(n)),induct(n,base,step))
function lift(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,lift(a[0],[x,...ctx]))}return [op,...a.map(x=>lift(x,ctx))]}
const eulerRaw=JSON.parse(fs.readFileSync(new URL('euler-prior-formula.json',import.meta.url),'utf8'))
const Euler=lift(eulerRaw),Beta=lift(eulerRaw[1]),rest=lift(eulerRaw[2])
const rowFull=every([p,a,A,b,B,x,y],impl(input(p),Pr(p),S(p,a,A,x),S(p,b,B,y),eq(x,y)))
const full=every([a,A,b,B,c,d],all(n,prop(n)))
lemma('scope_signed_jacobi_congr_bundle',[],[Euler],conj(Beta,rowFull,full),pack(left(rest),
 gens([p,a,A,b,B,x,y],intros(4,apply('scope_signed_row_congr',[p,a,A,b,B,x,y]))),
 gens([a,A,b,B,c,d],apply('scope_signed_jacobi_congr',[a,A,b,B,c,d]))))
await finish(process.argv[2]??'scope_signed_jacobi_congr_bundle','.work/quadratic-reciprocity')
