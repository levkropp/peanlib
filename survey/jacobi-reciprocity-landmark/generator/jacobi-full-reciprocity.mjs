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
process.env.EULER_SIGMA_LIB='1';process.env.QR_TERMINAL_LIB='1';process.env.JACOBI_SIGN_LIB='1';process.env.JACOBI_LIST_LIB='1';process.env.JACOBI_PRIME_LIST_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
const {L,E}=await import('./jacobi-sign.mjs')
const {J,F,Good,Row}=await import('./jacobi-list-products.mjs')
await import('./jacobi-prime-list.mjs')
const [a,b,c,d,e,f,n,m,p,r,x,y,z,u,x0,x1,y0,y1,z0,z1,h0,h1,h2,h3,h4,h5,h6,h7,h8]=vars('a b codeA strideA codeB strideB lenA lenB p row x y z previous x0 x1 y0 y1 z0 z1 h0 h1 h2 h3 h4 h5 h6 h7 h8')
function lift(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,lift(a[0],[x,...ctx]))}return [op,...a.map(x=>lift(x,ctx))]}
const Euler=lift(JSON.parse(fs.readFileSync(new URL('euler-prior-formula.json',import.meta.url),'utf8')))
const PrimeList=entries.get('scope_jacobi_prime_list_bundle').goal
const actualPath=new URL('graph-scope_jacobi_prime_list_bundle/task.json',import.meta.url)
if(fs.existsSync(actualPath)){const raw=JSON.parse(fs.readFileSync(actualPath,'utf8'))[1];if(JSON.stringify(raw)!==JSON.stringify(entries.get('scope_jacobi_prime_list_bundle').formula))throw Error('Prior checked prime-list formula mismatch')}
const op=(x,y,z)=>M(3,x,mul(z,y))
const baseHs=[Good(e,f,m),F(e,f,m,b)]
const hs=(n,a,x,y,z)=>[Good(c,d,n),F(c,d,n,a),J(a,e,f,m,x),J(b,c,d,n,y),E(a,b,z)]
const prop=n=>every([a,x,y,z],impl(...hs(n,a,x,y,z),op(x,y,z)))
const bA=apply('array_product_zero',[c,d,a])
const baseJ=invoke([h0],[Good(e,f,m),J(1,e,f,m,h0)],eq(h0,1),[x],['hyp','hyp'],spec(h1,all(h0,impl(Good(e,f,h1),J(1,e,f,h1,h0),eq(h0,1))),m,use('scope_jacobi_product_one_left',e,f)))
const baseY=apply('scope_jacobi_product_zero',[b,c,d,y])
const baseZ=apply('scope_jacobi_e_one_left',[b,z])
const base=gens([a,x,y,z],intros(5,have(eq(a,1),bA,have(J(1,e,f,m,x),change(t=>J(t,e,f,m,x),a,1,'hyp','hyp'),have(E(1,b,z),change(t=>E(t,b,z),a,1,'hyp','hyp'),
 rw(x,1,baseJ,rw(y,1,baseY,rw(z,1,baseZ,witnesses([0,0],'ring')))))))))
const peelF=(c,d,n,z,x,y,body)=>peelProduct('array_product',[c,d],cells(c,d),n,z,x,y,body)
const peelJ=(a,c,d,n,z,x,y,body)=>peelProduct('scope_jacobi_product',[a,c,d],Row(a,c,d),n,z,x,y,body)
const openRow=(a,c,d,i,x,r,body)=>obtain(r,and(Cell(c,d,i,r),L(r,a,x)),'hyp',unpack([Cell(c,d,i,r),L(r,a,x)],'hyp',body))
const lastGood=invoke([h0,h1],[lt(h0,s(n)),Cell(c,d,h0,h1)],and(Pr(h1),neg(eq(h1,2))),[n,p],[refl(s(n)),'hyp'])
const pref=apply('scope_jacobi_good_prefix',[c,d,n])
const oddU=invoke([h0],[Good(c,d,n),F(c,d,n,h0)],oneMod(h0),[u],[pref,'hyp'],spec(h1,all(h0,impl(Good(c,d,h1),F(c,d,h1,h0),oneMod(h0))),n,use('scope_jacobi_product_odd',c,d)))
const oddP=reverse(oneMod(p),neg(eq(p,2)),apply('nat_prime_mod_two_eq_one_iff_ne_two',[p]))
const ih=invoke([h0,h1,h2,h3],hs(n,h0,h1,h2,h3),op(h1,h2,h3),[u,x0,y0,z0],[pref,'hyp','hyp','hyp','hyp'])
const primListHs=(p,e,f,m,b,x,y,z)=>[Pr(p),neg(eq(p,2)),Good(e,f,m),F(e,f,m,b),J(p,e,f,m,x),L(p,b,y),E(p,b,z)]
// The prior theorem's binder sequence places its two prime premises
// between the first three quantifiers and the remaining length/results.
const primBody=(p,e,f)=>impl(Pr(p),neg(eq(p,2)),all(h0,every([h1,h2,h3,h4],impl(...primListHs(p,e,f,h0,h1,h2,h3,h4).slice(2),op(h2,h3,h4)))))
const primAt=invoke([h5,h6,h7],[],primBody(h5,h6,h7),[p,e,f],[], 'hyp')
const primN=mp(neg(eq(p,2)),mp(Pr(p),primAt))
const primeLast=invoke([h1,h2,h3,h4],primListHs(p,e,f,m,h1,h2,h3,h4).slice(2),op(h2,h3,h4),[b,x1,y1,z1],['hyp','hyp','hyp','hyp','hyp'],spec(h0,every([h1,h2,h3,h4],impl(...primListHs(p,e,f,h0,h1,h2,h3,h4).slice(2),op(h2,h3,h4))),m,primN))
const jmulHs=(a,b,c,d,n,x,y,z)=>[Good(c,d,n),J(a,c,d,n,x),J(b,c,d,n,y),J(mul(a,b),c,d,n,z)]
const jm=invoke([h0,h1,h2],jmulHs(u,p,e,f,m,h0,h1,h2),M(3,h2,mul(h0,h1)),[x0,x1,x],['hyp','hyp','hyp','hyp'],
 spec(h3,every([h0,h1,h2],impl(...jmulHs(u,p,e,f,h3,h0,h1,h2),M(3,h2,mul(h0,h1)))),m,apply('scope_jacobi_product_mul_left',[u,p,e,f])))
const em=apply('scope_jacobi_e_mul',[u,p,b,z0,z1,z],[oddU,oddP,'hyp','hyp','hyp'])
const pairCong=changeM(3,mul(x0,x1),mul(mul(z0,z1),mul(y0,y1)),mul(x0,x1),mul(mul(z0,y0),mul(z1,y1)),
 apply('nat_mod_eq_mul',[3,x0,mul(z0,y0),x1,mul(z1,y1)],[ih,primeLast]))
const lastCong=changeM(3,mul(z,y),mul(mul(z0,z1),mul(y0,y1)),mul(z,mul(y0,y1)),mul(mul(z0,z1),mul(y0,y1)),
 apply('nat_mod_eq_mul',[3,z,mul(z0,z1),mul(y0,y1),mul(y0,y1)],[em,use('nat_mod_eq_refl',3,mul(y0,y1))]),rw(y,mul(y0,y1),'hyp','ring'))
const final=mtrans(3,x,mul(x0,x1),mul(z,y),jm,mtrans(3,mul(x0,x1),mul(mul(z0,z1),mul(y0,y1)),mul(z,y),pairCong,msym(3,mul(z,y),mul(mul(z0,z1),mul(y0,y1)),lastCong)))
const values=obtain(x0,J(u,e,f,m,x0),use('scope_jacobi_product_total',u,e,f,m),obtain(x1,J(p,e,f,m,x1),use('scope_jacobi_product_total',p,e,f,m),
 obtain(z0,E(u,b,z0),use('scope_jacobi_e_total',u,b),obtain(z1,E(p,b,z1),use('scope_jacobi_e_total',p,b),final))))
const stepInner=openRow(b,c,d,n,y1,r,have(L(p,b,y1),change(t=>L(t,b,y1),r,p,sameEntry(c,d,n,r,p),'hyp'),
 have(J(mul(u,p),e,f,m,x),change(t=>J(t,e,f,m,x),a,mul(u,p),'hyp','hyp'),have(E(mul(u,p),b,z),change(t=>E(t,b,z),a,mul(u,p),'hyp','hyp'),values))))
const step=gens([a,x,y,z],intros(5,peelF(c,d,n,a,u,p,unpack([Pr(p),neg(eq(p,2))],lastGood,
 peelJ(b,c,d,n,y,y0,y1,stepInner)))))
lemma('scope_jacobi_full_lists',[b,c,d,e,f,m],[Euler,PrimeList,...baseHs],all(n,prop(n)),induct(n,base,step))
const finalGoal=every([b,c,d,e,f,m],impl(...baseHs,all(n,prop(n))))
lemma('scope_jacobi_full_reciprocity',[],[Euler,PrimeList],finalGoal,gens([b,c,d,e,f,m],intros(2,apply('scope_jacobi_full_lists',[b,c,d,e,f,m]))))
await finish(process.argv[2]??'scope_jacobi_full_reciprocity','.work/quadratic-reciprocity')
