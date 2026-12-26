import '../../tools/proofs.mjs'
import fs from 'node:fs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {entry as Cell,cells,prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {modEq as M} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred,plusLt} from '../../tools/order.mjs'
import {forward,reverse,iff,addRightCan,dvdLE,pos} from '../../tools/divisibility.mjs'
import {msym,mtrans,changeM,sameMod} from '../../tools/modular.mjs'
import {product,multiply,peelProduct} from '../../tools/product.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_TERMINAL_LIB='1';process.env.JACOBI_SIGN_LIB='1';process.env.LEGENDRE_RESIDUE_LIB='1';process.env.SIGNED_JACOBI_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
const {L,Sq}=await import('./jacobi-sign.mjs')
const {S,Row,J,Good}=await import('./jacobi-signed-mul.mjs')
const [a,A,c,d,n,i,p,q,r,t,x,y,z,u,v0,w,h0,h1,h2]=vars('a A c d n i p q r t x y z u v w h0 h1 h2')
const Hit=(P,n,p)=>{const [i,t]=vars('i0 t0');return exists([i,t],conj(lt(i,n),P(i,t),dvd(p,t)))}
const field=(P,i,t,n,p)=>[lt(i,n),P(i,t),dvd(p,t)]
const F=(c,d,n,z)=>product(cells(c,d),n,z)
function primeHits(key,params,P,unique) {
  const [n,p,z,x,y,i,t,h]=vars('len prime result prev last k val holder')
  const rule=(n,z)=>iff(dvd(p,z),Hit(P,n,p))
  const prop=n=>all(z,impl(product(P,n,z),rule(n,z)))
  const nz=apply('nat_prime_ne_one',[p])
  const noDvd=mp(eq(p,1),nz,apply('dvd_one',[p],[change(t=>dvd(p,t),z,1,apply(key+'_zero',[...params,z]),'hyp')]))
  const noHit=obtainAll([i,t],conj(...field(P,i,t,0,p)),'hyp',unpack(field(P,i,t,0,p),'hyp',conflict(i,0,'hyp',zero(i))))
  const base=gen(z,intro(both(intro(absurd(noDvd)),intro(absurd(noHit)))))
  const ih=invoke([h],[product(P,n,h)],rule(n,h),[x])
  const split=apply('nat_prime_dvd_mul',[p,x,y])
  const onProd=change(t=>dvd(p,t),z,mul(x,y),'hyp','hyp')
  const fromPrev=obtainAll([i,t],conj(...field(P,i,t,n,p)),forward(dvd(p,x),Hit(P,n,p),ih),unpack(field(P,i,t,n,p),'hyp',
    witnesses([i,t],pack(ltLe(i,n,s(n),'hyp',use('le_succ',n)),'hyp','hyp'))))
  const fromEnd=witnesses([n,y],pack(refl(s(n)),'hyp',mp(neg(dvd(p,x)),forward(dvd(p,mul(x,y)),either(dvd(p,x),dvd(p,y)),split,onProd))))
  const hit=cases(Hit(P,s(n),p),dvd(p,x),fromPrev,fromEnd)
  const endDvd=have(P(n,t),change(k=>P(k,t),i,n,'hyp','hyp'),change(k=>dvd(p,k),t,y,sym(unique(n,y,t)),'hyp'))
  const oldDvd=reverse(dvd(p,x),Hit(P,n,p),ih,witnesses([i,t],pack(strict(i,n,unsucc(i,n)),'hyp','hyp')))
  const prodDvd=e=>change(t=>dvd(p,t),mul(x,y),z,sym(),reverse(dvd(p,mul(x,y)),either(dvd(p,x),dvd(p,y)),split,e))
  const back=obtainAll([i,t],conj(...field(P,i,t,s(n),p)),'hyp',unpack(field(P,i,t,s(n),p),'hyp',
    cases(dvd(p,z),eq(i,n),prodDvd(intro(endDvd)),prodDvd(intro(absurd(mp(dvd(p,x),'hyp',oldDvd)))))))
  const step=gen(z,intro(peelProduct(key,params,P,n,z,x,y,both(intro(hit),intro(back)))))
  lemma(key+'_prime_hits',[...params,p],[Pr(p)],all(n,prop(n)),induct(n,base,step))
}
primeHits('array_product',[c,d],cells(c,d),(i,x,y)=>sameEntry(c,d,i,x,y))
const SR=Row(a,A,c,d)
const srUniq=(i,x,y)=>obtain(p,and(Cell(c,d,i,p),S(p,a,A,x)),'hyp',unpack([Cell(c,d,i,p),S(p,a,A,x)],'hyp',
 obtain(q,and(Cell(c,d,i,q),S(q,a,A,y)),'hyp',unpack([Cell(c,d,i,q),S(q,a,A,y)],'hyp',
 have(S(p,a,A,y),change(t=>S(t,a,A,y),q,p,sameEntry(c,d,i,q,p),'hyp'),apply('scope_signed_jacobi_row_unique',[p,a,A,x,y]))))))
primeHits('scope_signed_jacobi_product',[a,A,c,d],SR,srUniq)
// Every sign code is 0/1/2, so a factor of three is precisely zero.
const nDvd=(j)=>conflict(j,3,refl(j+1===3?3:2),dvdLE(3,j,'hyp',['nz',j-1]))
const val=(p,a,z,k,h='hyp')=>{
 const other=imp(neg(dvd(p,a)),and(imp(Sq(p,a),eq(z,1)),imp(neg(Sq(p,a)),eq(z,2))))
 if(k===0)return mp(dvd(p,a),left(other,h))
 const pair=mp(neg(dvd(p,a)),right(imp(dvd(p,a),eq(z,0)),h))
 return k===1?mp(Sq(p,a),left(imp(neg(Sq(p,a)),eq(z,2)),pair)):mp(neg(Sq(p,a)),right(imp(Sq(p,a),eq(z,1)),pair))
}
const no3=k=>conflict(k,3,k===1?weaken(2,3,refl(3)):refl(3),dvdLE(3,k,change(t=>dvd(3,t),z,k,val(p,r,z,k),'hyp'),['nz',k-1]))
const sigZero=iff(dvd(3,z),dvd(p,r))
lemma('scope_jacobi_3_dvd_sign',[p,r,z],[L(p,r,z)],sigZero,both(intro(['dne',intro(cases('bot',Sq(p,r),no3(1),no3(2)))]),intro(change(t=>dvd(3,t),0,z,sym(val(p,r,z,0)),use('divides_zero',3)))))
const bal=M(p,a,add(A,r))
const divToCong= mtrans(p,a,add(A,r),A,'hyp',changeM(p,add(A,r),A,add(A,r),add(A,0),apply('nat_mod_eq_add_left',[p,r,0,A],[apply('dvd_mod_eq_zero_nat',[p,r])])))
const congToDiv=apply('mod_eq_zero_dvd',[p,r],[apply('nat_mod_eq_add_left_cancel_prime',[p,r,0,A],[changeM(p,add(A,r),add(A,0),add(A,r),A,mtrans(p,add(A,r),a,A,msym(p,a,add(A,r))))])])
lemma('scope_jacobi_balance_dvd',[p,a,A,r],[bal],iff(dvd(p,r),M(p,a,A)),both(intro(divToCong),intro(congToDiv)))
const rowGoal=iff(dvd(3,z),M(p,a,A))
const getS=mp(neg(eq(p,0)),right(imp(eq(p,0),eq(z,0))))
const rowFull=obtain(r,and(bal,L(p,r,z)),getS,unpack([bal,L(p,r,z)],'hyp',
 both(intro(forward(dvd(p,r),M(p,a,A),apply('scope_jacobi_balance_dvd',[p,a,A,r]),forward(dvd(3,z),dvd(p,r),apply('scope_jacobi_3_dvd_sign',[p,r,z])))),
 intro(reverse(dvd(3,z),dvd(p,r),apply('scope_jacobi_3_dvd_sign',[p,r,z]),reverse(dvd(p,r),M(p,a,A),apply('scope_jacobi_balance_dvd',[p,a,A,r])))))))
lemma('scope_jacobi_zero_row',[p,a,A,z],[Pr(p),S(p,a,A,z)],rowGoal,have(neg(eq(p,0)),apply('nat_prime_ne_zero',[p]),rowFull))
const hh=(n)=>{const [i,p]=vars('k factor');return exists([i,p],conj(lt(i,n),Cell(c,d,i,p),M(p,a,A)))}
const goodAt=(i,p)=>invoke([h0,h1],[lt(h0,n),Cell(c,d,h0,h1)],Pr(h1),[i,p])
const factorHit=Hit(cells(c,d),n,p)
const [nn,zz]=vars('lenBound valBound')
const primeHit=invoke([nn,zz],[F(c,d,nn,zz)],iff(dvd(p,zz),Hit(cells(c,d),nn,p)),[n,v0],['hyp'],apply('array_product_prime_hits',[c,d,p]))
// Translate a signed product hit to a common prime and conversely.
const common=ex(p,conj(Pr(p),dvd(p,v0),M(p,a,A)))
const hitJ=Hit(SR,n,3)
const jDvd=invoke([nn,zz],[J(a,A,c,d,nn,zz)],iff(dvd(3,zz),Hit(SR,nn,3)),[n,z],['hyp'],apply('scope_signed_jacobi_product_prime_hits',[a,A,c,d,3],[use('nat_prime_three')]))
const hitToCommon=obtainAll([i,t],conj(...field(SR,i,t,n,3)),'hyp',unpack(field(SR,i,t,n,3),'hyp',
 obtain(p,and(Cell(c,d,i,p),S(p,a,A,t)),'hyp',unpack([Cell(c,d,i,p),S(p,a,A,t)],'hyp',
 have(Pr(p),goodAt(i,p),witness(p,pack('hyp',
 reverse(dvd(p,v0),factorHit,primeHit,witnesses([i,p],pack('hyp','hyp',use('divides_self',p)))),
 forward(dvd(3,t),M(p,a,A),apply('scope_jacobi_zero_row',[p,a,A,t])))))))))
const factorToHit=obtainAll([i,q],conj(...field(cells(c,d),i,q,n,p)),forward(dvd(p,v0),factorHit,primeHit),unpack(field(cells(c,d),i,q,n,p),'hyp',
 have(Pr(q),goodAt(i,q),have(eq(q,p),forward(dvd(p,q),eq(q,p),apply('nat_prime_dvd_iff_eq',[q,p],['hyp',apply('nat_prime_ne_one',[p])])),
 obtain(t,S(q,a,A,t),use('scope_signed_jacobi_row_total',q,a,A),witnesses([i,t],pack('hyp',witness(q,both('hyp','hyp')),
 reverse(dvd(3,t),M(q,a,A),apply('scope_jacobi_zero_row',[q,a,A,t]),change(k=>M(k,a,A),p,q,sym(),'hyp')))))))))
const commonToHit=obtain(p,conj(Pr(p),dvd(p,v0),M(p,a,A)),'hyp',unpack([Pr(p),dvd(p,v0),M(p,a,A)],'hyp',factorToHit))
lemma('scope_signed_jacobi_zero',[a,A,c,d,n,z,v0],[Good(c,d,n),J(a,A,c,d,n,z),F(c,d,n,v0)],iff(M(3,z,0),common),
 both(intro(have(hitJ,forward(dvd(3,z),hitJ,jDvd,apply('mod_eq_zero_dvd',[3,z])),hitToCommon)),
 intro(apply('dvd_mod_eq_zero_nat',[3,z],[reverse(dvd(3,z),hitJ,jDvd,commonToHit)]))))
function lift(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,lift(a[0],[x,...ctx]))}return [op,...a.map(x=>lift(x,ctx))]}
const eulerRaw=JSON.parse(fs.readFileSync(new URL('euler-prior-formula.json',import.meta.url),'utf8'))
const Euler=lift(eulerRaw),Beta=lift(eulerRaw[1]),rest=lift(eulerRaw[2])
const full=every([a,A,c,d,n,z,v0],impl(Good(c,d,n),J(a,A,c,d,n,z),F(c,d,n,v0),iff(M(3,z,0),common)))
lemma('scope_signed_jacobi_zero_bundle',[],[Euler],and(Beta,full),both(left(rest),
 gens([a,A,c,d,n,z,v0],intros(3,apply('scope_signed_jacobi_zero',[a,A,c,d,n,z,v0])))))
if(!process.env.JACOBI_HITS_LIB)await finish(process.argv[2]??'scope_signed_jacobi_zero_bundle','.work/quadratic-reciprocity')
