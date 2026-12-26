import '../../tools/proofs.mjs'
import fs from 'node:fs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {quotient as Q,remainder as R,modEq as M,even as Ev,power as Pow} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred,plusLt} from '../../tools/order.mjs'
import {forward,reverse,iff,addRightCan,dvdLE,pos} from '../../tools/divisibility.mjs'
import {msym,mtrans,changeM,sameMod} from '../../tools/modular.mjs'
import {oneMod,toMod} from '../../tools/parity.mjs'
import {isOdd,evenDvd} from '../../tools/even.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_TERMINAL_LIB='1';process.env.JACOBI_SIGN_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
const {L,Sq}=await import('./jacobi-sign.mjs')
const [p,a,b,c,x,y,z,u,v0,w,A,B,r,t,h0,h1]=vars('p a b c x y z u v w A B r t h0 h1')
function lift(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,lift(a[0],[x,...ctx]))}return [op,...a.map(x=>lift(x,ctx))]}
const Euler=lift(JSON.parse(fs.readFileSync(new URL('euler-prior-formula.json',import.meta.url),'utf8')))
const val=(p,a,z,k,h='hyp')=>{
 const other=imp(neg(dvd(p,a)),and(imp(Sq(p,a),eq(z,1)),imp(neg(Sq(p,a)),eq(z,2))))
 if(k===0)return mp(dvd(p,a),left(other,h))
 const pairVal=mp(neg(dvd(p,a)),right(imp(dvd(p,a),eq(z,0)),h))
 return k===1?mp(Sq(p,a),left(imp(neg(Sq(p,a)),eq(z,2)),pairVal)):mp(neg(Sq(p,a)),right(imp(Sq(p,a),eq(z,1)),pairVal))
}
const moveDvd=(a,b,h='hyp')=>apply('mod_eq_zero_dvd',[p,b],[mtrans(p,b,a,0,msym(p,a,b,h),apply('dvd_mod_eq_zero_nat',[p,a]))])
lemma('scope_legendre_dvd_congr',[p,a,b],[M(p,a,b)],iff(dvd(p,a),dvd(p,b)),both(intro(moveDvd(a,b)),intro(moveDvd(b,a,msym(p,a,b)))))
const moveSq=(a,b,h='hyp')=>obtain(c,M(p,mul(c,c),a),'hyp',witness(c,mtrans(p,mul(c,c),a,b,'hyp',h)))
lemma('scope_legendre_square_congr',[p,a,b],[M(p,a,b)],iff(Sq(p,a),Sq(p,b)),both(intro(moveSq(a,b)),intro(moveSq(b,a,msym(p,a,b)))))
const dic=apply('scope_legendre_dvd_congr',[p,a,b]),sic=apply('scope_legendre_square_congr',[p,a,b])
const vv=k=>via(k,val(p,a,x,k),sym(val(p,b,y,k)))
const noD=have(neg(dvd(p,b)),intro(mp(dvd(p,a),'hyp',reverse(dvd(p,a),dvd(p,b),dic))),
 cases(eq(x,y),Sq(p,a),
 have(Sq(p,b),forward(Sq(p,a),Sq(p,b),sic),vv(1)),
 have(neg(Sq(p,b)),intro(mp(Sq(p,a),'hyp',reverse(Sq(p,a),Sq(p,b),sic))),vv(2))))
lemma('scope_legendre_sign_congr',[p,a,b,x,y],[M(p,a,b),L(p,a,x),L(p,b,y)],eq(x,y),
 cases(eq(x,y),dvd(p,a),have(dvd(p,b),forward(dvd(p,a),dvd(p,b),dic),vv(0)),noD))
const sqTwo=witness(1,changeM(2,mul(1,1),a,1,a,msym(2,a,1,toMod(a,2,1,isOdd(a,intro(mp(dvd(2,a),'hyp',evenDvd(a))))))))
lemma('scope_legendre_two_nonzero_sq',[a],[neg(dvd(2,a))],Sq(2,a),sqTwo)
const prod=mul(a,b),goal=M(3,z,mul(x,y))
const mulTwoDvd=apply('nat_prime_dvd_mul',[2,a,b],[use('nat_prime_two')])
const ifA=have(dvd(2,prod),reverse(dvd(2,prod),either(dvd(2,a),dvd(2,b)),mulTwoDvd,intro(absurd(mp(dvd(2,a),'hyp')))),
 rw(z,0,val(2,prod,z,0),rw(x,0,val(2,a,x,0),witnesses([0,0],'ring'))))
const ifB=have(dvd(2,prod),reverse(dvd(2,prod),either(dvd(2,a),dvd(2,b)),mulTwoDvd,intro('hyp')),
 rw(z,0,val(2,prod,z,0),rw(y,0,val(2,b,y,0),witnesses([0,0],'ring'))))
const ifNeither=have(neg(dvd(2,prod)),apply('nat_prime_not_dvd_mul',[2,a,b],[use('nat_prime_two'),'hyp','hyp']),
 have(Sq(2,a),apply('scope_legendre_two_nonzero_sq',[a]),
 have(Sq(2,b),apply('scope_legendre_two_nonzero_sq',[b]),have(Sq(2,prod),apply('scope_legendre_two_nonzero_sq',[prod]),
 rw(x,1,val(2,a,x,1),rw(y,1,val(2,b,y,1),rw(z,1,val(2,prod,z,1),witnesses([0,0],'ring'))))))))
lemma('scope_legendre_l_mul_two',[a,b,x,y,z],[L(2,a,x),L(2,b,y),L(2,prod,z)],goal,cases(goal,dvd(2,a),ifA,cases(goal,dvd(2,b),ifB,ifNeither)))
const toTwo=(a,z)=>change(t=>L(t,a,z),p,2,'hyp','hyp')
lemma('scope_legendre_l_mul_all',[p,a,b,x,y,z],[Euler,Pr(p),L(p,a,x),L(p,b,y),L(p,prod,z)],goal,
 cases(goal,eq(p,2),apply('scope_legendre_l_mul_two',[a,b,x,y,z],[toTwo(a,x),toTwo(b,y),toTwo(prod,z)]),apply('scope_jacobi_l_mul',[p,a,b,x,y,z])))
const goalSign=iff(eq(x,0),dvd(p,a))
const nonzeroSign=intro(['dne',intro(cases('bot',Sq(p,a),
 mp(eq(0,1),ne(0,1,witness(0)),via(x,sym(),val(p,a,x,1))),
 mp(eq(0,2),ne(0,2,witness(1)),via(x,sym(),val(p,a,x,2)))))])
// Explicitly: if sign 0, assuming nondivisibility contradicts one of 1 or 2.
const forwardZero=intro(['dne',intro(cases('bot',Sq(p,a),mp(eq(0,1),ne(0,1,witness(0)),via(x,sym(),val(p,a,x,1))),mp(eq(0,2),ne(0,2,witness(1)),via(x,sym(),val(p,a,x,2)))))])
lemma('scope_legendre_zero_iff',[p,a,x],[L(p,a,x)],goalSign,both(forwardZero,intro(val(p,a,x,0))))
// Signed representation: input a-A, b-B. Each residue is authenticated by exact modular balances.
const lhs=add(mul(a,b),mul(A,B)),rhs=add(add(mul(a,B),mul(A,b)),w)
const big=add(mul(A,B),add(mul(A,B),add(mul(r,B),mul(A,t))))
const mc1=M(p,a,add(A,r)),mc2=M(p,b,add(B,t)),mc3=M(p,lhs,rhs)
const prodCong=apply('nat_mod_eq_mul',[p,a,add(A,r),b,add(B,t)],[mc1==='?'?'hyp':'hyp','hyp'])
const mapL=changeM(p,lhs,add(big,mul(r,t)),add(mul(a,b),mul(A,B)),add(mul(add(A,r),add(B,t)),mul(A,B)),apply('nat_mod_eq_add_right',[p,mul(a,b),mul(add(A,r),add(B,t)),mul(A,B)],[prodCong]))
const congAB=apply('nat_mod_eq_mul_right',[p,a,add(A,r),B])
const congBA=apply('nat_mod_eq_mul_left',[p,b,add(B,t),A])
const mapR=changeM(p,rhs,add(big,w),add(add(mul(a,B),mul(A,b)),w),add(add(mul(add(A,r),B),mul(A,add(B,t))),w),
 apply('nat_mod_eq_add_right',[p,add(mul(a,B),mul(A,b)),add(mul(add(A,r),B),mul(A,add(B,t))),w],[apply('nat_mod_eq_add',[p,mul(a,B),mul(add(A,r),B),mul(A,b),mul(A,add(B,t))],[congAB,congBA])]))
const common=mtrans(p,add(big,w),rhs,add(big,mul(r,t)),msym(p,rhs,add(big,w),mapR),mtrans(p,rhs,lhs,add(big,mul(r,t)),msym(p,lhs,rhs),mapL))
lemma('scope_legendre_signed_residue_mul',[p,a,A,b,B,r,t,w],[mc1,mc2,mc3],M(p,w,mul(r,t)),
 apply('nat_mod_eq_add_left_cancel_prime',[p,w,mul(r,t),big],[common]))
const sMul=apply('scope_legendre_signed_residue_mul',[p,a,A,b,B,r,t,w])
const complete=obtain(c,L(p,mul(r,t),c),use('scope_jacobi_l_total',p,mul(r,t)),
 have(eq(z,c),apply('scope_legendre_sign_congr',[p,w,mul(r,t),z,c],[sMul,'hyp','hyp']),
 rw(z,c,'hyp',apply('scope_legendre_l_mul_all',[p,r,t,x,y,c]))))
lemma('scope_legendre_signed_mul',[p,a,A,b,B,r,t,w,x,y,z],[Euler,Pr(p),mc1,mc2,mc3,L(p,r,x),L(p,t,y),L(p,w,z)],goal,complete)
const full=every([p,a,A,b,B,r,t,w,x,y,z],impl(Pr(p),mc1,mc2,mc3,L(p,r,x),L(p,t,y),L(p,w,z),goal))
const zeroFull=every([p,a,x],impl(L(p,a,x),goalSign))
const modFull=every([p,a,b,x,y],impl(M(p,a,b),L(p,a,x),L(p,b,y),eq(x,y)))
lemma('scope_legendre_signed_bundle',[],[Euler],conj(full,zeroFull,modFull),
 pack(gens([p,a,A,b,B,r,t,w,x,y,z],intros(7,apply('scope_legendre_signed_mul',[p,a,A,b,B,r,t,w,x,y,z]))),
 gens([p,a,x],intro(apply('scope_legendre_zero_iff',[p,a,x]))),
 gens([p,a,b,x,y],intros(3,apply('scope_legendre_sign_congr',[p,a,b,x,y])))))
if(!process.env.LEGENDRE_RESIDUE_LIB)await finish(process.argv[2]??'scope_legendre_signed_bundle','.work/quadratic-reciprocity')
