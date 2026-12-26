// Terminal PA composition: exact premise formulas from actual standalone
// Gauss, Eisenstein, floor rectangle and earlier composed Euler criterion.
import '../../tools/proofs.mjs'
import fs from 'node:fs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {quotient as Q,remainder as R,power as Pow,modEq as M,even as Ev} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred} from '../../tools/order.mjs'
import {forward,reverse,iff,pos} from '../../tools/divisibility.mjs'
import {readPower} from '../../tools/recursion.mjs'
import {readR,identity} from '../../tools/mod-order.mjs'
import {oneMod,readRem} from '../../tools/parity.mjs'
import {toParity,evenSum,sumEven} from '../../tools/even.mjs'
import {msym,mtrans,sameMod} from '../../tools/modular.mjs'
import {count} from '../../tools/count-graph.mjs'
import {declareCount} from '../../tools/counting.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_FLOOR_LIB='1';process.env.QR_SIGN_POWER_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
const {F}=await import('./floor-sum.mjs')
await import('./sign-power.mjs')
const here=file=>new URL(file,import.meta.url)
const task=f=>JSON.parse(fs.readFileSync(here(f),'utf8'))[1]
function liftRaw(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,liftRaw(a[0],[x,...ctx]))}return [op,...a.map(x=>liftRaw(x,ctx))]}
const gaussRaw=task('graph-scope_qr_gauss_power_congruence/task.json'),eisRaw=task('eisenstein-input/task.json'),floorRaw=task('graph-scope_qr_floor_closed_identity/task.json')
const eulerRaw=JSON.parse(fs.readFileSync(here('euler-prior-formula.json'),'utf8'))
const Gauss=liftRaw(gaussRaw),Eisenstein=liftRaw(eisRaw),Floor=liftRaw(floorRaw),Euler=liftRaw(eulerRaw)
const Crit=liftRaw(eulerRaw[2][1]),Beta=liftRaw(eulerRaw[1]),Dichotomy=liftRaw(eulerRaw[2][2])
const [p,q,a,l,m,t,b,k,x,y,z,w,r,h,h0,h1,h2,h3,h4,h5,h6,h7,L,M0,X,Y,P,Q0]=vars('p q a halfP halfQ oddHalf B k x y z w r h h0 h1 h2 h3 h4 h5 h6 h7 L M X Y P Q')
const B=l=>add(l,l)
const Sq=(p,a)=>{const [b]=vars('root');return exists([b],M(p,mul(b,b),a))}
const H=(p,a,l)=>i=>{const [r]=vars('residue');return exists([r],and(R(mul(a,s(i)),p,r),lt(l,r)))}
const Count=(p,a,l,n,k)=>count(H(p,a,l),n,k)
const hRel=reverse(oneMod(p),neg(eq(p,2)),apply('nat_prime_mod_two_eq_one_iff_ne_two',[p]))
const rOne=readRem(p,2,1,r,hRel,'hyp')
const oddHalf=readR(p,2,r,via(add(mul(2,l),r),sym(identity(p,2,l,r)),rw(r,1,rOne,'ring')))
lemma('scope_qr_odd_prime_half',[p,l],[Pr(p),neg(eq(p,2)),Q(p,2,l)],eq(p,s(add(l,l))),oddHalf)
const noDiv=intro(mp(eq(p,q),'hyp',forward(dvd(p,q),eq(p,q),apply('nat_prime_dvd_prime_iff_eq',[p,q]))))
lemma('scope_qr_other_prime_nodvd',[p,q],[Pr(p),Pr(q),neg(eq(p,q))],neg(dvd(p,q)),noDiv)

const squareTest=iff(Sq(p,a),M(p,z,1))
const signHs=[Pr(p),neg(eq(p,2)),eq(p,s(b)),Pow(b,k,w),M(p,z,w),squareTest]
const bPos=pos(b,intro(mp(eq(p,1),apply('nat_prime_ne_one',[p]),via(s(b),'hyp',rw(b,0,'hyp','ring')))))
const signGoal=(k,w)=>and(imp(Ev(k),M(p,w,1)),imp(neg(Ev(k)),M(p,w,b)))
const signLaw=invoke([h],[Pow(b,k,h)],signGoal(k,h),[w],['hyp'],spec(h0,all(h,imp(Pow(b,h0,h),signGoal(h0,h))),k,apply('scope_qr_pred_power_parity',[p,b],['hyp',bPos])))
const primeSmall=apply('nat_prime_one_lt',[p])
const bSmall=change(t=>lt(b,t),s(b),p,sym(),refl(s(b)))
const notBM1=intro(mp(eq(p,2),'hyp',via(s(b),'hyp',rw(b,1,'hyp','ring'))))
const neqBranch=mp(eq(b,1),notBM1,apply('nat_mod_eq_eq_of_lt_of_lt',[p,b,1],[
 mtrans(p,b,w,1,msym(p,w,b,mp(neg(Ev(k)),right(imp(Ev(k),M(p,w,1)),signLaw))),mtrans(p,w,z,1,msym(p,z,w),forward(Sq(p,a),M(p,z,1)))) ,bSmall,primeSmall]))
const signForward=intro(['dne',intro(neqBranch)])
const signReverse=intro(reverse(Sq(p,a),M(p,z,1),'hyp',mtrans(p,z,w,1,'hyp',mp(Ev(k),left(imp(neg(Ev(k)),M(p,w,b)),signLaw)))))
lemma('scope_qr_sign_square_iff',[p,a,b,k,z,w],signHs,iff(Sq(p,a),Ev(k)),both(signForward,signReverse))

// Actual conditional source laws, selected by their exact already-pinned
// formulas; no theorem proof is guessed or replaced.
const gaussHs=(p,a,l,z,k,w)=>[Pr(p),eq(p,s(B(l))),neg(dvd(p,a)),Pow(a,l,z),Count(p,a,l,l,k),Pow(B(l),k,w)]
const eisHs=(p,a,l,t,x,k)=>[Pr(p),eq(p,s(B(l))),neg(dvd(p,a)),eq(a,s(B(t))),F(p,a,l,x),Count(p,a,l,l,k)]
const critHs=(a,p,l,z)=>[Pr(p),neg(M(p,a,0)),Q(p,2,l),Pow(a,l,z)]
const critActual=left(Dichotomy,right(Beta))
const gaussCall=invoke([h0,h1,h2,h3,h4,h5],gaussHs(h0,h1,h2,h3,h4,h5),M(h0,h3,h5),[p,a,l,z,k,w])
const eisCall=invoke([h0,h1,h2,h3,h4,h5],eisHs(h0,h1,h2,h3,h4,h5),M(2,h4,h5),[p,a,l,t,x,k])
const nonzeroMod=intro(mp(dvd(p,a),'hyp',apply('mod_eq_zero_dvd',[p,a])))
const critCall=invoke([h0,h1,h2,h3],critHs(h0,h1,h2,h3),iff(Sq(h1,h0),M(h1,h3,1)),[a,p,l,z],['hyp',nonzeroMod,'hyp','hyp'],critActual)
const squareCount=apply('scope_qr_sign_square_iff',[p,a,B(l),k,z,w],['hyp','hyp','hyp','hyp',gaussCall,critCall])
const parity=toParity(x,k,eisCall)
const chain=both(intro(reverse(Ev(x),Ev(k),parity,forward(Sq(p,a),Ev(k),squareCount))),
 intro(reverse(Sq(p,a),Ev(k),squareCount,forward(Ev(x),Ev(k),parity))))
declareCount('scope_qr_terminal_count',[p,a,l],H(p,a,l))
const squareFloor=obtain(k,Count(p,a,l,l,k),use('scope_qr_terminal_count_total',p,a,l,l),
 readPower(a,l,z,readPower(B(l),k,w,chain)))
const priors=[Gauss,Eisenstein,Euler]
lemma('scope_qr_square_floor_even',[p,a,l,t,x],[...priors,Pr(p),neg(eq(p,2)),neg(dvd(p,a)),Q(p,2,l),eq(a,s(B(t))),F(p,a,l,x)],iff(Sq(p,a),Ev(x)),
 have(eq(p,s(B(l))),apply('scope_qr_odd_prime_half',[p,l]),squareFloor))

const finalCond=[Pr(p),Pr(q),neg(eq(p,2)),neg(eq(q,2)),neg(eq(p,q))]
const floorGoal=exists([L,M0,X,Y],conj(Q(p,2,L),Q(q,2,M0),F(p,q,L,X),F(q,p,M0,Y),eq(add(X,Y),mul(L,M0))))
const floorCall=invoke([h0,h1],[Pr(h0),neg(dvd(h0,h1))],
 exists([L,M0,X,Y],conj(Q(h0,2,L),Q(h1,2,M0),F(h0,h1,L,X),F(h1,h0,M0,Y),eq(add(X,Y),mul(L,M0)))),[p,q],['hyp','hyp'])
const xySum=eq(add(X,Y),mul(L,M0))
const squareA=apply('scope_qr_square_floor_even',[p,q,L,M0,X])
const squareB=apply('scope_qr_square_floor_even',[q,p,M0,L,Y])
const sameSq=iff(Sq(p,q),Sq(q,p)),sameEven=iff(Ev(X),Ev(Y))
const evProd=Ev(mul(L,M0))
const evenEq=evenSum(X,Y,change(t=>Ev(t),mul(L,M0),add(X,Y),sym(),'hyp'))
const evenAB=forward(Ev(X),Ev(Y),evenEq),evenBA=reverse(Ev(X),Ev(Y),evenEq)
const sqAB=reverse(Sq(q,p),Ev(Y),squareB,forward(Ev(X),Ev(Y),evenEq,forward(Sq(p,q),Ev(X),squareA)))
const sqBA=reverse(Sq(p,q),Ev(X),squareA,reverse(Ev(X),Ev(Y),evenEq,forward(Sq(q,p),Ev(Y),squareB)))
const reverseParity=both(intro(forward(Sq(q,p),Ev(Y),squareB,forward(Sq(p,q),Sq(q,p),'hyp',reverse(Sq(p,q),Ev(X),squareA)))),
 intro(forward(Sq(p,q),Ev(X),squareA,reverse(Sq(p,q),Sq(q,p),'hyp',reverse(Sq(q,p),Ev(Y),squareB)))))
const finalIff=both(intro(both(intro(sqAB),intro(sqBA))),intro(change(t=>Ev(t),add(X,Y),mul(L,M0),'hyp',sumEven(X,Y,reverseParity))))
const finalTarget=exists([L,M0],conj(Q(p,2,L),Q(q,2,M0),iff(evProd,sameSq)))
const end=have(eq(p,s(B(L))),apply('scope_qr_odd_prime_half',[p,L]),
 have(eq(q,s(B(M0))),apply('scope_qr_odd_prime_half',[q,M0]),witnesses([L,M0],pack('hyp','hyp',finalIff))))
const dispatch=have(neg(dvd(p,q)),apply('scope_qr_other_prime_nodvd',[p,q]),have(neg(dvd(q,p)),apply('scope_qr_other_prime_nodvd',[q,p],['hyp','hyp',intro(mp(eq(p,q),'hyp',sym()))]),
 obtainAll([L,M0,X,Y],conj(Q(p,2,L),Q(q,2,M0),F(p,q,L,X),F(q,p,M0,Y),xySum),floorCall,
 unpack([Q(p,2,L),Q(q,2,M0),F(p,q,L,X),F(q,p,M0,Y),xySum],'hyp',end))))
const terminal=every([p,q],impl(...finalCond,finalTarget))
lemma('scope_qr_reciprocity_terminal',[],[Gauss,Eisenstein,Floor,Euler],terminal,gens([p,q],intros(finalCond.length,dispatch)))
await finish(process.argv[2]??'scope_qr_reciprocity_terminal','.work/quadratic-reciprocity')
