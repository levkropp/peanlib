import './bertrand-binary-arith.mjs'
import {bin,closedEq} from './bertrand-binary-arith.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,entries,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,cases,absurd,congr,witness} from '../../tools/calculus.mjs'
import {power as P,sqrt as S,quotient as Q} from '../../tools/graphs.mjs'
import {readPower,samePower} from '../../tools/recursion.mjs'
import {stepPower,powerValue,setPower,sumPower,monoPow,onePower} from '../../tools/power.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt} from '../../tools/order.mjs'
import {readQ} from '../../tools/log-division.mjs'
import {toQuot} from '../../tools/division.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [n,r,u,v,w,e,t,m,z,a,b,c,d,f,g,h,k,j,A,B,D,H,AA,BB,CC,p,q,x,y,idx,lim,aa,bb,tt]=vars('n sqrt powA pow4q pow4n exp bound m val a b c d f g h k j A B D H AA BB CC p q x y idx lim aa bb tt')
const i=vars('dummyIndex')[0]
const evaluate=x=>typeof x==='number'?x:x[0]==='s'?evaluate(x[1])+1:x[0]==='+'?evaluate(x[1])+evaluate(x[2]):evaluate(x[1])*evaluate(x[2])
const closedLe=(x,y)=>witness(bin(evaluate(y)-evaluate(x)),closedEq(add(x,bin(evaluate(y)-evaluate(x))),y))
const closedLt=(x,y)=>closedLe(s(x),y)
function powConst(a,k,value=bin(a**k)){let proof=use('power_start',bin(a));for(let j=1;j<=k;j++)proof=setPower(bin(a),s(bin(j-1)),bin(j),bin(a**j),closedEq(s(bin(j-1)),bin(j)),powerValue(bin(a),s(bin(j-1)),mul(bin(a**(j-1)),bin(a)),bin(a**j),closedEq(mul(bin(a**(j-1)),bin(a)),bin(a**j)),stepPower(bin(a),bin(j-1),bin(a**(j-1)),proof)));const v=bin(a**k);return powerValue(a,k,v,value,closedEq(v,value),setPower(a,bin(k),k,v,closedEq(bin(k),k),change(t=>P(t,bin(k),v),bin(a),a,closedEq(bin(a),a),proof)))}
const sq=x=>mul(x,x),twoN=mul(2,n)
function powBaseMono(a,b,n,x,y,h,p='hyp',q='hyp'){const [i,u,v]=vars('index aPow bPow');return invoke([i,u,v],[P(a,i,u),P(b,i,v)],le(u,v),[n,x,y],[p,q],apply('power_mono_base',[a,b],[h]))}
function powExpMul(a,n,x,m,y,p='hyp',q='hyp'){const [m0,y0]=vars('exponent result');return invoke([m0,y0],[P(x,m0,y0)],P(a,mul(n,m0),y0),[m,y],[q],apply('power_mul_exponents',[a,n,x],[p]))}
function powBasesMul(a,b,n,x,y,p='hyp',q='hyp'){const [i,u,v]=vars('exponent aPow bPow');return invoke([i,u,v],[P(a,i,u),P(b,i,v)],P(mul(a,b),i,mul(u,v)),[n,x,y],[p,q],use('power_mul_bases',a,b))}
const cancelLe=notLt(c,b,intro(conflict(mul(c,a),mul(b,a),timesLt(c,b,a,a,'hyp','hyp',refl(a)),convert(mul(b,a),mul(c,a),mul(a,b),mul(a,c),'hyp'))))
lemma('scope_bertrand_mul_le_cancel',[a,b,c],[lt(0,a),le(mul(a,b),mul(a,c))],le(b,c),cancelLe)
const mulCancelLe=(a,b,c,p,h)=>apply('scope_bertrand_mul_le_cancel',[a,b,c],[p,h])
// Combine a dyadic bound for n*(2n)^r with the exact quotient 2n/3.
const expectE=(q,e)=>add(e,mul(2,q))
const qLower=apply('quotient_lower',[twoN,3,q])
const le3=convert(mul(3,expectE(q,e)),mul(3,twoN),add(mul(3,e),mul(2,mul(3,q))),add(twoN,mul(2,twoN)),plus(mul(3,e),twoN,mul(2,mul(3,q)),mul(2,twoN),'hyp',times(2,2,mul(3,q),twoN,refl(2),qLower)))
const eLe=mulCancelLe(3,expectE(q,e),twoN,posSucc(2),le3)
const p4=powConst(2,2,4)
const v2=powExpMul(2,2,4,q,v,p4),w2=powExpMul(2,2,4,n,w,p4)
const prod2=sumPower(2,e,mul(2,q),t,v,'hyp',v2)
const upper=monoPow(2,expectE(q,e),twoN,mul(t,v),w,posSucc(1),eLe,prod2,w2)
const final=trans(mul(mul(n,u),v),mul(t,v),w,times(mul(n,u),t,v,v,'hyp',refl(v)),upper)
lemma('scope_bertrand_dyadic_finish',[n,r,u,q,v,w,e,t],[Q(twoN,3,q),P(4,q,v),P(4,n,w),P(2,e,t),le(mul(n,u),t),le(mul(3,e),twoN)],le(mul(mul(n,u),v),w),final)
// If both 2n and n are bounded by 2^m, n*(2n)^r ≤ 2^(m*(r+1)).
const simpleExp=mul(m,s(r)),simpleGoal=exists([tt],and(P(2,simpleExp,tt),le(mul(n,u),tt)))
const simplePow=powExpMul(2,m,z,r,x),simpleTot=sumPower(2,m,mul(m,r),z,x,'hyp',simplePow)
const simpleNext=setPower(2,add(m,mul(m,r)),simpleExp,mul(z,x),'ring',simpleTot)
const nLe=trans(n,twoN,z,witness(n,'ring'),'hyp')
const simpleLe=times(n,z,u,x,nLe,powBaseMono(twoN,z,r,u,x,'hyp'))
lemma('scope_bertrand_simple_dyadic',[n,r,u,m,z],[P(twoN,r,u),P(2,m,z),le(twoN,z)],simpleGoal,readPower(z,r,x,witness(mul(z,x),both(simpleNext,simpleLe))))
// Two small square-root cases use a block exponent: (a*2^d)^r with
// r=k*m and a^k ≤ 2^j implies (2n)^r ≤ 2^(j*m+d*r).
const blockExp=add(h,add(mul(j,m),mul(d,r)))
const blockGoal=exists([tt],and(P(2,blockExp,tt),le(mul(n,u),tt)))
const aPow=setPower(a,mul(k,m),r,AA,sym(),powExpMul(a,k,A,m,AA))
const bPow=powExpMul(2,j,B,m,BB)
const dPow=powExpMul(2,d,D,r,CC)
const coupled=powBasesMul(a,D,r,AA,CC,aPow,'hyp')
const compare1=powBaseMono(twoN,mul(a,D),r,u,mul(AA,CC),'hyp','hyp',coupled)
const compare2=times(AA,BB,CC,CC,powBaseMono(A,B,m,AA,BB,'hyp'),refl(CC))
const blockLe=times(n,H,u,mul(BB,CC),'hyp',trans(u,mul(AA,CC),mul(BB,CC),compare1,compare2))
const blockPartial=sumPower(2,mul(j,m),mul(d,r),BB,CC,bPow,dPow)
const blockPower=sumPower(2,h,add(mul(j,m),mul(d,r)),H,mul(BB,CC),'hyp',blockPartial)
lemma('scope_bertrand_block_dyadic',[n,r,u,a,k,m,d,j,h,A,B,D,H],[P(twoN,r,u),eq(r,mul(k,m)),P(a,k,A),P(2,j,B),le(A,B),P(2,d,D),le(twoN,mul(a,D)),P(2,h,H),le(n,H)],blockGoal,
 readPower(A,m,AA,readPower(B,m,BB,readPower(D,r,CC,witness(mul(H,mul(BB,CC)),both(blockPower,blockLe))))))
// Compute only fixed small powers in binary syntax, never unary megabytes.
const B512=bin(512),B1024=bin(1024),B64=bin(64),B128=bin(128),B256=bin(256),B2048=bin(2048)
const sqrtLo=apply('sqrt_lower',[twoN,r]),sqrtHi=apply('sqrt_upper',[twoN,r])
const s32=trans(sq(32),mul(2,B512),twoN,fromEq(sq(32),mul(2,B512),closedEq(sq(32),mul(2,B512))),times(2,2,B512,n,refl(2)))
lemma('scope_bertrand_sqrt_ge32',[n,r],[le(B512,n),S(twoN,r)],le(32,r),apply('le_sqrt_of_square_le',[twoN,32,r],[s32,'hyp']))
const ge32=apply('scope_bertrand_sqrt_ge32',[n,r])
const bound32=unsucc(twoN,mul(17,B64),change(t=>le(s(twoN),t),sq(s(r)),s(mul(17,B64)),via(sq(33),congr(x,sq(s(x)),r,32),closedEq(sq(33),s(mul(17,B64)))),sqrtHi))
const bound33=trans(twoN,sq(34),mul(5,B256),weaken(twoN,sq(34),change(t=>lt(twoN,t),sq(s(r)),sq(34),congr(x,sq(s(x)),r,33),sqrtHi)),closedLe(sq(34),mul(5,B256)))
const nBound=(U,h)=>mulCancelLe(2,n,B1024,posSucc(1),trans(twoN,U,mul(2,B1024),h,closedLe(U,mul(2,B1024))))
const blockAt=(a,k,m,d,j,h,A,B,D,H,bound)=>{const E=add(h,add(mul(j,m),mul(d,r)));return [E,apply('scope_bertrand_block_dyadic',[n,r,u,a,k,m,d,j,h,A,B,D,H],['hyp',via(evaluate(mul(k,m)), 'hyp',closedEq(evaluate(mul(k,m)),mul(k,m))),powConst(evaluate(a),evaluate(k)),powConst(2,evaluate(j)),closedLe(A,B),powConst(2,evaluate(d)),bound,powConst(2,evaluate(h)),nBound(mul(a,D),bound)])]}
const [E32,block32]=blockAt(17,4,8,6,17,10,bin(17**4),bin(2**17),B64,B1024,bound32)
const [E33,block33]=blockAt(5,3,11,8,7,10,bin(5**3),B128,B256,B1024,bound33)
const e32=trans(mul(3,add(10,add(mul(17,8),mul(6,32)))),mul(2,B512),twoN,closedLe(mul(3,add(10,add(mul(17,8),mul(6,32)))),mul(2,B512)),times(2,2,B512,n,refl(2)))
// Substitute r=32/33 only in the displayed exponent bound.
const e32Actual=change(x=>le(mul(3,add(10,add(mul(17,8),mul(6,x)))),twoN),32,r,sym(),e32)
const e33Const=closedLe(mul(3,add(10,add(mul(7,11),mul(8,33)))),sq(33))
const e33=change(x=>le(mul(3,add(10,add(mul(7,11),mul(8,x)))),sq(x)),33,r,sym(),e33Const)
const e33Actual=trans(mul(3,E33),sq(r),twoN,e33,sqrtLo)
const finishBlock=(E,proof,bound)=>obtain(tt,and(P(2,E,tt),le(mul(n,u),tt)),proof,unpack([P(2,E,tt),le(mul(n,u),tt)],'hyp',apply('scope_bertrand_dyadic_finish',[n,r,u,q,v,w,E,tt],['hyp','hyp','hyp','hyp','hyp',bound])))
// For 34≤r<40, 2n < 40^2 ≤ 2^11 and 33*(r+1)≤r².
const boundMiddle=trans(twoN,sq(40),B2048,weaken(twoN,sq(40),ltLe(twoN,sq(s(r)),sq(40),sqrtHi,times(s(r),40,s(r),40,'hyp','hyp'))),closedLe(sq(40),B2048))
lemma('scope_bertrand_scaling_assoc',[a,b,c,d,f],[],eq(mul(a,mul(b,mul(mul(c,d),f))),mul(mul(mul(a,c),d),mul(b,f))),'ring')
lemma('scope_bertrand_mul_succ_rhs',[a,b],[],eq(mul(a,s(b)),add(mul(a,b),a)),'ring')
const midLinear=via(mul(mul(3,11),s(r)),sym(use('mul_assoc',3,11,s(r))),mul(33,s(r)),congr(x,mul(x,s(r)),mul(3,11),33,closedEq(mul(3,11),33)),use('scope_bertrand_mul_succ_rhs',33,r))
const midExp=mul(11,s(r)),midBound=trans(mul(3,midExp),sq(r),twoN,
 convert(mul(3,midExp),sq(r),add(mul(33,r),33),sq(r),trans(add(mul(33,r),33),mul(34,r),sq(r),convert(add(mul(33,r),33),mul(34,r),add(mul(33,r),33),add(mul(33,r),r),plus(mul(33,r),mul(33,r),33,r,refl(mul(33,r)),trans(33,34,r,closedLe(33,34),'hyp'))),times(34,r,r,r,'hyp',refl(r))),midLinear),sqrtLo)
const midCase=finishBlock(midExp,apply('scope_bertrand_simple_dyadic',[n,r,u,11,B2048],['hyp',powConst(2,11),boundMiddle]),midBound)
// 8*(k+1)≤2^(k+1) for k≥5, by induction on offset from 5.
const off=i=>add(6,i),at=i=>{const [z]=vars('dyadicValue');return all(z,imp(P(2,off(i),z),le(mul(8,off(i)),z)))}
const dyBase=gen(z,intro(convert(mul(8,off(0)),z,mul(8,off(0)),B64,closedLe(mul(8,off(0)),B64),'rfl',samePower(2,off(0),B64,z,setPower(2,6,off(0),B64,closedEq(6,off(0)),powConst(2,6)),'hyp'))))
const dyPrev=invoke([x],[P(2,off(idx),x)],le(mul(8,off(idx)),x),[y])
const dyNext=setPower(2,s(off(idx)),off(s(idx)),mul(y,2),'ring',stepPower(2,off(idx),y))
// The preceding comparison needs the induction hypothesis on the doubled product.
const dyWeak=witness(mul(8,add(5,idx)),'ring')
const dyDouble=convert(mul(2,mul(8,off(idx))),mul(y,2),mul(mul(8,off(idx)),2),mul(y,2),times(mul(8,off(idx)),y,2,2,dyPrev,refl(2)))
const dyStep=gen(z,intro(readPower(2,off(idx),y,convert(mul(8,off(s(idx))),z,mul(8,off(s(idx))),mul(y,2),trans(mul(8,off(s(idx))),mul(2,mul(8,off(idx))),mul(y,2),dyWeak,dyDouble),'rfl',samePower(2,off(s(idx)),mul(y,2),z,dyNext,'hyp')))))
lemma('scope_bertrand_dyadic_eight_offset',[],[],all(idx,at(idx)),induct(idx,dyBase,dyStep))
const offEq=via(s(add(5,idx)),congr(x,s(x),k,add(5,idx),sym()),'ring')
const dyEight=obtain(idx,eq(add(5,idx),k),'hyp',change(x=>le(mul(8,x),z),off(idx),s(k),sym(offEq),invoke([x],[P(2,off(idx),x)],le(mul(8,off(idx)),x),[z],[change(x=>P(2,x,z),s(k),off(idx),offEq,'hyp')],spec(i,at(i),idx,use('scope_bertrand_dyadic_eight_offset')))))
lemma('scope_bertrand_dyadic_eight',[k,z],[le(5,k),P(2,s(k),z)],le(mul(8,s(k)),z),dyEight)
// Large root: floor(r/8)=k≥5, r+1≤8(k+1)≤2^(k+1).
const quotientK=apply('quotient_lower',[r,8,k])
const kLarge=toQuot(r,8,k,5,convert(mul(8,5),r,40,r,'hyp',closedEq(mul(8,5),40)),posSucc(7),'hyp')
const roof=trans(s(r),mul(8,s(k)),z,apply('quotient_upper',[r,8,k],[posSucc(7),'hyp']),apply('scope_bertrand_dyadic_eight',[k,z],[kLarge,'hyp']))
const twoNroof=weaken(twoN,mul(z,z),ltLe(twoN,sq(s(r)),mul(z,z),sqrtHi,times(s(r),z,s(r),z,roof,roof)))
const bigExp=mul(mul(2,s(k)),s(r)),bigPow=setPower(2,add(s(k),s(k)),mul(2,s(k)),mul(z,z),'ring',sumPower(2,s(k),s(k),z,z))
const kRoof=convert(mul(8,s(k)),add(r,8),add(mul(8,k),8),add(r,8),plus(mul(8,k),r,8,8,quotientK,refl(8)))
const scaled=convert(mul(4,mul(3,bigExp)),mul(3,mul(add(r,8),s(r))),mul(mul(8,s(k)),mul(3,s(r))),mul(add(r,8),mul(3,s(r))),times(mul(8,s(k)),add(r,8),mul(3,s(r)),mul(3,s(r)),kRoof,refl(mul(3,s(r)))),via(mul(mul(mul(4,2),s(k)),mul(3,s(r))),use('scope_bertrand_scaling_assoc',4,3,2,s(k),s(r)),congr(x,mul(mul(x,s(k)),mul(3,s(r))),mul(4,2),8,closedEq(mul(4,2),8))))
const le24=trans(24,40,r,closedLe(24,40),'hyp'),le28=trans(28,40,r,closedLe(28,40),'hyp')
const polynomial=convert(mul(3,mul(add(r,8),s(r))),mul(4,sq(r)),add(mul(3,sq(r)),add(mul(27,r),24)),add(mul(3,sq(r)),sq(r)),plus(mul(3,sq(r)),mul(3,sq(r)),add(mul(27,r),24),sq(r),refl(mul(3,sq(r))),trans(add(mul(27,r),24),mul(28,r),sq(r),convert(add(mul(27,r),24),mul(28,r),add(mul(27,r),24),add(mul(27,r),r),plus(mul(27,r),mul(27,r),24,r,refl(mul(27,r)),le24)),times(28,r,r,r,le28,refl(r)))))
const eBig=trans(mul(3,bigExp),sq(r),twoN,mulCancelLe(4,mul(3,bigExp),sq(r),posSucc(3),trans(mul(4,mul(3,bigExp)),mul(3,mul(add(r,8),s(r))),mul(4,sq(r)),scaled,polynomial)),sqrtLo)
const bigCase=readQ(r,8,k,readPower(2,s(k),z,finishBlock(bigExp,apply('scope_bertrand_simple_dyadic',[n,r,u,mul(2,s(k)),mul(z,z)],['hyp',bigPow,twoNroof]),eBig)))
const goal=le(mul(mul(n,u),v),w)
const otherwise=cases(goal,lt(r,40),midCase,have(le(40,r),notLt(r,40),bigCase))
// A no-32 branch gives 33≤r by 32≤r and strict neq. A no-33 branch gives 34≤r.
const branch33=have(le(33,r),strict32(),cases(goal,eq(r,33),finishBlock(E33,block33,e33Actual),have(le(34,r),strict33(),otherwise)))
function strict32(){return strict(32,r,ge32,intro(mp(eq(r,32),'hyp',sym())))}
function strict33(){return strict(33,r,'hyp',intro(mp(eq(r,33),'hyp',sym())))}
lemma('scope_bertrand_main_inequality_graph',[n,r,q,u,v,w],[le(B512,n),S(twoN,r),Q(twoN,3,q),P(twoN,r,u),P(4,q,v),P(4,n,w)],goal,cases(goal,eq(r,32),finishBlock(E32,block32,e32Actual),branch33))
const mainParams=[n,r,q,u,v,w], mainHyp=[le(B512,n),S(twoN,r),Q(twoN,3,q),P(twoN,r,u),P(4,q,v),P(4,n,w)]
lemma('scope_bertrand_main_case32',mainParams,[...mainHyp,eq(r,32)],goal,finishBlock(E32,block32,e32Actual))
lemma('scope_bertrand_main_case33',mainParams,[...mainHyp,eq(r,33)],goal,finishBlock(E33,block33,e33Actual))
lemma('scope_bertrand_main_case_mid',mainParams,[...mainHyp,le(34,r),lt(r,40)],goal,midCase)
lemma('scope_bertrand_main_case_big',mainParams,[...mainHyp,le(40,r)],goal,bigCase)
const branchIDs=['scope_bertrand_main_case32','scope_bertrand_main_case33','scope_bertrand_main_case_mid','scope_bertrand_main_case_big']
const formBranch=id=>{const row=entries.get(id);return every(row.xs,impl(...row.hs,row.goal))}
const closedPremises=branchIDs.map(formBranch)
function branchUse(id){const [nn,rr,qq,uu,vv,ww]=vars('freshN freshR freshQ freshU freshV freshW');const xs=[nn,rr,qq,uu,vv,ww],row=entries.get(id)
 // use a fresh alpha-equivalent pattern by reconstructing the six parameters
 const h=[le(B512,nn),S(mul(2,nn),rr),Q(mul(2,nn),3,qq),P(mul(2,nn),rr,uu),P(4,qq,vv),P(4,nn,ww)]
 const extra=id===branchIDs[0]?[eq(rr,32)]:id===branchIDs[1]?[eq(rr,33)]:id===branchIDs[2]?[le(34,rr),lt(rr,40)]:[le(40,rr)]
 return invoke(xs,[...h,...extra],le(mul(mul(nn,uu),vv),ww),mainParams)
}
const splitOtherwise=cases(goal,lt(r,40),branchUse(branchIDs[2]),have(le(40,r),notLt(r,40),branchUse(branchIDs[3])))
const split33=have(le(33,r),strict32(),cases(goal,eq(r,33),branchUse(branchIDs[1]),have(le(34,r),strict33(),splitOtherwise)))
const splitBody=cases(goal,eq(r,32),branchUse(branchIDs[0]),split33)
lemma('scope_bertrand_main_split_terminal',[],closedPremises,every(mainParams,impl(...mainHyp,goal)),gens(mainParams,intros(mainHyp.length,splitBody)))
const [a32,b32,d32,h32]=[bin(17**4),bin(2**17),B64,B1024]
lemma('scope_bertrand_num_pow17_4',[],[],P(17,4,a32),powConst(17,4))
lemma('scope_bertrand_num_pow2_17',[],[],P(2,17,b32),powConst(2,17))
lemma('scope_bertrand_num_17pow4_le_2pow17',[],[],le(a32,b32),closedLe(a32,b32))
const nums32=[P(17,4,a32),P(2,17,b32),le(a32,b32)]
const block32Light=apply('scope_bertrand_block_dyadic',[n,r,u,17,4,8,6,17,10,a32,b32,d32,h32],['hyp',via(32,'hyp',closedEq(32,mul(4,8))),'hyp','hyp','hyp',powConst(2,6),bound32,powConst(2,10),nBound(mul(17,d32),bound32)])
lemma('scope_bertrand_main_case32_conditional',[],nums32,formBranch(branchIDs[0]),gens(mainParams,intros(mainHyp.length+1,finishBlock(E32,block32Light,e32Actual))))
// Avoid evaluating huge numerals in any exported target or proof. 17²≤5·64
// and 5²≤32; combine exact PA powers and monotonic multiplication symbolically.
const p17sq=powConst(17,2,bin(289)),p2six=powConst(2,6,B64),p2five=powConst(2,5,32)
const squareGraph=a=>stepPower(a,1,a,onePower(a))
const px=setPower(17,mul(2,2),4,mul(bin(289),bin(289)),closedEq(mul(2,2),4),powExpMul(17,2,bin(289),2,mul(bin(289),bin(289)),p17sq,squareGraph(bin(289))))
const p2twelve=powExpMul(2,6,B64,2,mul(B64,B64),p2six,squareGraph(B64))
const py=setPower(2,add(5,mul(6,2)),17,mul(32,mul(B64,B64)),closedEq(add(5,mul(6,2)),17),sumPower(2,5,mul(6,2),32,mul(B64,B64),p2five,p2twelve))
lemma('scope_bertrand_square_mul_order',[a,b],[],eq(mul(mul(a,b),mul(a,b)),mul(mul(a,a),mul(b,b))),'ring')
const blockUpper=trans(mul(bin(289),bin(289)),mul(mul(5,B64),mul(5,B64)),mul(32,mul(B64,B64)),
 times(bin(289),mul(5,B64),bin(289),mul(5,B64),closedLe(bin(289),mul(5,B64)),closedLe(bin(289),mul(5,B64))),
 convert(mul(mul(5,B64),mul(5,B64)),mul(32,mul(B64,B64)),mul(mul(5,5),mul(B64,B64)),mul(32,mul(B64,B64)),times(mul(5,5),32,mul(B64,B64),mul(B64,B64),closedLe(mul(5,5),32),refl(mul(B64,B64))),use('scope_bertrand_square_mul_order',5,B64),'rfl'))
lemma('scope_bertrand_num_block17_bound',[x,y],[P(17,4,x),P(2,17,y)],le(x,y),convert(x,y,mul(bin(289),bin(289)),mul(32,mul(B64,B64)),blockUpper,samePower(17,4,x,mul(bin(289),bin(289)),'hyp',px),samePower(2,17,mul(32,mul(B64,B64)),y,py,'hyp')))
const block17Prem=every([x,y],impl(P(17,4,x),P(2,17,y),le(x,y)))
const [bx,by]=vars('compactBlockA compactBlockB')
const block32Compact=readPower(17,4,AA,readPower(2,17,BB,finishBlock(E32,
 apply('scope_bertrand_block_dyadic',[n,r,u,17,4,8,6,17,10,AA,BB,B64,B1024],['hyp',via(32,'hyp',closedEq(32,mul(4,8))),'hyp','hyp',invoke([bx,by],[P(17,4,bx),P(2,17,by)],le(bx,by),[AA,BB]),p2six,bound32,powConst(2,10),nBound(mul(17,B64),bound32)]),e32Actual)))
lemma('scope_bertrand_main_case32_compact',[],[block17Prem],formBranch(branchIDs[0]),gens(mainParams,intros(mainHyp.length+1,block32Compact)))
if(!process.env.BERTRAND_MAIN_LIB){
const id=process.argv[2]??'scope_bertrand_main_inequality_graph',req=request(id),task=[req[0],req[1],'?'];if(process.env.DUMP_DIR){const fs=await import('node:fs');fs.mkdirSync(process.env.DUMP_DIR,{recursive:true});fs.writeFileSync(process.env.DUMP_DIR+'/task.json',JSON.stringify(task)+'\n');fs.writeFileSync(process.env.DUMP_DIR+'/proof.json',JSON.stringify(req)+'\n');process.exit(0)}if(process.env.BUILD_ONLY){console.log(id,JSON.stringify(task).length,JSON.stringify(req).length);if(process.env.TRACE_PATH){let path=JSON.parse(process.env.TRACE_PATH),node=req;for(let i=0;i<path.length;i++){if(i===3)console.log('row',node[0]);node=node[path[i]];if(i>=3)console.log(i,path[i],JSON.stringify(node).slice(0,1200))}}process.exit(0)}const worker=prover([])
try{if(process.env.TRIAL_ONLY){const r=await worker.trials(task,[req[2]]);console.log(JSON.stringify(r.results?.[0]?.issues?.slice(0,8)),r.ok)}else{const r=await worker.verify(task,req);console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,2)));if(r.ok&&r.kernel)saveResult(r,here('.work/bertrand-actual/graph-'+id))}}finally{await worker.close()}
}
