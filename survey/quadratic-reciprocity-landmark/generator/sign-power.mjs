import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {power as Pow,modEq as M,even as Ev} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred} from '../../tools/order.mjs'
import {forward,reverse,iff,pos} from '../../tools/divisibility.mjs'
import {peelPower} from '../../tools/power.mjs'
import {msym,mtrans,changeM,sameMod} from '../../tools/modular.mjs'
process.env.EULER_SIGMA_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
const [p,b,k,x,y,t,u]=vars('prime pred exponent power prev t u')
const bSquare=obtain(t,eq(b,s(t)),posPred(b,'hyp'),witnesses([0,t],rw(p,s(b),'hyp',rw(b,s(t),'hyp','ring'))))
lemma('scope_qr_pred_square_mod_one',[p,b],[eq(p,s(b)),lt(0,b)],M(p,mul(b,b),1),bSquare)
const goal=(k,x)=>and(imp(Ev(k),M(p,x,1)),imp(neg(Ev(k)),M(p,x,b)))
const prop=k=>all(x,imp(Pow(b,k,x),goal(k,x)))
const base=gen(x,intro(both(intro(change(t=>M(p,t,1),1,x,sym(apply('power_at_zero',[b,x])),use('nat_mod_eq_refl',p,1))),intro(absurd(mp(Ev(0),'hyp',witness(0,'ring')))))))
const ih=invoke([u],[Pow(b,k,u)],goal(k,u),[y])
const evenNext=apply('nat_even_add_one',[k])
const nEven=intro(mp(Ev(s(k)),'hyp',change(t=>Ev(t),add(k,1),s(k),'ring',reverse(Ev(add(k,1)),neg(Ev(k)),evenNext,'hyp'))))
const oldNeg=forward(Ev(add(k,1)),neg(Ev(k)),evenNext,change(t=>Ev(t),s(k),add(k,1),'ring','hyp'))
const oldPos=['dne',intro(mp(Ev(s(k)),'hyp',change(t=>Ev(t),add(k,1),s(k),'ring',reverse(Ev(add(k,1)),neg(Ev(k)),evenNext,'hyp'))))]
const mEven=mp(Ev(k),left(imp(neg(Ev(k)),M(p,y,b)),ih),oldPos)
const mOdd=mp(neg(Ev(k)),right(imp(Ev(k),M(p,y,1)),ih),oldNeg)
const evenProduct=change(t=>M(p,t,b),mul(y,b),x,sym(),changeM(p,mul(y,b),b,mul(y,b),mul(1,b),apply('nat_mod_eq_mul_right',[p,y,1,b],[mEven])))
const oddProduct=change(t=>M(p,t,1),mul(y,b),x,sym(),mtrans(p,mul(y,b),mul(b,b),1,apply('nat_mod_eq_mul_right',[p,y,b,b],[mOdd]),apply('scope_qr_pred_square_mod_one',[p,b])))
const step=gen(x,intro(peelPower(b,k,x,y,both(intro(oddProduct),intro(evenProduct)))))
lemma('scope_qr_pred_power_parity',[p,b],[eq(p,s(b)),lt(0,b)],all(k,prop(k)),induct(k,base,step))
if(!process.env.QR_SIGN_POWER_LIB)await finish(process.argv[2]??'scope_qr_pred_power_parity','.work/quadratic-reciprocity')
