import '../../tools/proofs.mjs'
import fs from 'node:fs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {quotient as Q,remainder as R,modEq as M,even as Ev,power as Pow} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred} from '../../tools/order.mjs'
import {forward,reverse,iff,pos,dvdLE,addRightCan} from '../../tools/divisibility.mjs'
import {msym,mtrans,changeM,sameMod} from '../../tools/modular.mjs'
import {oneMod,toMod} from '../../tools/parity.mjs'
import {isOdd,evenDvd} from '../../tools/even.mjs'
import {samePower} from '../../tools/recursion.mjs'
import {count} from '../../tools/count-graph.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_TERMINAL_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
await import('./reciprocity-terminal.mjs')
const [p,a,l,b,z,k,w,h0,h1,h2,h3,h4,h5]=vars('p a half predecessor power count sign h0 h1 h2 h3 h4 h5')
function lift(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,lift(a[0],[x,...ctx]))}return [op,...a.map(x=>lift(x,ctx))]}
const raw=path=>JSON.parse(fs.readFileSync(new URL(path,import.meta.url),'utf8'))
const Gauss=lift(raw('graph-scope_qr_gauss_power_congruence/task.json')[1]),Euler=lift(raw('euler-prior-formula.json'))
const Beta=lift(raw('euler-prior-formula.json')[1]),rest=lift(raw('euler-prior-formula.json')[2])
const H=(p,a,l)=>i=>{const [r]=vars('residue');return exists([r],and(R(mul(a,s(i)),p,r),lt(l,r)))}
const C=(p,a,l,k)=>count(H(p,a,l),l,k)
const hs=[Pr(p),Q(p,2,l),eq(p,s(b)),neg(dvd(p,a)),Pow(a,l,z),C(p,a,l,k),Pow(b,k,w)]
const gs=(p,a,l,z,k,w)=>[Pr(p),eq(p,s(add(l,l))),neg(dvd(p,a)),Pow(a,l,z),C(p,a,l,k),Pow(add(l,l),k,w)]
const eqHalf=apply('scope_qr_odd_prime_half',[p,l])
// Calculator proof of b=l+l by successor injectivity.
const bHalf=addRightCan(b,add(l,l),1,via(s(b),'ring',p,sym(),s(add(l,l)),eqHalf,'ring'))
const odd=invoke([h0,h1,h2,h3,h4,h5],gs(h0,h1,h2,h3,h4,h5),M(h0,h3,h5),[p,a,l,z,k,w],
 ['hyp',eqHalf,'hyp','hyp','hyp',change(t=>Pow(t,k,w),b,add(l,l),bHalf,'hyp')])
const q2=apply('division_quotient',[2,2,1,0],[both(witness(1),'ring')])
const lEq=apply('quotient_unique',[2,2,l,1],[change(t=>Q(t,2,l),p,2,'hyp','hyp'),q2])
const bOne=addRightCan(b,1,1,via(s(b),'ring',p,sym(),2,'hyp','ring'))
const eZ=samePower(a,1,z,a,change(t=>Pow(a,t,z),l,1,lEq,'hyp'),use('power_at_one',a))
const eW=samePower(1,k,w,1,change(t=>Pow(t,k,w),b,1,bOne,'hyp'),use('power_one_base',k))
const noDvd2=intro(mp(dvd(p,a),'hyp',change(t=>dvd(t,a),2,p,sym(),'hyp')))
const oddA=toMod(a,2,1,isOdd(a,intro(mp(dvd(2,a),noDvd2,evenDvd(a)))))
const twoBranch=change(t=>M(t,z,w),2,p,sym(),changeM(2,z,w,a,1,oddA,sym(eZ),sym(eW)))
lemma('scope_gauss_aux_full',[p,a,l,b,z,k,w],[Gauss,...hs],M(p,z,w),cases(M(p,z,w),eq(p,2),twoBranch,odd))
const goal=every([p,a,l,b,z,k,w],impl(...hs,M(p,z,w)))
lemma('scope_gauss_aux_bundle',[],[Gauss,Euler],and(Beta,goal),both(left(rest),gens([p,a,l,b,z,k,w],intros(7,apply('scope_gauss_aux_full',[p,a,l,b,z,k,w])))))
await finish(process.argv[2]??'scope_gauss_aux_bundle','.work/quadratic-reciprocity')
