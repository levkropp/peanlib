import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries,instantiate} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {prime as Pr,divides as dvd} from '../tools/sequence.mjs'
import {power as P,modEq as M,even as E} from '../tools/graphs.mjs'
import {iff,forward,reverse,pos,factor} from '../tools/divisibility.mjs'
import {bound,primeNu} from '../tools/prime.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {evenDvd} from '../tools/even.mjs'
import {dividesThrough} from '../tools/euclid.mjs'
import {valuation as V,valAt} from './valuation-helper/valuation-helpers-next.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {readFileSync} from 'node:fs'
const [n,p,a,b,e,f,z,k,t,x,y,u,w]=vars('n p a b exponent bExponent nExponent k t x y u w')
const sq=x=>mul(x,x),sum=(x,y)=>add(sq(x),sq(y)),Root=n=>{const a=v('root');return ex(a,M(n,add(sq(a),1),0))}
const SF=n=>{const a=v('squareDivisor');return all(a,imp(dvd(sq(a),n),eq(a,1)))}
const Good=n=>{const a=v('primeDivisor');return all(a,impl(Pr(a),dvd(a,n),neg(M(4,a,3))))}
const Sum=n=>{const [x,y]=vars('x y');return exists([x,y],eq(n,sum(x,y)))},Decomp=n=>{const [a,b]=vars('a b');return exists([a,b],and(eq(n,mul(sq(a),b)),Root(b)))}
const Par=n=>{const [p,e]=vars('prime valuation');return every([p,e],impl(Pr(p),dvd(p,n),neg(eq(n,0)),M(4,p,3),V(p,n,e),E(e)))}
const readVal=(p,n,z,body)=>obtain(z,V(p,n,z),use('scope_valuation_val_total',p,n),body)
const vMul=(p,a,b,z,e,f,proofs)=>{const [Z,E,F]=vars('result left right');return invoke([Z,E,F],[V(p,mul(a,b),Z),V(p,a,E),V(p,b,F)],eq(Z,add(E,F)),[z,e,f],['hyp','hyp','hyp'],apply('scope_valuation_val_mul_prime',[p,a,b],proofs))}
const n0=neg(eq(n,0)),scaled=eq(n,mul(sq(a),b))
const aNZ=intro(mp(eq(n,0),'hyp',via(mul(sq(a),b),'hyp',rw(a,0,'hyp'))))
const bNZ=intro(mp(eq(n,0),'hyp',via(mul(sq(a),b),'hyp',rw(b,0,'hyp'))))
const vN=(p,n,z)=>change(t=>V(p,t,z),n,mul(sq(a),b),'hyp','hyp')
lemma('s2s_val_scaled',[p,n,a,b,z,e,f],[Pr(p),n0,scaled,V(p,n,z),V(p,a,e),V(p,b,f)],eq(z,add(add(e,e),f)),
have(neg(eq(a,0)),aNZ,have(neg(eq(b,0)),bNZ,have(neg(eq(sq(a),0)),apply('product_nonzero',[a,a]),
have(V(p,mul(sq(a),b),z),vN(p,n,z),readVal(p,sq(a),k,
via(add(k,f),vMul(p,sq(a),b,z,k,f,['hyp','hyp','hyp']),
rw(k,add(e,e),vMul(p,a,a,k,e,e,['hyp','hyp','hyp'])))))))))
const valOneDvd=(p,n,k)=>{const t=v('power');return all(t,imp(P(p,k,t),dvd(t,n)))}
const vLow=(p,n,k)=>valAt(p,n,e=>le(k,e))
const divIff=(p,n,k)=>apply('scope_valuation_pow_dvd_iff_prime',[p,n,k])
const qDvdToOne=gen(t,intro(change(v=>dvd(v,b),p,t,samePower(p,1,p,t,use('power_at_one',p),'hyp'),'hyp')))
const valLe1=invoke([x],[V(p,b,x)],le(1,x),[f],['hyp'],forward(valOneDvd(p,b,1),vLow(p,b,1),divIff(p,b,1),qDvdToOne))
const valBig=gen(x,intro(change(v=>le(2,v),f,x,sym(apply('scope_valuation_val_unique',[p,b,x,f])),'hyp')))
const squareDiv=invoke([x],[P(p,2,x)],dvd(x,b),[sq(p)],[use('power_at_two',p)],reverse(valOneDvd(p,b,2),vLow(p,b,2),divIff(p,b,2),valBig))
const noBig=intro(mp(eq(p,1),primeNu(p),invoke([x],[dvd(sq(x),b)],eq(x,1),[p],[squareDiv])))
lemma('s2s_sf_val_one',[p,b,f],[Pr(p),SF(b),neg(eq(b,0)),dvd(p,b),V(p,b,f)],eq(f,1),
eqLE(f,1,unsucc(f,1,notLe(2,f,noBig)),valLe1))
function liftRaw(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,liftRaw(a[0],[x,...ctx]))}return [op,...a.map(x=>liftRaw(x,ctx))]}
const load=(path,n)=>{let f=JSON.parse(readFileSync(path))[1];for(let i=0;i<n;i++){if(f[0]!=='imp')throw Error('not imp');f=f[2]}return liftRaw(f)}
const sf=load('.work/sum-two-squares-squarefree-checked/task.json',2),decomp=load('.work/sum-two-squares-decomp-linked-checked/task.json',2)
const sfd=load('.work/sum-two-squares-sf-decomp-recheck-inputs/task.json',0),[,fwd,bwd]=sf
const fwdRoot=(p,b)=>{const x=fwd.x,y=fwd.args[0].x;return ap(instantiate([x,y],fwd.args[0].args[0],[p,b],left(bwd)),[Pr(p),'hyp'],[dvd(p,b),'hyp'],[Root(b),'hyp'])}
const bwdRoot=b=>ap(instantiate([bwd.x],bwd.args[0],[b],right(fwd)),[SF(b),'hyp'],[Good(b),'hyp'])
const decompAt=n=>instantiate([decomp.x],decomp.args[0],[n],'hyp')
const fromSum=forward(Sum(n),Decomp(n),decompAt(n),'hyp')
const toSum=reverse(Sum(n),Decomp(n),decompAt(n),'hyp')
const noDiv=intro(mp(M(4,p,3),fwdRoot(p,b),'hyp'))
const vFzero=invoke([x],[V(p,b,x)],eq(x,0),[f],['hyp'],apply('scope_valuation_val_of_not_dvd',[p,b],[noDiv]))
const valEq=apply('s2s_val_scaled',[p,n,a,b,z,e,f])
const evenVal=witness(e,via(add(add(e,e),f),valEq,rw(f,0,vFzero)))
const fwdVal=gens([p,z],intros(5,obtainAll([a,b],and(scaled,Root(b)),fromSum,unpack([scaled,Root(b)],'hyp',
readVal(p,a,e,readVal(p,b,f,evenVal))))))
lemma('s2s_parity_forward',[n],[sf,decomp,Sum(n)],Par(n),fwdVal)
const reverseParts=[lt(0,b),lt(0,a),eq(mul(sq(a),b),n),SF(b)]
const sfD=mp(lt(0,n),instantiate([sfd.x],sfd.args[0],[n],'hyp'),pos(n))
const qDvdN=dividesThrough(p,b,n,'hyp',witness(sq(a),via(mul(sq(a),b),'ring',sym())))
// Convert the actual previous parity assumption on the original n.
const parEven=invoke([x,y],[Pr(x),dvd(x,n),n0,M(4,x,3),V(x,n,y)],E(y),[p,z],['hyp',qDvdN,'hyp','hyp','hyp'])
const fOne=apply('s2s_sf_val_one',[p,b,f],['hyp','hyp',bNZ,'hyp','hyp'])
const valOddEq=via(add(add(e,e),f),valEq,rw(f,1,fOne,rw(add(e,e),mul(2,e),'ring')))
const oddContra=mp(dvd(2,add(mul(2,e),1)),apply('nat_two_not_dvd_two_mul_add_one',[e]),
change(v=>dvd(2,v),z,add(mul(2,e),1),valOddEq,evenDvd(z,parEven)))
const proveGood=gen(p,intros(3,readVal(p,a,e,readVal(p,b,f,readVal(p,n,z,oddContra)))))
const reverseStep=have(scaled,sym(),have(Good(b),proveGood,have(Root(b),bwdRoot(b),reverse(Sum(n),Decomp(n),decompAt(n),witnesses([a,b],both('hyp','hyp'))))))
lemma('s2s_parity_backward',[n],[sf,decomp,sfd,Par(n)],Sum(n),
cases(Sum(n),eq(n,0),witnesses([0,0],via(0,'hyp','ring')),
obtainAll([b,a],conj(...reverseParts),sfD,unpack(reverseParts,'hyp',reverseStep))))
const target=all(n,iff(Sum(n),Par(n))),powerTotal=every([p,e],ex(u,P(p,e,u)))
lemma('scope_s2s_full_valuation_linked',[],[sf,decomp,sfd],and(target,powerTotal),both(gen(n,both(intro(apply('s2s_parity_forward',[n])),intro(apply('s2s_parity_backward',[n])))),gens([p,e],use('power_total',p,e))))
const proof=request('scope_s2s_full_valuation_linked'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
