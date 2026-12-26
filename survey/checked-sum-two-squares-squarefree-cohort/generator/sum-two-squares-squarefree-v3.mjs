import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries,instantiate} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {prime as Pr,divides as dvd} from '../tools/sequence.mjs'
import {power as P,quotient as Q,modEq as M,coprime as C} from '../tools/graphs.mjs'
import {mtrans,msym,changeM} from '../tools/modular.mjs'
import {iff,forward,reverse,pos,factor} from '../tools/divisibility.mjs'
import {bound,primeNu} from '../tools/prime.mjs'
import {readPower} from '../tools/recursion.mjs'
import {strongInduction,withPrime} from '../tools/prime-divisors.mjs'
import {dividesThrough} from '../tools/euclid.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {readFileSync} from 'node:fs'
const [p,n,k,l,w,t,x,q,d,y,m]=vars('prime n factor half power root x divisor d y m')
function liftRaw(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,liftRaw(a[0],[x,...ctx]))}return [op,...a.map(x=>liftRaw(x,ctx))]}
const priorRaw=JSON.parse(readFileSync('.work/quadratic-negone-checked/task.json'))[1][2],crtRaw=JSON.parse(readFileSync('.work/sum-two-squares-crt-checked/task.json'))[1]
const prior=liftRaw(priorRaw),crt=liftRaw(crtRaw);let core=prior,formal=[];for(let j=0;j<4;j++){formal.push(core.x);core=core.args[0]}
const [,crtDiv,crtMul]=crt, disp=(f)=>{let out=f,vs=[];while(out?.op==='all'){vs.push(out.x);out=out.args[0]}return [vs,out]}
const [dvars,dcore]=disp(crtDiv),[mvars,mcore]=disp(crtMul)
const sq=a=>mul(a,a),norm=a=>add(sq(a),1),R=(n,a)=>M(n,norm(a),0),Root=n=>{const a=v('root');return ex(a,R(n,a))}
const MP=p=>neg(M(4,p,3)),SF=n=>{const a=v('squareDivisor');return all(a,imp(dvd(sq(a),n),eq(a,1)))},Good=n=>{const a=v('primeDivisor');return all(a,impl(Pr(a),dvd(a,n),MP(a)))}
const rootDiv=(m,n)=>ap(instantiate(dvars,dcore,[m,n],left(crtMul)),[dvd(m,n),'hyp'],[Root(n),'hyp'])
const rootMul=(m,n)=>ap(instantiate(mvars,mcore,[m,n],right(crtDiv)),[C(m,n),'hyp'],[Root(m),'hyp'],[Root(n),'hyp'])
const f=eq(s(k),p),rootK=ex(t,M(p,sq(t),k)),pPos=leLt(0,1,p,zero(1),bound(p))
const predPlus=change(a=>M(p,a,0),p,add(k,1),via(s(k),sym(),'ring'),use('nat_modulus_mod_eq_zero',p))
const toNorm=mtrans(p,norm(t),add(k,1),0,apply('nat_mod_eq_add_right',[p,sq(t),k,1]),predPlus)
const fromNorm=apply('nat_mod_eq_add_right_cancel_prime',[p,sq(t),k,1],
[mtrans(p,norm(t),0,add(k,1),'hyp',msym(p,add(k,1),0,predPlus))])
const priorLaw=ap(instantiate(formal,core,[p,k,l,w],'hyp'),[Pr(p),'hyp'],[f,'hyp'],[Q(p,2,l),'hyp'],[P(k,l,w),'hyp'])
lemma('s2s_prime_root_four',[p],[prior,Pr(p)],iff(Root(p),MP(p)),
obtain(k,eq(p,s(k)),posPred(p,pPos),have(f,sym(),obtain(l,Q(p,2,l),use('quotient_total',p,2),readPower(k,l,w,
both(intro(forward(rootK,MP(p),priorLaw,obtain(t,R(p,t),'hyp',witness(t,fromNorm)))),
     intro(obtain(t,M(p,sq(t),k),reverse(rootK,MP(p),priorLaw),witness(t,toNorm)))))))))
lemma('s2s_root_no_bad_prime',[p,n],[prior,crt,Pr(p),dvd(p,n),Root(n)],MP(p),
forward(Root(p),MP(p),apply('s2s_prime_root_four',[p]),rootDiv(p,n)))
lemma('s2s_sf_nonzero',[n],[SF(n)],neg(eq(n,0)),
intro(mp(eq(0,1),ne(0,1,witness(0)),invoke([d],[dvd(sq(d),n)],eq(d,1),[0],
[change(z=>dvd(sq(0),z),0,n,sym(),witness(0))]))))
const product=eq(mul(p,k),n),kDvd=witness(p,via(mul(p,k),'ring','hyp'))
const sfFactor=gen(d,intro(invoke([x],[dvd(sq(x),n)],eq(x,1),[d],[dividesThrough(sq(d),k,n,'hyp',kDvd)])))
lemma('s2s_sf_factor',[n,p,k],[SF(n),product],SF(k),sfFactor)
const notDiv=intro(factor(p,k,x,mp(eq(p,1),primeNu(p),invoke([d],[dvd(sq(d),n)],eq(d,1),[p],
[witness(x,via(mul(p,mul(p,x)),'ring',mul(p,k),rw(mul(p,x),k,'hyp'),'hyp'))]))))
lemma('s2s_sf_prime_coprime',[n,p,k],[SF(n),Pr(p),product],C(p,k),reverse(C(p,k),neg(dvd(p,k)),apply('nat_prime_coprime_iff_not_dvd',[p,k]),notDiv))
const kPos=pos(k,intro(mp(eq(n,0),apply('s2s_sf_nonzero',[n]),via(mul(p,k),sym(),rw(k,0,'hyp')))))
lemma('s2s_sf_factor_decrease',[n,p,k],[SF(n),Pr(p),product],lt(k,n),
change(z=>lt(z,n),mul(1,k),k,'ring',change(z=>lt(mul(1,k),z),mul(p,k),n,'hyp',timesLt(1,p,k,k,bound(p),kPos,refl(k)))))
const goodFactor=gens([q],intros(2,invoke([d],[Pr(d),dvd(d,n)],MP(d),[q],['hyp',dividesThrough(q,k,n,'hyp',kDvd)])))
lemma('s2s_good_factor',[n,p,k],[Good(n),product],Good(k),goodFactor)
const prop=n=>impl(SF(n),Good(n),Root(n))
const rootOne=n=>change(v=>Root(v),1,n,sym(),witness(0,use('nat_mod_eq_one',norm(0),0)))
const step=(n,ih)=>intros(2,cases(Root(n),eq(n,1),rootOne(n),
withPrime(n,p,factor(p,n,k,
have(SF(k),apply('s2s_sf_factor',[n,p,k]),
have(Good(k),apply('s2s_good_factor',[n,p,k]),
have(Root(k),ap(ih(k,apply('s2s_sf_factor_decrease',[n,p,k])),[SF(k),'hyp'],[Good(k),'hyp']),
have(C(p,k),apply('s2s_sf_prime_coprime',[n,p,k]),
have(Root(p),reverse(Root(p),MP(p),apply('s2s_prime_root_four',[p]),invoke([q],[Pr(q),dvd(q,n)],MP(q),[p])),
change(v=>Root(v),mul(p,k),n,'hyp',rootMul(p,k)))))))))))
lemma('s2s_sf_good_root',[],[prior,crt],all(n,prop(n)),strongInduction(prop,step))
const names=['s2s_root_no_bad_prime','s2s_sf_good_root']
const forwardClaim=every([p,n],impl(Pr(p),dvd(p,n),Root(n),MP(p)))
const backClaim=all(n,prop(n))
lemma('scope_s2s_sf_linked',[],[prior,crt],and(forwardClaim,backClaim),
both(gens([p,n],intros(3,apply('s2s_root_no_bad_prime',[p,n]))),apply('s2s_sf_good_root',[])))
const proof=request('scope_s2s_sf_linked'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
