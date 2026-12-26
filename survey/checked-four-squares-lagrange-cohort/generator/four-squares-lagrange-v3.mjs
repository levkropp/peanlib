import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries,instantiate} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {prime as Pr,divides as dvd} from '../tools/sequence.mjs'
import {even as E,odd as O} from '../tools/graphs.mjs'
import {pos,factor} from '../tools/divisibility.mjs'
import {bound} from '../tools/prime.mjs'
import {odd} from '../tools/odd.mjs'
import {strongInduction,withPrime} from '../tools/prime-divisors.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {readFileSync} from 'node:fs'
const [p,m,k,r,a,b,c,d,n]=vars('prime multiplier half descent a b c d n')
const ts=[a,b,c,d],us=vars('x y z w'),vs=vars('q0 q1 q2 q3')
const sq=x=>mul(x,x),sum=(...xs)=>xs.reduce((a,b)=>add(a,b)),norm=(...xs)=>sum(...xs.map(sq)),twice=x=>mul(2,x)
const Rep=n=>{const xs=vars('a b c d');return exists(xs,eq(norm(...xs),n))}
const Desc=(m,p)=>{const r=v('smaller');return ex(r,conj(lt(0,r),lt(r,m),Rep(mul(r,p))))}
function liftRaw(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,liftRaw(a[0],[x,...ctx]))}return [op,...a.map(x=>liftRaw(x,ctx))]}
const load=(file,k=0)=>{let f=JSON.parse(readFileSync(file))[1];for(let i=0;i<k;i++){if(f[0]!=='imp')throw Error('bad antecedent');f=f[2]}return liftRaw(f)}
const initial=load('.work/four-squares-initial-checked/task.json'),half=load('.work/four-squares-half-checked/task.json'),descent=load('.work/four-squares-odd-descent-planned-task.json',2),base=load('.work/four-squares-base-checked/task.json')
function fields(f){const xs=[];while(Array.isArray(f)&&f[0]==='and'){xs.push(f[1]);f=f[2]}xs.push(f);return xs}
function proj(i,fs,d='hyp'){if(fs.length===1)return d;if(i===0)return left(conj(...fs.slice(1)),d);return proj(i-1,fs.slice(1),right(fs[0],d))}
function law(f,ts,d='hyp'){let core=f,vs=[];while(core?.op==='all'){vs.push(core.x);core=core.args[0]}return instantiate(vs,core,ts,d)}
const bfs=fields(base)
const mEq=m=>eq(norm(...ts),mul(m,p)),halfE=m=>eq(m,add(k,k))
const stepProp=m=>impl(lt(0,m),lt(m,p),Rep(mul(m,p)),Rep(p))
const halve=(m)=>ap(law(half,[...ts,mul(k,p)]),[eq(norm(...ts),twice(mul(k,p))),via(mul(m,p),'hyp',mul(add(k,k),p),rw(m,add(k,k),'hyp'),'ring')])
const kPos=m=>pos(k,intro(mp(eq(0,m),ne(0,m,'hyp'),via(add(k,k),rw(k,0,'hyp'),sym()))))
const kLt=m=>change(v=>lt(k,v),add(k,k),m,sym(),change(v=>lt(v,add(k,k)),add(0,k),k,'ring',plusLt(0,k,k,k,kPos(m),refl(k))))
const mBig=m=>strict(1,m,'hyp',intro(mp(eq(m,1),'hyp',sym())))
const primeStep=(m,ih)=>intros(3,
cases(Rep(p),eq(m,1),change(v=>Rep(v),mul(m,p),p,rw(m,1,'hyp'),'hyp'),
obtainAll(ts,mEq(m),'hyp',
cases(Rep(p),E(m),obtain(k,halfE(m),'hyp',ap(ih(k,kLt(m)),[lt(0,k),kPos(m)],[lt(k,p),ltLe(k,m,p,kLt(m),weaken(m,p))],[Rep(mul(k,p)),halve(m)])),
obtain(r,conj(lt(0,r),lt(r,m),Rep(mul(r,p))),ap(law(descent,[p,m,...ts]),[Pr(p),'hyp'],[lt(1,m),mBig(m)],[lt(m,p),'hyp'],[O(m),odd(m,'hyp')],[mEq(m),'hyp']),
unpack([lt(0,r),lt(r,m),Rep(mul(r,p))],'hyp',ap(ih(r,'hyp'),[lt(0,r),'hyp'],[lt(r,p),ltLe(r,m,p,'hyp',weaken(m,p))],[Rep(mul(r,p)),'hyp'])))))))
lemma('f4_prime_induction',[p],[Pr(p),half,descent],all(m,stepProp(m)),strongInduction(stepProp,primeStep))
const initParts=[lt(0,m),lt(m,p),eq(add(add(sq(a),sq(b)),1),mul(m,p))]
const initGoal=exists([a,b,m],conj(...initParts))
lemma('f4_prime_rep',[p],[Pr(p),initial,half,descent],Rep(p),
obtainAll([a,b,m],conj(...initParts),mp(Pr(p),law(initial,[p])),unpack(initParts,'hyp',
invoke([k],[lt(0,k),lt(k,p),Rep(mul(k,p))],Rep(p),[m],['hyp','hyp',witnesses([a,b,1,0],via(add(add(sq(a),sq(b)),1),'ring','hyp'))],apply('f4_prime_induction',[p])))))
const product=(p,k)=>{const prod=law(bfs[1],[...ts,...us],proj(1,bfs)),rhs=mul(norm(...ts),norm(...us))
return obtainAll(vs,eq(norm(...vs),rhs),prod,witnesses(vs,
via(rhs,'hyp',mul(p,k),rw(norm(...ts),p,'hyp',rw(norm(...us),k,'hyp')),'hyp')))}
const nPos=n=>pos(n)
const kPosN=n=>pos(k,intro(mp(eq(n,0),'hyp',via(mul(p,k),sym(),rw(k,0,'hyp')))))
const kLtN=n=>change(v=>lt(v,n),mul(1,k),k,'ring',change(v=>lt(mul(1,k),v),mul(p,k),n,'hyp',timesLt(1,p,k,k,bound(p),kPosN(n),refl(k))))
const allStep=(n,ih)=>cases(Rep(n),eq(n,0),witnesses([0,0,0,0],via(0,'ring',sym())),
cases(Rep(n),eq(n,1),witnesses([1,0,0,0],via(1,'ring',sym())),
withPrime(n,p,factor(p,n,k,
obtainAll(ts,eq(norm(...ts),p),apply('f4_prime_rep',[p]),
obtainAll(us,eq(norm(...us),k),ih(k,kLtN(n)),product(p,k)))))))
lemma('f4_all_rep',[],[initial,half,descent,base],all(n,Rep(n)),strongInduction(Rep,allStep))
const pc=all(p,imp(Pr(p),Rep(p))),ac=all(n,Rep(n))
lemma('scope_lagrange_linked',[],[initial,half,descent,base],and(pc,ac),
both(gen(p,intro(apply('f4_prime_rep',[p]))),apply('f4_all_rep',[])))
const proof=request('scope_lagrange_linked'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
