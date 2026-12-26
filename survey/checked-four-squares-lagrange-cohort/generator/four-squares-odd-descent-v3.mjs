import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries,instantiate} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {odd as O,modEq as M,distance as D} from '../tools/graphs.mjs'
import {prime as Pr,divides as dvd} from '../tools/sequence.mjs'
import {pos,factor} from '../tools/divisibility.mjs'
import {nonzero,nonunit,nonunitDvd} from '../tools/prime.mjs'
import {mtrans,msym,changeM} from '../tools/modular.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {readFileSync} from 'node:fs'
const [m,p,h,a,b,c,d,r,u,v0,w,z]=vars('m p h a b c d r u v w z')
const [ap0,an0,bp0,bn0,cp0,cn0,dp0,dn0]=vars('ap an bp bn cp cn dp dn')
const as=[a,b,c,d],P=[ap0,bp0,cp0,dp0],N=[an0,bn0,cn0,dn0],qs=[u,v0,w,z]
const sq=x=>mul(x,x),sum=(...xs)=>xs.reduce((a,b)=>add(a,b)),norm=(...xs)=>sum(...xs.map(sq)),twice=x=>mul(2,x)
const normal=(p,n)=>eq(mul(p,n),0),centerMod=(m,a,p,n)=>M(m,add(a,n),p),Center=(m,a,p,n)=>conj(normal(p,n),lt(twice(add(p,n)),m),centerMod(m,a,p,n))
const Mags=P.map((p,i)=>add(p,N[i])),normA=norm(...as),normR=norm(...Mags),normalPs=P.map((p,i)=>normal(p,N[i])),centerPs=P.map((p,i)=>centerMod(m,as[i],p,N[i])),smallPs=Mags.map(k=>lt(twice(k),m))
const hNorm=eq(normA,mul(m,p)),rNorm=eq(normR,mul(m,r))
const Rep=n=>{const xs=vars('a b c d');return exists(xs,eq(norm(...xs),n))}
const Desc=(m,p)=>{const r=v('smaller');return ex(r,conj(lt(0,r),lt(r,m),Rep(mul(r,p))))}
function liftRaw(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,liftRaw(a[0],[x,...ctx]))}return [op,...a.map(x=>liftRaw(x,ctx))]}
const raw=f=>JSON.parse(readFileSync(f))[1]
const base=liftRaw(raw('.work/four-squares-base-checked/task.json')),ctr=liftRaw(raw('.work/four-squares-centered-planned-task.json'))
function fields(f){const xs=[];while(Array.isArray(f)&&f[0]==='and'){xs.push(f[1]);f=f[2]}xs.push(f);return xs}
function proj(i,fs,d='hyp'){if(fs.length===1)return d;if(i===0)return left(conj(...fs.slice(1)),d);return proj(i-1,fs.slice(1),right(fs[0],d))}
function law(f,ts,d){let core=f,vs=[];while(core?.op==='all'){vs.push(core.x);core=core.args[0]}return instantiate(vs,core,ts,d)}
const cfs=fields(ctr),bfs=fields(base)
const centerLaw=(a)=>ap(law(cfs[0],[m,h,a],proj(0,cfs)),[eq(m,add(twice(h),1)),'hyp'])
const squareLaw=(a,p,n)=>ap(law(cfs[1],[m,a,p,n],proj(1,cfs)),[normal(p,n),'hyp'],[centerMod(m,a,p,n),'hyp'])
const zeroLaw=(a,p,n)=>ap(law(cfs[2],[m,a,p,n],proj(2,cfs)),[eq(add(p,n),0),'hyp'],[centerMod(m,a,p,n),'hyp'])
const descLaw=ap(law(cfs[3],[m,p,r,...as,...P.flatMap((p,i)=>[p,N[i]])],proj(3,cfs)),[neg(eq(m,0)),'hyp'],[hNorm,'hyp'],[rNorm,'hyp'],...normalPs.map(x=>[x,'hyp']),...centerPs.map(x=>[x,'hyp']))
const boundLaw=ap(law(bfs[2],[...Mags,r,m],proj(2,bfs)),[eq(normR,mul(r,m)),via(mul(m,r),'hyp','ring')],...smallPs.map(x=>[x,'hyp']))
const n0=(x)=>eqLE(x,0,trans(x,sq(x),0,use('self_le_square',x),trans(sq(x),normA,0,witness(sum(...as.filter(y=>y!==x).map(sq)),'ring'),fromEq(normA,0))),zero(x))
lemma('f4_norm_zero_coords',[...as],[eq(normA,0)],conj(...as.map(x=>eq(x,0))),pack(...as.map(n0)))
const mNZ=nonzero(m,leLt(0,1,m,zero(1),'hyp'))
const scaledInputs=as.reduceRight((o,a,i)=>rw(a,mul(m,qs[i]),sym(),o),'ring')
const mDivP=mp(dvd(m,p),intro(mp(eq(m,p),ne(m,p,'hyp'),nonunitDvd(p,m,'hyp','hyp',nonunit(m,'hyp')))),
witness(norm(...qs),mulCancel(mul(m,norm(...qs)),p,m,
via(normA,sym(scaledInputs),mul(m,p),'hyp','ring'),mNZ)))
lemma('f4_norm_not_all_divisible',[m,p,...as],[Pr(p),lt(1,m),lt(m,p),hNorm,...as.map(a=>dvd(m,a))],'bot',
as.reduceRight((o,a,i)=>factor(m,a,qs[i],o),mDivP))
const magZero=eq(normR,0)
const deriveDivs=unpack(Mags.map(x=>eq(x,0)),apply('f4_norm_zero_coords',Mags),
apply('f4_norm_not_all_divisible',[m,p,...as],['hyp','hyp','hyp','hyp',...as.map((a,i)=>zeroLaw(a,P[i],N[i]))]))
const rPos=pos(r,intro(have(magZero,via(mul(m,r),'hyp',rw(r,0,'hyp')),deriveDivs)))
const modSum=as.reduce((q,a,i)=>{
 const w=squareLaw(a,P[i],N[i]);if(i===0)return w
 return apply('nat_mod_eq_add',[m,norm(...as.slice(0,i)),norm(...Mags.slice(0,i)),sq(a),sq(Mags[i])],[q,w])
},null)
const normMod=mtrans(m,normR,normA,0,msym(m,normA,normR,modSum),apply('dvd_mod_eq_zero_nat',[m,normA],[witness(p,sym())]))
const descentBody=factor(m,normR,r,
have(rNorm,sym(),witness(r,pack(rPos,boundLaw,descLaw))),apply('mod_eq_zero_dvd',[m,normR],[normMod]))
const getCenters=as.reduceRight((body,a,i)=>obtainAll([P[i],N[i]],Center(m,a,P[i],N[i]),centerLaw(a),
unpack([normalPs[i],smallPs[i],centerPs[i]],'hyp',body)),descentBody)
lemma('scope_f4_odd_descent_linked',[],[ctr,base],every([p,m,...as],impl(Pr(p),lt(1,m),lt(m,p),O(m),hNorm,Desc(m,p))),
gens([p,m,...as],intros(5,obtain(h,eq(m,add(twice(h),1)),'hyp',have(neg(eq(m,0)),mNZ,getCenters)))))
const proof=request('scope_f4_odd_descent_linked'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
