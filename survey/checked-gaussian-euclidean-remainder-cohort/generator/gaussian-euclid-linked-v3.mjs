import '../tools/proofs.mjs'
import {request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,gen,gens,intro,intros,mp,pack,both,unpack,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,congr,left,right} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,posMul,convert,change,cancelMulLt,timesLt,notLt} from '../tools/order.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const code=()=>vars('positive negative'),X=[code(),code()],Y=[code(),code()],Z=[code(),code()]
const zadd=([p,n],[q,m])=>[add(p,q),add(n,m)],zneg=([p,n])=>[n,p],zsub=(A,B)=>zadd(A,zneg(B)),zmul=([p,n],[q,m])=>[add(mul(p,q),mul(n,m)),add(mul(n,q),mul(p,m))]
const zeq=([p,n],[q,m])=>eq(add(p,m),add(n,q))
const znorm=([p,n])=>eq(mul(p,n),0)
const gmul=([A,B],[C,D])=>[zsub(zmul(A,C),zmul(B,D)),zadd(zmul(A,D),zmul(B,C))]
const sq=x=>mul(x,x),nm=([A,B])=>add(sq(add(...A)),sq(add(...B)))
const conjg=([A,B])=>[A,zneg(B)]
const mulPrem=(X,Y,Z)=>[...X.map(znorm),...Y.map(znorm),...Z.map(znorm),zeq(gmul(X,Y)[0],Z[0]),zeq(gmul(X,Y)[1],Z[1])]
const mulResult=(X,Y,Z)=>and(eq(nm(Z),mul(nm(X),nm(Y))),imp(lt(0,nm(Y)),le(nm(X),nm(Z))))
const K=[code(),code()],L=[code(),code()],M=[code(),code()],args=(X,Y,Z)=>[...X.flat(),...Y.flat(),...Z.flat()]
const prior=every(args(K,L,M),impl(...mulPrem(K,L,M),mulResult(K,L,M)))
const [d,t,p,n]=vars('divisor euclidRemainder plus minus')
const roundResid=(d,t,p,n)=>and(imp(lt(mul(2,t),d),and(eq(p,t),eq(n,0))),imp(le(d,mul(2,t)),and(eq(p,0),eq(add(t,n),d))))
const boundResid=le(mul(2,add(p,n)),d)
const small=unpack([eq(p,t),eq(n,0)],mp(lt(mul(2,t),d),left(imp(le(d,mul(2,t)),and(eq(p,0),eq(add(t,n),d))))),
 rw(p,t,'hyp',rw(n,0,'hyp',convert(mul(2,add(t,0)),d,mul(2,t),d,weaken(mul(2,t),d)))))
const large=have(le(d,mul(2,t)),notLt(mul(2,t),d),
 unpack([eq(p,0),eq(add(t,n),d)],mp(le(d,mul(2,t)),right(imp(lt(mul(2,t),d),and(eq(p,t),eq(n,0))))),
 have(le(n,t),cancel(n,t,t,convert(add(n,t),add(t,t),d,mul(2,t),'hyp',via(add(t,n),'ring','hyp'),'ring')),
 rw(p,0,'hyp',convert(mul(2,add(0,n)),d,add(n,n),add(n,t),plus(n,n,n,t,refl(n),'hyp'),'ring',via(add(t,n),'ring','hyp'))))))
lemma('gauss_round_bound',[d,t,p,n],[lt(t,d),roundResid(d,t,p,n)],boundResid,cases(boundResid,lt(mul(2,t),d),small,large))
const [A,B]=X,[C,D]=Y,[E,F]=Z,YC=conjg(Y),den=nm(Y)
const t1=v('realResidue'),t2=v('imagResidue')
const prem=[...X.map(znorm),...Y.map(znorm),...Z.map(znorm),lt(0,den),zeq(gmul(X,YC)[0],E),zeq(gmul(X,YC)[1],F),lt(t1,den),lt(t2,den),roundResid(den,t1,...E),roundResid(den,t2,...F)]
const swapNorm=via(mul(...D),'ring','hyp')
const priorApplied=invoke(args(K,L,M),mulPrem(K,L,M),mulResult(K,L,M),args(X,YC,Z),['hyp','hyp','hyp',swapNorm,'hyp','hyp','hyp','hyp'])
const prodEq=via(mul(nm(X),nm(YC)),left(imp(lt(0,nm(YC)),le(nm(X),nm(Z))),priorApplied),'ring')

const [sNorm,sDen,se,sf]=vars('remainderNorm divisorNorm errorReal errorImag')
const ssum=add(sq(se),sq(sf)),sT=mul(2,sq(sDen)),sFour=mul(4,ssum),sDD=mul(4,sq(sDen))
const sb1=le(mul(2,se),sDen),sb2=le(mul(2,sf),sDen),sp=lt(0,sDen),sn=eq(mul(sNorm,sDen),ssum)
const weak4=convert(sFour,sT,add(sq(mul(2,se)),sq(mul(2,sf))),add(sq(sDen),sq(sDen)),plus(sq(mul(2,se)),sq(sDen),sq(mul(2,sf)),sq(sDen),
 times(mul(2,se),sDen,mul(2,se),sDen,'hyp','hyp'),times(mul(2,sf),sDen,mul(2,sf),sDen,'hyp','hyp')))
const strict4=timesLt(2,4,sq(sDen),sq(sDen),witness(1),posMul(sDen,sDen,'hyp','hyp'),refl(sq(sDen)))
const lt4=leLt(sFour,sT,sDD,weak4,strict4)
const swapped=change(u=>lt(u,sDD),sFour,mul(mul(sNorm,sDen),4),via(mul(4,mul(sNorm,sDen)),rw(ssum,mul(sNorm,sDen),sym(),'ring'),'ring'),lt4)
const strictR=cancelMulLt(sNorm,sDen,sDen,cancelMulLt(mul(sNorm,sDen),sq(sDen),4,change(u=>lt(mul(mul(sNorm,sDen),4),u),sDD,mul(sq(sDen),4),'ring',swapped)))
lemma('gauss_center_scalar',[sNorm,sDen,se,sf],[sp,sb1,sb2,sn],lt(sNorm,sDen),strictR)
const e=add(...E),f=add(...F)
const eb=apply('gauss_round_bound',[den,t1,...E]),fb=apply('gauss_round_bound',[den,t2,...F])
const bound=apply('gauss_center_scalar',[nm(X),den,e,f],['hyp',eb,fb,sym(prodEq)])
const target=every([...args(X,Y,Z),t1,t2],impl(...prem,lt(nm(X),den)))
lemma('scope_gaussian_euclid_linked',[],[],imp(prior,target),intro(gens([...args(X,Y,Z),t1,t2],intros(prem.length,bound))))
const proof=request('scope_gaussian_euclid_linked'),task=['pa',proof[1],'?']
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
