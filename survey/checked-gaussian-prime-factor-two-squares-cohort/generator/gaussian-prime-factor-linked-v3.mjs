import '../tools/proofs.mjs'
import {request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,gen,gens,intro,intros,mp,pack,both,unpack,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,exists,left,right} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,times,ne,ltLe,weaken,convert,change} from '../tools/order.mjs'
import {prime as Pr,divides as dvd,either} from '../tools/sequence.mjs'
import {factor,forward} from '../tools/divisibility.mjs'
import {primeNz,nonunitDvd,primeSplit} from '../tools/prime.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const code=()=>vars('positive negative'),X=[code(),code()],Y=[code(),code()],Z=[code(),code()]
const zadd=([p,n],[q,m])=>[add(p,q),add(n,m)],zneg=([p,n])=>[n,p],zsub=(A,B)=>zadd(A,zneg(B)),zmul=([p,n],[q,m])=>[add(mul(p,q),mul(n,m)),add(mul(n,q),mul(p,m))]
const zeq=([p,n],[q,m])=>eq(add(p,m),add(n,q))
const znorm=([p,n])=>eq(mul(p,n),0)
const gmul=([A,B],[C,D])=>[zsub(zmul(A,C),zmul(B,D)),zadd(zmul(A,D),zmul(B,C))]
const sq=x=>mul(x,x),nm=([A,B])=>add(sq(add(...A)),sq(add(...B)))
const mulPrem=(X,Y,Z)=>[...X.map(znorm),...Y.map(znorm),...Z.map(znorm),zeq(gmul(X,Y)[0],Z[0]),zeq(gmul(X,Y)[1],Z[1])]
const mulResult=(X,Y,Z)=>and(eq(nm(Z),mul(nm(X),nm(Y))),imp(lt(0,nm(Y)),le(nm(X),nm(Z))))
const K=[code(),code()],L=[code(),code()],M=[code(),code()],args=(...XYZ)=>XYZ.flat(2)
const prior=every(args(K,L,M),impl(...mulPrem(K,L,M),mulResult(K,L,M)))
const [p,a,b,k]=vars('prime leftFactor rightFactor quotient')
const p2=sq(p)
const prodEq=eq(mul(a,b),p2)
const noA=neg(eq(a,p)),noB=neg(eq(b,p))
const pDvd=change(x=>dvd(p,x),p2,mul(a,b),sym(),witness(p,'ring'))
const kB=mul(k,b)
const deriveKB=mulCancel(kB,p,p,via(mul(mul(p,k),b),'ring',mul(a,b),rw(mul(p,k),a,'hyp','ring'),'hyp'),primeNz(p))
const ifOne=mp(eq(a,p),'hyp',via(mul(p,k),sym(),rw(k,1,'hyp','ring')))
const ifP=have(eq(k,p),nonunitDvd(p,k,'hyp',witness(b,'hyp'),'hyp'),mulCancel(b,1,p,via(mul(k,b),rw(k,p,'hyp','ring'),p,'hyp','ring'),primeNz(p)))
const aDvd= factor(p,a,k,have(eq(kB,p),deriveKB,cases(eq(b,1),eq(k,1),absurd(ifOne),ifP)))
lemma('gauss_prime_square_left',[p,a,b],[Pr(p),prodEq,noA,dvd(p,a)],eq(b,1),aDvd)
const rightDvd=apply('gauss_prime_square_left',[p,b,a],['hyp',via(mul(a,b),'ring','hyp'),'hyp','hyp'])
const fromProd=intro(have(either(dvd(p,a),dvd(p,b)),forward(dvd(p,mul(a,b)),either(dvd(p,a),dvd(p,b)),apply('nat_prime_dvd_mul',[p,a,b]),pDvd),
 cases(eq(b,1),dvd(p,a),apply('gauss_prime_square_left',[p,a,b]),absurd(mp(eq(a,1),'hyp',have(dvd(p,b),mp(neg(dvd(p,a)),'hyp','hyp'),rightDvd)))))) 
lemma('gauss_prime_square_unit_or',[p,a,b],[Pr(p),prodEq,noA,noB],either(eq(a,1),eq(b,1)),fromProd)
const Rep=p=>{const [a,b]=vars('ra rb');return exists([a,b],eq(add(sq(a),sq(b)),p))}
const cast=p=>[[p,0],[0,0]]
const factorPrem=(p,X,Y)=>[...X.map(znorm),...Y.map(znorm),zeq(gmul(X,Y)[0],[p,0]),zeq(gmul(X,Y)[1],[0,0])]
const Irred=p=>{const X=[code(),code()],Y=[code(),code()];return and(neg(eq(sq(p),1)),every(args(X,Y),impl(...factorPrem(p,X,Y),either(eq(nm(X),1),eq(nm(Y),1)))))}
const pNZ=apply('nat_prime_one_lt',[p])
const pLtSq=ltLe(1,p,p2,pNZ,convert(p,p2,mul(p,1),mul(p,p),times(p,p,1,p,refl(p),weaken(1,p,pNZ))))
const pNonunit=intro(mp(eq(1,sq(p)),ne(1,sq(p),pLtSq),sym()))
const normProduct=invoke(args(K,L,M),mulPrem(K,L,M),mulResult(K,L,M),args(X,Y,cast(p)),['hyp','hyp','hyp','hyp','ring','ring','hyp','hyp'])
const N=nm(X),O=nm(Y)
const normsEq=via(nm(cast(p)),sym(left(imp(lt(0,O),le(N,nm(cast(p)))),normProduct)),'ring')
const notN=intro(mp(Rep(p),'hyp',witnesses([add(...X[0]),add(...X[1])],'hyp')))
const notO=intro(mp(Rep(p),'hyp',witnesses([add(...Y[0]),add(...Y[1])],'hyp')))
const irredProof=both(pNonunit,gens(args(X,Y),intros(6,apply('gauss_prime_square_unit_or',[p,N,O],['hyp',normsEq,notN,notO]))))
const target=all(p,impl(Pr(p),neg(Irred(p)),Rep(p)))
lemma('scope_gaussian_prime_factor_linked',[],[],imp(prior,target),intro(gen(p,intros(2,['dne',intro(mp(Irred(p),'hyp',irredProof))]))))
const proof=request('scope_gaussian_prime_factor_linked'),task=['pa',proof[1],'?']
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
