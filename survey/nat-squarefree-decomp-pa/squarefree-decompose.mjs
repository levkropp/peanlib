import '../../tools/proofs.mjs'
import {v,vars,s,add,mul,eq,le,lt,neg,imp,conj,and,all,exists,ex,gen,gens,intro,intros,mp,pack,both,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,request,use,have,invoke,cases,congr} from '../../tools/calculus.mjs'
import {divides as dvd} from '../../tools/sequence.mjs'
import {pos,factor} from '../../tools/divisibility.mjs'
import {strict,ne,zero,change,timesLt,refl,posSucc,posMul} from '../../tools/order.mjs'
import {strongInduction} from '../../tools/prime-divisors.mjs'
import {json,here} from '../../tools/environment.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
const sq=x=>mul(x,x)
const sf=n=>{const d=v('divisor');return all(d,imp(dvd(sq(d),n),eq(d,1)))}
const [a,b,x,q,t]=vars('squarefree root witness quotient dummy')
const parts=(n,a,b)=>[lt(0,a),lt(0,b),eq(mul(sq(b),a),n),sf(a)]
const goal=n=>exists([a,b],conj(...parts(n,a,b)))
const property=n=>imp(lt(0,n),goal(n))
const nz=n=>neg(eq(n,0))
const fail=(n,x)=>and(dvd(sq(x),n),neg(eq(x,1)))
const findBad=n=>{const d=v('witness square');return ex(d,fail(n,d))}
const badExists=n=>{
 const w=v('w')
 const contradiction=mp(findBad(n),'hyp',witness(w,both('hyp','hyp')))
 const sfProof=gen(w,intro(['dne',intro(contradiction)]))
 return ['dne',intro(mp(sf(n),'hyp',sfProof))]
}
const step=(n,ih)=>{
 const good=witnesses([n,1],pack('hyp',posSucc(0),'ring','hyp'))
 const nNe=intro(mp(eq(0,n),ne(0,n),sym()))
 const product=mul(sq(x),q)
 const xNe=intro(mp(eq(n,0),'hyp',via(product,sym(),rw(x,0,'hyp'))))
 const qNe=intro(mp(eq(n,0),'hyp',via(product,sym(),rw(q,0,'hyp'))))
 const xPos=pos(x,xNe)
 const qPos=pos(q,qNe)
 const xGt= strict(1,x,xPos,intro(mp(eq(x,1),'hyp',sym())))
 const sqGt=change(z=>lt(z,sq(x)),mul(1,1),1,'ring',timesLt(1,x,1,x,xGt,posSucc(0),xPos))
 const qLt=change(z=>lt(z,n),mul(1,q),q,'ring',
   change(z=>lt(mul(1,q),z),product,n,'hyp',timesLt(1,sq(x),q,q,sqGt,qPos,refl(q))))
 const result=witnesses([a,mul(x,b)],pack('hyp',posMul(x,b,xPos,'hyp'),
   via(mul(sq(x),mul(sq(b),a)),'ring',product,congr(t,mul(sq(x),t),mul(sq(b),a),q),'hyp'),'hyp'))
 const smaller=have(nz(n),nNe,have(nz(x),xNe,have(nz(q),qNe,
   obtainAll([a,b],conj(...parts(q,a,b)),mp(lt(0,q),ih(q,qLt),qPos),
     unpack(parts(q,a,b),'hyp',result)))))
 const split=obtain(x,fail(n,x),badExists(n),
   unpack([dvd(sq(x),n),neg(eq(x,1))],'hyp',factor(sq(x),n,q,smaller)))
 return intro(cases(goal(n),sf(n),good,split))
}
const [n]=vars('n')
lemma('scope_squarefree_decomp_pos',[],[],all(n,property(n)),strongInduction(property,step))
const req=request('scope_squarefree_decomp_pos'),worker=prover([]),out=here('.work/int-prime-reuse/squarefree-decomp-proof')
try{const r=await worker.verify([req[0],req[1],'?'],req,{retainArtifacts:false});console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues));if(!r.ok||!r.kernel)process.exitCode=1;else saveResult(r,out)}finally{await worker.close()}
