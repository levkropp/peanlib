import fs from 'node:fs';
import '../../tools/proofs.mjs';
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,pack,left,right,unpack,obtain,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr,lower,request} from '../../tools/calculus.mjs';
import {power as P,quotient as Q,remainder as R} from '../../tools/graphs.mjs';
import {prover,saveResult} from '../../tools/prover.mjs';
const [f0,f1,f2,f3,n,m,z,w,a,b,r,t,o,k,p,q]=vars('f00 f01 f10 f11 n m z w a b r s t k p q');
const F=[f0,f1,f2,f3],swapF=F=>[F[0],F[2],F[1],F[3]];
const ds=(F,a,b,r,s,t)=>[imp(eq(a,0),eq(t,mul(F[1],s))),imp(eq(b,0),eq(t,mul(F[2],r))),...[[0,0],[0,1],[1,0],[1,1]].map(([i,j])=>impl(neg(eq(a,0)),neg(eq(b,0)),eq(r,i),eq(s,j),eq(t,F[i*2+j])))];
const D=(F,a,b,r,s,t)=>conj(...ds(F,a,b,r,s,t));
const B=(F,n,m,z)=>{const [k,p,a,b,q,r,s,t]=vars('k power a b q r s t');return every([k,p,a,b,q,r,s,t],impl(P(2,k,p),Q(n,p,a),Q(m,p,b),Q(z,p,q),R(a,2,r),R(b,2,s),R(q,2,t),D(F,a,b,r,s,t)))};
const at=(F,n,m,z,k,p,a,b,q,r,s,t,proof='hyp')=>{const [K,Pv,A,Bv,Qv,Rv,Sv,Tv]=vars('atK atP atA atB atQ atR atS atT');return invoke([K,Pv,A,Bv,Qv,Rv,Sv,Tv],[P(2,K,Pv),Q(n,Pv,A),Q(m,Pv,Bv),Q(z,Pv,Qv),R(A,2,Rv),R(Bv,2,Sv),R(Qv,2,Tv)],D(F,A,Bv,Rv,Sv,Tv),[k,p,a,b,q,r,s,t],['hyp','hyp','hyp','hyp','hyp','hyp','hyp'],proof)};
const proj=(i,x,d='hyp')=>i===0?(x.length===1?d:left(conj(...x.slice(1)),d)):proj(i-1,x.slice(1),right(x[0],d));
const sf=swapF(F),dOrig=ds(F,b,a,t,r,o);
const ints=(i,j)=>intros(4,mp(eq(r,i),mp(eq(t,j),mp(neg(eq(a,0)),mp(neg(eq(b,0)),proj(2+j*2+i,dOrig),'hyp'),'hyp'),'hyp'),'hyp'));
lemma('scope_signed_bw_swap',[...F,n,m,z],[B(F,n,m,z)],B(sf,m,n,z),
 gens([k,p,a,b,q,r,t,o],intros(7,have(D(F,b,a,t,r,o),at(F,n,m,z,k,p,b,a,q,t,r,o),
 pack(proj(1,dOrig),proj(0,dOrig),ints(0,0),ints(0,1),ints(1,0),ints(1,1))))));
const oldPath='survey/binary-bit-op-alias-exact/evidence/scope_binary_bw_bundle/task.json';
const candidates=fs.readdirSync('survey/binary-bit-op-alias-exact/evidence');const path='survey/binary-bit-op-alias-exact/evidence/'+candidates.find(x=>fs.existsSync('survey/binary-bit-op-alias-exact/evidence/'+x+'/task.json'))+'/task.json';
const old=JSON.parse(fs.readFileSync(path,'utf8'))[1];
const [u0,u1,u2,u3,N,M,Z,W]=vars('U0 U1 U2 U3 N M Z W');
const UF=[u0,u1,u2,u3],unique=every([...UF,N,M,Z,W],impl(B(UF,N,M,Z),B(UF,N,M,W),eq(Z,W)));
if(JSON.stringify(lower(unique))!==JSON.stringify(old[2][1]))throw Error('prior PA formula mismatch');
const uniqueProof=left(old[2][2],right(old[1],'hyp'));
const totalProof=left(old[2],'hyp');
const modes={
 or:[[[0,1,1,1],false],[[0,1,0,0],true],[[0,0,1,0],false],[[0,0,0,1],false]],
 and:[[[0,0,0,1],false],[[0,0,1,0],false],[[0,1,0,0],true],[[0,1,1,1],false]],
 diff:[[[0,0,1,0],false],[[0,0,0,1],false],[[0,1,1,1],false],[[0,1,0,0],true]],
 xor:Array.from({length:4},()=>[[0,1,1,0],false])};
const body=(F,s)=>every([n,m,z,w],impl(B(F,n,m,z),s?B(swapF(F),m,n,w):B(F,n,m,w),eq(z,w)));
const solve=(F,s)=>gens([n,m,z,w],intros(2,invoke([...UF,N,M,Z,W],[B(UF,N,M,Z),B(UF,N,M,W)],eq(Z,W),[...F,n,m,z,w],['hyp',s?apply('scope_signed_bw_swap',[...swapF(F),m,n,w],['hyp']):'hyp'],uniqueProof)));
const ops=Object.values(modes),goal=conj(...ops.map(xs=>conj(...xs.map(([F,s])=>body(F,s)))));
const deriv=pack(...ops.map(xs=>pack(...xs.map(([F,s])=>solve(F,s)))));
lemma('scope_signed_binary_bitwise_functor_graph',[],[old],conj(old[1],old[2][1],goal),pack(totalProof,uniqueProof,deriv));
const proof=request('scope_signed_binary_bitwise_functor_graph'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length,path);
const worker=prover([]);try{const r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a',retainArtifacts:true});if(!r.ok){console.log(JSON.stringify(r.trial?.issues?.slice(0,8)??r.trial));process.exitCode=1}else{saveResult(r,'.work/int-bitwise-sem141/pa');console.log('checked',r.evidence.sha256.task)}}finally{await worker.close()}

