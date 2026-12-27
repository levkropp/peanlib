import '../../tools/proofs.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,every,gens,intro,intros,pack,lemma,apply,use,request} from '../../tools/calculus.mjs';
import {refl,zero,fromEq,trans,conflict,change,ne,posMul,leLt,ltLe,weaken,posSucc,strict,notLe,notLt,plus,plusLt,times,timesLt,convert,eqLE,unsucc,cancel,cancelLt,cancelMulLt} from '../../tools/order.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
import {readFileSync} from 'node:fs';
const [a,b,c]=vars('a b c'),[ap,an,bp,bn,cp,cn,k]=vars('ap an bp bn cp cn k');
const L=add(ap,bn),R=add(an,bp),shift=add(cp,cn),SL=add(add(ap,cp),add(bn,cn)),SR=add(add(an,cn),add(bp,cp)),PL=add(mul(ap,k),mul(bn,k)),PR=add(mul(an,k),mul(bp,k));
const rows=[
 ['scope_binary_add_le',[a,b,c],[le(a,b)],le(add(a,c),add(b,c)),plus(a,b,c,c,'hyp',refl(c))],
 ['scope_binary_add_cancel',[a,b,c],[le(add(a,c),add(b,c))],le(a,b),cancel(a,b,c,'hyp')],
 ['scope_binary_mul_lt',[a,b,c],[lt(a,b),lt(0,c)],lt(mul(a,c),mul(b,c)),timesLt(a,b,c,c,'hyp','hyp',refl(c))],
 ['scope_zbinary_add_le',[ap,an,bp,bn,cp,cn],[le(L,R)],le(SL,SR),convert(SL,SR,add(L,shift),add(R,shift),plus(L,R,shift,shift,'hyp',refl(shift)))],
 ['scope_zbinary_add_cancel',[ap,an,bp,bn,cp,cn],[le(SL,SR)],le(L,R),cancel(L,R,shift,convert(add(L,shift),add(R,shift),SL,SR,'hyp'))],
 ['scope_zbinary_mul_lt',[ap,an,bp,bn,k],[lt(L,R),lt(0,k)],lt(PL,PR),convert(s(PL),PR,s(mul(L,k)),mul(R,k),timesLt(L,R,k,k,'hyp','hyp',refl(k)))],
 ['scope_binary_zero_one',[],[],lt(0,1),posSucc(0)]
 ];
const U=[ap,an],V=[bp,bn],W=[cp,cn];
const Add=(x,y)=>[add(x[0],y[0]),add(x[1],y[1])];
const Mul=(x,y)=>[add(mul(x[0],y[0]),mul(x[1],y[1])),add(mul(x[1],y[0]),mul(x[0],y[1]))];
const pushPair=(id,xs,l,r)=>{for(let i=0;i<2;i++)rows.push([id+'_'+i,xs,[],eq(l[i],r[i]),'ring'])};
pushPair('scope_zbinary_mul_assoc',[...U,...V,...W],Mul(Mul(U,V),W),Mul(U,Mul(V,W)));
pushPair('scope_zbinary_mul_comm',[...U,...V],Mul(U,V),Mul(V,U));
pushPair('scope_zbinary_distrib',[...U,...V,...W],Mul(U,Add(V,W)),Add(Mul(U,V),Mul(U,W)));
for(const r of rows)lemma(...r);
lemma('scope_binary_strict_signed',[],[],conj(...rows.map(([_,xs,hs,p])=>every(xs,impl(...hs,p)))),pack(...rows.map(([n,xs,hs])=>gens(xs,intros(hs.length,apply(n,xs))))));
const id='scope_binary_strict_signed',proof=request(id),task=['pa',proof[1],'?'];console.log(id,JSON.stringify(proof).length);const worker=prover([]);try{
 if(process.env.TRIAL){const q=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(q.results.map(x=>({ok:x.ok,error:x.error,issues:x.issues?.slice(0,5)}))))}
 else if(process.env.VERIFY){let avail;do{avail=Number(readFileSync('/proc/meminfo','utf8').match(/MemAvailable:\s+(\d+)/)[1]);if(avail<8000000)await new Promise(r=>setTimeout(r,15000))}while(avail<8000000);const result=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(!result.ok){console.log(result.trial?.issues?.slice(0,5));process.exitCode=1}else{const out='.work/binary-class/'+id;saveResult(result,out);console.log('retained',installReplayArtifacts(result,out));console.log('stock',result.evidence.sha256.task)}}
 else throw Error('explicit mode')
}finally{await worker.close()}
