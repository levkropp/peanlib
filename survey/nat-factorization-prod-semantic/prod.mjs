import '../../tools/proofs.mjs';
import '../../tools/append.mjs';
import {factorization as F,facAt} from '../../survey/nat-factorization-mul-semantic/factorization-helpers.mjs';
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,exists,gen,gens,intro,intros,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,lemma,apply,use,have,spec,invoke,induct,absurd,congr,request,entries,cases,mp} from '../../tools/calculus.mjs';
import {refl,zero,fromEq,trans,conflict,change,ne,posMul,leLt,ltLe,weaken,posSucc,strict,notLe,plus,plusLt,cancel,convert,eqLE} from '../../tools/order.mjs';
import {entry as E} from '../../tools/sequence.mjs';
import {pos} from '../../tools/divisibility.mjs';
import {sameEntry,readEntry} from '../../tools/entry.mjs';
import {prover,saveResult,installReplayArtifacts} from '../../tools/prover.mjs';
const [p,n,A,B,C,D,S,T,i,x,y,a,b,vv,e,z,j,k,l,r,t,u]=vars('prime n inputCode inputStride productCode productStride sumCode sumStride i x y a b input exponent result otherIndex old otherSum previous previousExponent value');
const nz=x=>neg(eq(x,0));
const InputNZ=(n,A,B)=>{const [i,x]=vars('input row');return every([i,x],impl(lt(i,n),E(A,B,i,x),nz(x)))};
const Rule=(p,n,A,B,C,D,S,T)=>{const [i,v,e,x,y,a,b]=vars('i input exponent priorProduct nextProduct priorSum nextSum');return every([i,v,e,x,y,a,b],impl(lt(i,n),E(A,B,i,v),F(v,p,e),E(C,D,i,x),E(C,D,s(i),y),E(S,T,i,a),E(S,T,s(i),b),and(eq(y,mul(x,v)),eq(b,add(a,e)))))};
const Inv=(i)=>{const [q,m]=vars("partial product partial sum".replace("partial product partial sum","prod sum"));return every([q,m],impl(le(i,n),E(C,D,i,q),E(S,T,i,m),and(nz(q),F(q,p,m))))};
const startF=obtain(z,F(1,p,z),use('scope_factorization_total',1,p),change(t=>F(1,p,t),z,0,invoke([j],[F(1,p,j)],eq(j,0),[z],['hyp'],use('scope_factorization_one',p)),'hyp'));
const eqY0=sameEntry(C,D,0,y,1),eqB0=sameEntry(S,T,0,b,0);
const base=gens([y,b],intros(3,change(t=>and(nz(t),F(t,p,b)),1,y,sym(eqY0),change(t=>and(nz(1),F(1,p,t)),0,b,sym(eqB0),both(intro(mp(eq(0,1),ne(0,1,posSucc(0)),sym())),startF)))));
const ih=invoke([j,k],[le(i,n),E(C,D,i,j),E(S,T,i,k)],and(nz(j),F(j,p,k)),[x,a],[weaken(i,n,'hyp'),'hyp','hyp']);
const nzIn=invoke([j,k],[lt(j,n),E(A,B,j,k)],nz(k),[i,vv],['hyp','hyp']);
const stepRule=invoke([j,k,l,r,t,u,z],[lt(j,n),E(A,B,j,k),F(k,p,l),E(C,D,j,r),E(C,D,s(j),t),E(S,T,j,u),E(S,T,s(j),z)],and(eq(t,mul(r,k)),eq(z,add(u,l))),[i,vv,e,x,y,a,b]);
const ny=change(t=>nz(t),mul(x,vv),y,sym(),intro(mp(eq(0,mul(x,vv)),ne(0,mul(x,vv),posMul(x,vv,pos(x),pos(vv))),sym())));
const mulCount=invoke([j,k,l],[F(mul(x,vv),p,j),F(x,p,k),F(vv,p,l)],eq(j,add(k,l)),[z,a,e],[change(t=>F(t,p,z),y,mul(x,vv),'hyp','hyp'),'hyp','hyp'],apply('scope_factorization_mul_nonzero',[p,x,vv]));
const nextF=obtain(z,F(y,p,z),use('scope_factorization_total',y,p),change(t=>F(y,p,t),z,b,via(add(a,e),mulCount,sym()),'hyp'));
const step=gens([y,b],intros(3,have(lt(i,n),'hyp',
 obtain(x,E(C,D,i,x),readEntry(C,D,i),obtain(a,E(S,T,i,a),readEntry(S,T,i),
 obtain(vv,E(A,B,i,vv),readEntry(A,B,i),obtain(e,F(vv,p,e),use('scope_factorization_total',vv,p),
 unpack([nz(x),F(x,p,a)],ih,have(nz(vv),nzIn,
 unpack([eq(y,mul(x,vv)),eq(b,add(a,e))],stepRule,both(ny,nextF)))))))))));
const premises=[InputNZ(n,A,B),E(C,D,0,1),E(S,T,0,0),Rule(p,n,A,B,C,D,S,T)];
lemma('scope_factorization_fold_induct',[p,n,A,B,C,D,S,T],premises,all(i,Inv(i)),induct(i,base,step));
lemma('scope_factorization_fold_full',[p,n,A,B,C,D,S,T,x,y],[...premises,E(C,D,n,x),E(S,T,n,y)],F(x,p,y),
 right(nz(x),invoke([j,k],[le(n,n),E(C,D,n,j),E(S,T,n,k)],and(nz(j),F(j,p,k)),[x,y],[refl(n),'hyp','hyp'],spec(i,Inv(i),n,apply('scope_factorization_fold_induct',[p,n,A,B,C,D,S,T])))));
const whole=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))};
const ids=['power_total','scope_factorization_fold_full','beta_append'];
lemma('scope_factorization_fold_bundle',[],[],conj(...ids.map(whole)),pack(...ids.map(x=>use(x))));
const proof=request('scope_factorization_fold_bundle'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length);
const worker=prover([]);try{
 if(process.env.TRIAL){const r=await worker.trials(task,[proof[2]]);console.log(JSON.stringify(r.results.map(x=>({ok:x.ok,issues:x.issues?.slice(0,3).map(({reason,path,goal,claim})=>({reason,path,goal,claim}))}))));}
 else{const r=await worker.verify(task,proof,{receiptMode:'auto',retainArtifacts:true});if(r.ok){saveResult(r,'.work/factorization-prod166/receipt');console.log('retained',installReplayArtifacts(r,'.work/factorization-prod166/receipt'));console.log('stock',r.evidence.sha256.task)}else{console.log(r.trial?.issues?.slice(0,4));process.exitCode=1}}
}finally{await worker.close()}
