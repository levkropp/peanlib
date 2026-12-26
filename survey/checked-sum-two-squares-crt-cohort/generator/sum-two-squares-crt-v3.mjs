import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {divides as dvd} from '../tools/sequence.mjs'
import {coprime as C,modEq as M} from '../tools/graphs.mjs'
import {mtrans,msym,changeM} from '../tools/modular.mjs'
import {pos,factor,forward} from '../tools/divisibility.mjs'
import {cancelCoprime} from '../tools/scaling.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [m,n,a,b,u,w,x,k,z]=vars('m n a b u w x k z')
const sq=a=>mul(a,a),norm=a=>add(sq(a),1),R=(m,a)=>M(m,norm(a),0),root=m=>{const t=v('root');return ex(t,R(m,t))}
lemma('s2s_root_divisor',[m,n],[dvd(m,n),root(n)],root(m),
obtain(a,R(n,a),'hyp',witness(a,apply('nat_mod_eq_of_dvd',[m,n,norm(a),0]))))
lemma('s2s_root_modulus_nonzero',[n,a],[R(n,a)],neg(eq(n,0)),
intro(mp(eq(0,norm(a)),ne(0,norm(a),witness(sq(a),'ring')),sym(forward(M(0,norm(a),0),eq(norm(a),0),use('nat_mod_eq_zero_iff',norm(a),0),change(t=>M(t,norm(a),0),n,0,'hyp','hyp'))))))
// Inversion c*b≡1 modulo the other modulus is valid even mod 1.
const inv1=M(m,mul(n,u),1),inv2=M(n,mul(m,w),1),X=add(mul(a,mul(n,u)),mul(b,mul(m,w)))
const solve=(b,a)=>apply('solve_linear_congruence',[b,a,1,1],[apply('gcd_one_of_coprime',[b,a]),use('one_divides',1),'hyp'])
const mulCong=(m,a,b,c,d,p,q)=>apply('nat_mod_eq_mul',[m,a,b,c,d],[p,q])
const addCong=(m,a,b,c,d,p,q)=>apply('nat_mod_eq_add',[m,a,b,c,d],[p,q])
const self=(m,a)=>use('nat_mod_eq_refl',m,a)
const zmod=(m,X)=>apply('dvd_mod_eq_zero_nat',[m,X],[witness(X===null?0:1)])
const congrX=(m,n,a,b,u,w,inv)=>{
 const A=mul(a,mul(n,u)),B=mul(b,mul(m,w))
 const first=changeM(m,A,a,A,mul(a,1),apply('nat_mod_eq_mul_left',[m,mul(n,u),1,a],[inv]))
 const second=apply('dvd_mod_eq_zero_nat',[m,B],[witness(mul(b,w),'ring')])
 return changeM(m,add(A,B),a,add(A,B),add(a,0),addCong(m,A,a,B,0,first,second))
}
const normCong=(m,x,a,h)=>mtrans(m,norm(x),norm(a),0,
apply('nat_mod_eq_add_right',[m,sq(x),sq(a),1],[mulCong(m,x,a,x,a,h,h)]),'hyp')
const nDiv=apply('mod_eq_zero_dvd',[n,norm(X)],[normCong(n,X,b,changeM(n,X,b,add(mul(b,mul(m,w)),mul(a,mul(n,u))),b,congrX(n,m,b,a,w,u,'hyp')))])
const mDiv=apply('mod_eq_zero_dvd',[m,norm(X)],[normCong(m,X,a,congrX(m,n,a,b,u,w,'hyp'))])
lemma('s2s_crt_product_div',[m,n,x],[C(m,n),dvd(m,x),dvd(n,x)],dvd(mul(m,n),x),
factor(m,x,k,have(dvd(n,mul(k,m)),change(z=>dvd(n,z),x,mul(k,m),via(mul(m,k),sym(),'ring'),'hyp'),have(C(n,m),apply('coprime_symm',[m,n]),have(dvd(n,k),cancelCoprime(n,k,m,'hyp','hyp'),factor(n,k,w,witness(w,via(mul(m,mul(n,w)),'ring',mul(m,k),congr(z,mul(m,z),mul(n,w),k),'hyp'))))))))
const CRTstep=witness(X,apply('dvd_mod_eq_zero_nat',[mul(m,n),norm(X)],[apply('s2s_crt_product_div',[m,n,norm(X)],['hyp',mDiv,nDiv])]))
lemma('s2s_root_mul',[m,n],[C(m,n),root(m),root(n)],root(mul(m,n)),
obtain(a,R(m,a),'hyp',obtain(b,R(n,b),'hyp',
have(lt(0,m),pos(m,apply('s2s_root_modulus_nonzero',[m,a])),have(lt(0,n),pos(n,apply('s2s_root_modulus_nonzero',[n,b])),
have(C(n,m),apply('coprime_symm',[m,n]),
obtain(u,and(lt(u,m),inv1),solve(n,m),unpack([lt(u,m),inv1],'hyp',
obtain(w,and(lt(w,n),inv2),solve(m,n),unpack([lt(w,n),inv2],'hyp',CRTstep))))))))))
const names=['s2s_root_divisor','s2s_root_mul']
lemma('scope_s2s_root_crt',[],[],conj(...names.map(n=>{const e=entries.get(n);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(n=>use(n))))
const proof=request('scope_s2s_root_crt'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
