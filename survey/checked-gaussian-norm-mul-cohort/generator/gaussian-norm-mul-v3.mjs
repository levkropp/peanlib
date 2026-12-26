import '../tools/proofs.mjs'
import {request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,gen,gens,intro,intros,mp,pack,both,unpack,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,weaken,posMul,convert,change,cancelMulLt} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
import {pos} from '../tools/divisibility.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const ab=vars('ap an'),cd=vars('bp bn'),ef=vars('cp cn'),gh=vars('dp dn'),ij=vars('ep en'),kl=vars('fp fn')
const [A,B,C,D,E,F]=[ab,cd,ef,gh,ij,kl]
const zadd=([p,n],[q,m])=>[add(p,q),add(n,m)],zneg=([p,n])=>[n,p],zsub=(A,B)=>zadd(A,zneg(B)),zmul=([p,n],[q,m])=>[add(mul(p,q),mul(n,m)),add(mul(n,q),mul(p,m))]
const zeq=([p,n],[q,m])=>eq(add(p,m),add(n,q))
const znorm=([p,n])=>eq(mul(p,n),0)
const [ap,an]=A,[bp,bn]=B,[cp,cn]=C,[dp,dn]=D
const eab=zeq(A,B),ebc=zeq(B,C)
const l=add(ap,cn),r=add(an,cp),extra=add(bp,bn)
const t1=add(add(ap,bn),add(bp,cn)),t2=add(add(an,bp),add(bp,cn)),t3=add(add(an,bp),add(bn,cp))
lemma('gz_eq_trans',[...A,...B,...C],[eab,ebc],zeq(A,C),
 mp(eq(add(l,extra),add(r,extra)),use('add_right_cancel',l,r,extra),
 via(t1,'ring',t2,rw(add(ap,bn),add(an,bp),'hyp','ring'),t3,rw(add(bp,cn),add(bn,cp),'hyp','ring'),'ring')))
const eqTrans=(A,B,C,h='hyp',k='hyp')=>apply('gz_eq_trans',[...A,...B,...C],[h,k])
lemma('gz_eq_sym',[...A,...B],[eab],zeq(B,A),via(add(an,bp),'ring',add(ap,bn),sym(),'ring'))
const eqSym=(A,B,h='hyp')=>apply('gz_eq_sym',[...A,...B],[h])
const addL=add(add(ap,bn),add(cp,dn)),addM=add(add(an,bp),add(cp,dn)),addR=add(add(an,bp),add(cn,dp))
lemma('gz_add_congr',[...A,...B,...C,...D],[eab,zeq(C,D)],zeq(zadd(A,C),zadd(B,D)),
 via(addL,'ring',addM,rw(add(ap,bn),add(an,bp),'hyp','ring'),addR,rw(add(cp,dn),add(cn,dp),'hyp','ring'),'ring'))
const addCong=(A,B,C,D,h='hyp',k='hyp')=>apply('gz_add_congr',[...A,...B,...C,...D],[h,k])
const mulL=add(mul(add(ap,bn),cp),mul(add(an,bp),cn)),mulM=add(mul(add(an,bp),cp),mul(add(an,bp),cn)),mulR=add(mul(add(an,bp),cp),mul(add(ap,bn),cn))
const tt=v('factor')
lemma('gz_mul_congr_left',[...A,...B,...C],[eab],zeq(zmul(A,C),zmul(B,C)),
 via(mulL,'ring',mulM,congr(tt,add(mul(tt,cp),mul(add(an,bp),cn)),add(ap,bn),add(an,bp),'hyp'),mulR,congr(tt,add(mul(add(an,bp),cp),mul(tt,cn)),add(an,bp),add(ap,bn),sym()),'ring'))
const mulLeft=(A,B,C,h='hyp')=>apply('gz_mul_congr_left',[...A,...B,...C],[h])
const mulCong=(A,B,C,D,h='hyp',k='hyp')=>eqTrans(zmul(A,C),zmul(B,C),zmul(B,D),mulLeft(A,B,C,h),
 eqTrans(zmul(B,C),zmul(C,B),zmul(B,D),'ring',eqTrans(zmul(C,B),zmul(D,B),zmul(B,D),mulLeft(C,D,B,k),'ring')))
const gmul=([A,B],[C,D])=>[zsub(zmul(A,C),zmul(B,D)),zadd(zmul(A,D),zmul(B,C))]
const gnorm=([A,B])=>zadd(zmul(A,A),zmul(B,B))
const sq=x=>mul(x,x),nm=([A,B])=>add(sq(add(...A)),sq(add(...B)))
const X=[A,B],Y=[C,D],Z=[E,F],Zraw=gmul(X,Y)
lemma('gz_norm_congr',[...A,...B,...C,...D],[eab,zeq(C,D)],zeq(gnorm([A,C]),gnorm([B,D])),
 addCong(zmul(A,A),zmul(B,B),zmul(C,C),zmul(D,D),mulCong(A,B,A,B),mulCong(C,D,C,D)))
const normCong=([A,C],[B,D],h='hyp',k='hyp')=>apply('gz_norm_congr',[...A,...B,...C,...D],[h,k])
const Nraw=gnorm(X),NX=nm(X)
const extraNorm=add(Nraw[0],mul(4,add(mul(ap,an),mul(bp,bn))))
lemma('gz_normal_norm',[...A,...B],[znorm(A),znorm(B)],zeq(Nraw,[NX,0]),
 via(extraNorm,rw(mul(ap,an),0,'hyp',rw(mul(bp,bn),0,'hyp','ring')),'ring'))
const normalNorm=([A,B],h='hyp',k='hyp')=>apply('gz_normal_norm',[...A,...B],[h,k])

const splitGoal=zeq(gnorm(Zraw),zmul(gnorm(X),gnorm(Y)))
lemma('gz_normal_split',[ap,an],[znorm(A)],either(eq(ap,0),eq(an,0)),intro(cases(eq(an,0),eq(ap,0),absurd(mp(eq(ap,0),'hyp')),['dne',intro(mp(eq(0,mul(ap,an)),ne(0,mul(ap,an),posMul(ap,an,pos(ap),pos(an))),sym()))])))
const flags=[A,B,C,D];
const signCases=(i,zeros)=>{if(i===flags.length)return zeros.reduceRight((f,x)=>rw(x,0,'hyp',f),'ring');const [p,n]=flags[i];return have(either(eq(p,0),eq(n,0)),apply('gz_normal_split',[p,n]),cases(splitGoal,eq(p,0),signCases(i+1,[...zeros,p]),have(eq(n,0),mp(neg(eq(p,0)),'hyp','hyp'),signCases(i+1,[...zeros,n]))))}
lemma('gz_norm_mul_identity',[...A,...B,...C,...D],flags.map(znorm),splitGoal,signCases(0,[]))
const normIdentity=(X,Y)=>apply('gz_norm_mul_identity',[...X.flat(),...Y.flat()])

const nx=[nm(X),0],ny=[nm(Y),0],nz=[nm(Z),0],nxy=[mul(nm(X),nm(Y)),0]
const normChain=eqTrans(nz,gnorm(Z),nxy,eqSym(gnorm(Z),nz,normalNorm(Z)),
 eqTrans(gnorm(Z),gnorm(Zraw),nxy,normCong(Z,Zraw,eqSym(Zraw[0],Z[0]),eqSym(Zraw[1],Z[1])),
 eqTrans(gnorm(Zraw),zmul(gnorm(X),gnorm(Y)),nxy,normIdentity(X,Y),
 eqTrans(zmul(gnorm(X),gnorm(Y)),zmul(nx,ny),nxy,mulCong(gnorm(X),nx,gnorm(Y),ny,normalNorm(X),normalNorm(Y)),'ring'))))
const args=[...A,...B,...C,...D,...E,...F],prem=[...X.map(znorm),...Y.map(znorm),...Z.map(znorm),zeq(Zraw[0],Z[0]),zeq(Zraw[1],Z[1])]
const prodEq=via(add(nm(Z),0),'ring',add(0,mul(nm(X),nm(Y))),normChain,'ring')
lemma('gz_norm_mul_full',args,prem,eq(nm(Z),mul(nm(X),nm(Y))),prodEq)
const bound=change(t=>le(nm(X),t),mul(nm(X),nm(Y)),nm(Z),sym(apply('gz_norm_mul_full',args)),
 convert(nm(X),mul(nm(X),nm(Y)),mul(nm(X),1),mul(nm(X),nm(Y)),times(nm(X),nm(X),1,nm(Y),refl(nm(X)),'hyp')))
lemma('scope_gaussian_norm_mul',[],[],every(args,impl(...prem,and(eq(nm(Z),mul(nm(X),nm(Y))),imp(lt(0,nm(Y)),le(nm(X),nm(Z)))))),gens(args,intros(prem.length,both(apply('gz_norm_mul_full',args),intro(bound)))))
const proof=request('scope_gaussian_norm_mul'),task=['pa',proof[1],'?']
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
