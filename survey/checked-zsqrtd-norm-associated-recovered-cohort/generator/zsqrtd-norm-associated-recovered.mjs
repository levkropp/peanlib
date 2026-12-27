import {conditionalRequest} from './pa-conditional.mjs'
import '../tools/proofs.mjs'
import {replace,left,entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,gen,gens,intro,intros,mp,pack,both,unpack,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,weaken,posMul,convert,change,cancelMulLt} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
import {pos} from '../tools/divisibility.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {readFileSync} from 'node:fs'
import {instantiate,exists} from '../tools/calculus.mjs'
import {divides as dvd} from '../tools/sequence.mjs'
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

lemma('gz_mul_comm',[...A,...B],[],zeq(zmul(A,B),zmul(B,A)),'ring')
lemma('gz_eq_refl',[...A],[],zeq(A,A),'ring')
const mulComm=(A,B)=>use('gz_mul_comm',...A,...B)
const eqRefl=A=>use('gz_eq_refl',...A)
const mulCong=(A,B,C,D,h='hyp',k='hyp')=>eqTrans(zmul(A,C),zmul(B,C),zmul(B,D),mulLeft(A,B,C,h),
 eqTrans(zmul(B,C),zmul(C,B),zmul(B,D),mulComm(B,C),eqTrans(zmul(C,B),zmul(D,B),zmul(B,D),mulLeft(C,D,B,k),mulComm(D,B))))
const par=vars('dPositive dNegative'),X=[A,B],Y=[C,D],N=E,one=[1,0],nil=[0,0],unit=[one,nil]
const gmul=(d,[A,B],[C,D])=>[zadd(zmul(A,C),zmul(zmul(d,B),D)),zadd(zmul(A,D),zmul(B,C))]
const gnorm=(d,[A,B])=>zsub(zmul(A,A),zmul(zmul(d,B),B))
const conjg=([A,B])=>[A,zneg(B)],negg=([A,B])=>[zneg(A),zneg(B)]
const negCong=(A,B,h='hyp')=>sym(h)
const subCong=(A,B,C,D,h='hyp',k='hyp')=>addCong(A,B,zneg(C),zneg(D),h,negCong(C,D,k))
const normCong=(d,X,Y,h='hyp',k='hyp')=>subCong(zmul(X[0],X[0]),zmul(Y[0],Y[0]),zmul(zmul(d,X[1]),X[1]),zmul(zmul(d,Y[1]),Y[1]),
 mulCong(X[0],Y[0],X[0],Y[0],h,h),mulCong(zmul(d,X[1]),zmul(d,Y[1]),X[1],Y[1],mulCong(d,d,X[1],Y[1],'ring',k),k))

const splitGoal=zeq(gnorm(par,gmul(par,X,Y)),zmul(gnorm(par,X),gnorm(par,Y)))
lemma('qu_normal_split',[ap,an],[znorm(A)],either(eq(ap,0),eq(an,0)),intro(cases(eq(an,0),eq(ap,0),absurd(mp(eq(ap,0),'hyp')),['dne',intro(mp(eq(0,mul(ap,an)),ne(0,mul(ap,an),posMul(ap,an,pos(ap),pos(an))),sym()))])))
const flags=[A,C,par,B,D]
const branchCount=Number(process.env.BRANCH_COUNT||'3')
function enumSigns(i,zeros){if(i===branchCount)return zeros.reduceRight((f,x)=>rw(x,0,'hyp',f),'ring');const[p,n]=flags[i];return have(either(eq(p,0),eq(n,0)),apply('qu_normal_split',[p,n]),cases(splitGoal,eq(p,0),enumSigns(i+1,[...zeros,p]),have(eq(n,0),mp(neg(eq(p,0)),'hyp','hyp'),enumSigns(i+1,[...zeros,n]))))}
lemma('qu_norm_mul_prior',[...par,...A,...B,...C,...D],flags.map(znorm),splitGoal,enumSigns(0,[]))
const [np,nn]=N
const R=F
const [rp,rn]=R
const unitP=zeq(zmul(N,R),one),absOne=eq(add(np,nn),1)
const absBranch=(pos,negCoord,pzero,l,r)=>{const lhs=mul(pos,l),rhs=mul(pos,r),eqn=via(add(zmul(N,R)[0],0),pzero?rw(np,0,'hyp','ring'):rw(nn,0,'hyp','ring'),add(zmul(N,R)[1],1),'hyp',pzero?rw(np,0,'hyp','ring'):rw(nn,0,'hyp','ring'));return 'hyp'}
// If p=0, the ordinary equality is n*rn=n*rp+1; if n=0, p*rp=p*rn+1. Divisibility of both terms forces the nonzero coordinate to be one.
const divOne=(v,l,r,zeroCoord)=>have(eq(mul(v,l),add(mul(v,r),1)),
 via(add(zmul(N,R)[0],0),sym(rw(zeroCoord,0,'hyp','ring')),add(zmul(N,R)[1],1),'hyp',rw(zeroCoord,0,'hyp','ring')),
 have(dvd(v,1),apply('dvd_remove_left',[v,mul(v,r),1],[witness(r,'ring'),change(t=>dvd(v,t),mul(v,l),add(mul(v,r),1),'hyp',witness(l,'ring'))]),
 have(eq(v,1),apply('dvd_one',[v]),rw(zeroCoord,0,'hyp',rw(v,1,'hyp','ring')))))
lemma('qu_abs_unit',[...N,...R],[znorm(N),unitP],absOne,
 have(either(eq(np,0),eq(nn,0)),apply('qu_normal_split',[np,nn]),cases(absOne,eq(np,0),divOne(nn,rn,rp,np),have(eq(nn,0),mp(neg(eq(np,0)),'hyp','hyp'),divOne(np,rp,rn,nn)))))
const zraw=gmul(par,X,Y),normX=gnorm(par,X),normY=gnorm(par,Y),normZ=gnorm(par,zraw),normOne=gnorm(par,unit)
const ng=zeq(normX,N),mulG=[zeq(zraw[0],one),zeq(zraw[1],nil)]
const unitProd=eqTrans(zmul(N,normY),zmul(normX,normY),one,mulCong(N,normX,normY,normY,eqSym(normX,N),eqRefl(normY)),
 eqTrans(zmul(normX,normY),normZ,one,eqSym(normZ,zmul(normX,normY),apply('qu_norm_mul_prior',[...par,...A,...B,...C,...D])),
 eqTrans(normZ,normOne,one,normCong(par,zraw,unit),'ring')))
const basePrem=[znorm(par),...X.map(znorm),znorm(N),ng],Yprem=[...Y.map(znorm),...mulG]
lemma('qu_unit_forward',[...par,...X.flat(),...N,...Y.flat()],[...basePrem,...Yprem],absOne,apply('qu_abs_unit',[...N,...normY],['hyp',unitProd]))
// Explicit inverse candidates are x conjugate or its negative according to signed norm.
const reC=gmul(par,X,conjg(X))[0],imC=gmul(par,X,conjg(X))[1],reNC=gmul(par,X,negg(conjg(X)))[0],imNC=gmul(par,X,negg(conjg(X)))[1]
const plusRes=and(zeq(reC,one),zeq(imC,nil)),minusRes=and(zeq(reNC,one),zeq(imNC,nil))
const nFromP=via(mul(np,nn),rw(np,1,'hyp','ring'),'hyp')
const pFromN=via(mul(np,nn),rw(nn,1,'hyp','ring'),'hyp')
const pOne=have(eq(nn,0),nFromP,both(eqTrans(reC,normX,one,'ring',eqTrans(normX,N,one,'hyp',rw(np,1,'hyp',rw(nn,0,'hyp','ring')))),'ring'))
const nOne=have(eq(np,0),pFromN,both(eqTrans(reNC,zneg(normX),one,'ring',eqTrans(zneg(normX),zneg(N),one,negCong(normX,N),rw(np,0,'hyp',rw(nn,1,'hyp','ring')))),'ring'))
lemma('qu_unit_conj',[...par,...X.flat(),...N],[...basePrem,eq(np,1)],plusRes,pOne)
lemma('qu_unit_negconj',[...par,...X.flat(),...N],[...basePrem,eq(nn,1)],minusRes,nOne)

const Yfresh=vars('freshY1 freshY2 freshY3 freshY4'),changeY=new Map(Y.flat().map((z,i)=>[z,Yfresh[i]])),yfPrem=Yprem.map(h=>replace(h,changeY))
const priorFirst=every(Yfresh,impl(...yfPrem,absOne))
const priorRest=conj(imp(eq(np,1),plusRes),imp(eq(nn,1),minusRes))
const priorAll=and(priorFirst,priorRest)
lemma('scope_zsqrtd_unit_norm_linked',[...par,...X.flat(),...N],basePrem,priorAll,pack(gens(Yfresh,intros(yfPrem.length,apply('qu_unit_forward',[...par,...X.flat(),...N,...Yfresh]))),intro(apply('qu_unit_conj',[...par,...X.flat(),...N])),intro(apply('qu_unit_negconj',[...par,...X.flat(),...N]))))
const priorProjection=left(priorRest,apply('scope_zsqrtd_unit_norm_linked',[...par,...X.flat(),...N]))
const priorAbs=invoke(Yfresh,yfPrem,absOne,Y.flat(),[],priorProjection)
// Reconstructed proof development draft only. No PA or native credit until stock acceptance.
const [dpos,dneg]=par
const normNegZero=(p,n)=>{const goal=eq(gnorm(par,X)[1],0);return have(either(eq(p,0),eq(n,0)),apply('qu_normal_split',[p,n]),cases(goal,eq(p,0),rw(p,0,'hyp','ring'),have(eq(n,0),mp(neg(eq(p,0)),'hyp','hyp'),rw(n,0,'hyp','ring'))))}
const normNegGoal=eq(normX[1],0)
function signsZero(i,zeros){if(i===2)return rw(dpos,0,'hyp',zeros.reduceRight((f,x)=>rw(x,0,'hyp',f),'ring'));const [p,n]=X[i];return have(either(eq(p,0),eq(n,0)),apply('qu_normal_split',[p,n]),cases(normNegGoal,eq(p,0),signsZero(i+1,[...zeros,p]),have(eq(n,0),mp(neg(eq(p,0)),'hyp','hyp'),signsZero(i+1,[...zeros,n]))))}
lemma('qn_nonpositive_raw',[...par,...X.flat()],[eq(dpos,0),...X.map(znorm)],normNegGoal,signsZero(0,[]))
const normalNonnegative=eq(nn,0)
const zeroSum=via(add(normX[0],nn),'ring',add(normX[1],np),'hyp',rw(normX[1],0,'hyp',rw(np,0,'hyp','ring')))
const nnLe=trans(nn,add(normX[0],nn),0,convert(nn,add(normX[0],nn),add(0,nn),add(normX[0],nn),plus(0,normX[0],nn,nn,zero(normX[0]),refl(nn))),fromEq(add(normX[0],nn),0,zeroSum))
lemma('qn_nonpositive_norm',[...par,...X.flat(),...N],[eq(dpos,0),...basePrem],normalNonnegative,
 have(normNegGoal,apply('qn_nonpositive_raw',[...par,...X.flat()]),have(either(eq(np,0),eq(nn,0)),apply('qu_normal_split',[np,nn]),cases(normalNonnegative,eq(np,0),apply('rp_zero_equal',[nn],[nnLe]),mp(neg(eq(np,0)),'hyp','hyp')))))
const posOne=eq(np,1),eqOne=zeq(N,one)
lemma('qn_unit_norm_one',[...par,...X.flat(),...N,...Y.flat()],[eq(dpos,0),...basePrem,...Yprem],eqOne,
 have(normalNonnegative,apply('qn_nonpositive_norm',[...par,...X.flat(),...N]),have(absOne,priorAbs,via(add(np,nn),rw(nn,0,'hyp','ring'),1,'hyp',rw(nn,0,'hyp','ring')))))
lemma('qn_norm_one_conj',[...par,...X.flat(),...N],[...basePrem,eqOne],plusRes,
 both(eqTrans(reC,normX,one,'ring',eqTrans(normX,N,one)),'ring'))
// Direct whole norm-one iff both conjugate products = one; no d sign restriction.
const cr=gmul(par,conjg(X),X)[0],ci=gmul(par,conjg(X),X)[1],bothConj=and(plusRes,and(zeq(cr,one),zeq(ci,nil)))
lemma('qn_norm_one_unitary',[...par,...X.flat(),...N],[...basePrem],and(imp(eqOne,bothConj),imp(bothConj,eqOne)),
 both(intro(both(both(eqTrans(reC,normX,one,'ring',eqTrans(normX,N,one)),'ring'),both(eqTrans(cr,normX,one,'ring',eqTrans(normX,N,one)),'ring'))),
 intro(unpack([plusRes,and(zeq(cr,one),zeq(ci,nil))],'hyp',unpack([zeq(reC,one),zeq(imC,nil)],'hyp',eqTrans(N,normX,one,eqSym(normX,N),eqTrans(normX,reC,one,'ring','hyp')))))))
// Associated norm equality uses raw norm-product and unit factor norm = 1.
// Let X be arbitrary, Y the multiplying unit and U its inverse. Graph evidence
// must cover both real and imaginary product coordinates; no hidden host unit premise.
const upair=[vars('urP urN'),vars('uiP uiN')],mnorm=gnorm(par,Y),UN=vars('unitNP unitNN'),prodXY=gmul(par,X,Y),prodYU=gmul(par,Y,upair)
const UyPrem=[znorm(par),...Y.map(znorm),znorm(UN),zeq(mnorm,UN),...upair.map(znorm),zeq(prodYU[0],one),zeq(prodYU[1],nil)]
const unitEq=apply('qn_unit_norm_one',[...par,...Y.flat(),...UN,...upair.flat()])
const prodEq=eqTrans(zmul(normX,mnorm),zmul(normX,UN),normX,mulCong(normX,normX,mnorm,UN,eqRefl(normX),'hyp'),
 eqTrans(zmul(normX,UN),zmul(normX,one),normX,mulCong(normX,normX,UN,one,eqRefl(normX),unitEq),'ring'))
lemma('qn_associated_norm',[...par,...X.flat(),...Y.flat(),...UN,...upair.flat()],[eq(dpos,0),...X.map(znorm),...UyPrem],zeq(gnorm(par,prodXY),normX),
 eqTrans(gnorm(par,prodXY),zmul(normX,mnorm),normX,apply('qu_norm_mul_prior',[...par,...X.flat(),...Y.flat()]),prodEq))
// Pure signed norm multiplicativity restricted to the full d≤0 intended source.
// Split only the two real coordinates; no forged instance or assumed norm law.
function enumNP(i,zs){if(i===2)return rw(dpos,0,'hyp',zs.reduceRight((f,x)=>rw(x,0,'hyp',f),'ring'));const [p,n]=[A,C][i];return have(either(eq(p,0),eq(n,0)),apply('qu_normal_split',[p,n]),cases(splitGoal,eq(p,0),enumNP(i+1,[...zs,p]),have(eq(n,0),mp(neg(eq(p,0)),'hyp','hyp'),enumNP(i+1,[...zs,n]))))}
lemma('qn_norm_mul_nonpositive',[...par,...X.flat(),...Y.flat()],[eq(dpos,0),...flags.map(znorm)],splitGoal,enumNP(0,[]))
const full=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))}
const unitBundle=conj(full('qn_unit_norm_one'),full('qn_norm_one_conj'))
const existing=JSON.parse(readFileSync('.work/zsqrtd-norm-unit-conditional-recovered-checked/task.json','utf8'))[1][2]
const pure=lemma('scope_qn_norm_mul_nonpositive',[],[],full('qn_norm_mul_nonpositive'),use('qn_norm_mul_nonpositive'))
// A new application proof uses the complete already verified unit-norm formula
// only as an explicit antecedent, to be discharged by actual PA Derives.app.
lemma('qn_associated_norm_split',[...par,...X.flat(),...Y.flat(),...UN,...upair.flat()],[eq(dpos,0),...X.map(znorm),...UyPrem],zeq(gnorm(par,prodXY),normX),
 eqTrans(gnorm(par,prodXY),zmul(normX,mnorm),normX,apply('qn_norm_mul_nonpositive',[...par,...X.flat(),...Y.flat()]),prodEq))
const terminal='scope_qn_associated_norm_recovered'
lemma(terminal,[],[],full('qn_associated_norm_split'),use('qn_associated_norm_split'))
const choose=process.env.QN_NORM_MUL==='1'
const proof=choose?request(pure):conditionalRequest(terminal,['qn_norm_mul_nonpositive'],[{name:'prior_full_unit_norm_one',members:['qn_unit_norm_one'],formula:existing}])
const task=['pa',proof[1],'?']
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('actual checked',r.evidence.sha256)}}finally{await worker.close()}
