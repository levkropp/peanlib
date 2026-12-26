import './pell-fundamental-inverse.mjs'
import {FF,norms} from './pell-fundamental.mjs'
import {PN,Pos,Neg,Nonneg,GtOne,rawPell} from './pell-general-invariants.mjs'
import {prodX,prodY} from './pell-general-product.mjs'
import {PP,PPStep} from './pell-general-powers.mjs'
import {icode,ecode,flat,imag,inorm,ieq,ile,i0,i1,ineg,isq,imul,iadd,isub,iSym,iTrans,iAddCong,iSubCong,iMulCong,normalizeI} from './eisenstein-core-helpers.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,absurd,cases,entries,request,lower} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul,cancelLt,succLe} from '../tools/order.mjs'
import {pos} from '../tools/divisibility.mjs'
import {strongInduction} from '../tools/prime-divisors.mjs'
const D=icode(),A=ecode(),B=ecode(),E=ecode(),F=ecode(),C=ecode(),[dp,dn]=D,[X,Y]=A,[U,V]=B,[xp,xn]=X,[yp,yn]=Y,[up,un]=U,[vp,vn]=V,[exP,exN]=E[0],[eyP,eyN]=E[1]
const [n,k,j,a,b]=vars('n k j a b'),rr=[prodX(D,U,V,X,ineg(Y)),prodY(U,V,X,ineg(Y))],[rX,rY]=rr
const rawNorm=(D,A)=>isub(isq(A[0]),imul(D,isq(A[1])))
const normA=rawNorm(D,A),invA=[X,ineg(Y)],normInv=rawNorm(D,invA)
lemma('pf_inv_norm',flat(D,A),[rawPell(D,X,Y)],rawPell(D,...invA),iTrans(normInv,normA,i1,'ring','hyp'))
const rawProd=[prodX(D,rX,rY,X,Y),prodY(rX,rY,X,Y)]
const canc=(R,U)=>iTrans(R,imul(U,normA),U,'ring',iTrans(imul(U,normA),imul(U,i1),U,iMulCong(U,U,normA,i1,'ring','hyp'),'ring'))
lemma('pf_inverse_cancel',flat(D,A,B),[rawPell(D,X,Y)],conj(ieq(rawProd[0],U),ieq(rawProd[1],V)),pack(canc(rawProd[0],U),canc(rawProd[1],V)))
const hs=[inorm(D),...norms(D,A),FF(D,A),...norms(D,B),GtOne(U),Pos(V)]
const stepH=[...hs,inorm(E[0]),ieq(rX,E[0]),inorm(E[1]),ieq(rY,E[1])]
const normRaw=apply('pell_general_mul_norm',flat(D,U,V,...invA),['hyp','hyp','hyp','hyp',rw(mul(yn,yp),mul(yp,yn),'ring','hyp'),'hyp',apply('pf_inv_norm',flat(D,A))])
const normTransfer=iTrans(rawNorm(D,E),rawNorm(D,rr),i1,
 iSubCong(isq(E[0]),isq(rX),imul(D,isq(E[1])),imul(D,isq(rY)),
 iMulCong(E[0],rX,E[0],rX,iSym(rX,E[0]),iSym(rX,E[0])),
 iMulCong(D,D,isq(E[1]),isq(rY),'ring',iMulCong(E[1],rY,E[1],rY,iSym(rY,E[1]),iSym(rY,E[1])))),normRaw)
lemma('pf_inverse_normalized_norm',flat(D,A,B,E),stepH,rawPell(D,...E),normTransfer)
const [rp,rn]=icode(),[cp,cn]=icode(),R=[rp,rn],S=[cp,cn]
const nonnegCong=cancel(cn,cp,rn,convert(add(cn,rn),add(cp,rn),add(rn,cn),add(rp,cn),plus(rn,rp,cn,cn,'hyp',refl(cn)),'ring',via(add(rn,cp),'hyp','ring')))
lemma('pf_nonneg_congr',flat(R,S),[ieq(R,S),Nonneg(R)],Nonneg(S),nonnegCong)
const xPos=apply('pp_pos_congr',flat(rX,E[0]),['hyp',apply('pf_inv_x_pos',flat(D,A,B))])
const yNonneg=apply('pf_nonneg_congr',flat(rY,E[1]),['hyp',apply('pf_inv_y_nonneg',flat(D,A,B))])
const Bpos=apply('pell_general_gtone_pos',U)
const rawLess=apply('pf_inv_x_lt_x',flat(D,A,B))
const lessRaw=lt(add(rX[0],un),add(rX[1],up))
const eqRaw=eq(rX[0],add(rX[1],exP))
const posLt=cancelLt(exP,up,rX[1],convert(s(add(exP,rX[1])),add(up,rX[1]),s(add(rX[0],un)),add(rX[1],up),rawLess,
 rw(rX[0],add(rX[1],exP),'hyp',rw(un,0,'hyp','ring')),'ring'))
const magLt=convert(s(imag(E[0])),imag(U),s(exP),up,posLt,rw(exN,0,'hyp','ring'),rw(un,0,'hyp','ring'))
lemma('pf_inverse_normalized_lt',flat(D,A,B,E),stepH,lt(imag(E[0]),imag(U)),
 have(Pos(U),Bpos,have(Pos(E[0]),xPos,have(eq(un,0),apply('pell_general_pos_canon',U),have(eq(exN,0),apply('pell_general_pos_canon',E[0]),have(eqRaw,via(add(rX[0],exN),rw(exN,0,'hyp','ring'),'hyp'),magLt))))))
const forwardE=[prodX(D,E[0],E[1],X,Y),prodY(E[0],E[1],X,Y)]
const tx=iAddCong(imul(E[0],X),imul(rX,X),imul(D,imul(E[1],Y)),imul(D,imul(rY,Y)),
 iMulCong(E[0],rX,X,X,iSym(rX,E[0]),'ring'),iMulCong(D,D,imul(E[1],Y),imul(rY,Y),'ring',iMulCong(E[1],rY,Y,Y,iSym(rY,E[1]),'ring')))
const ty=iAddCong(imul(E[0],Y),imul(rX,Y),imul(E[1],X),imul(rY,X),iMulCong(E[0],rX,Y,Y,iSym(rX,E[0]),'ring'),iMulCong(E[1],rY,X,X,iSym(rY,E[1]),'ring'))
const cancelPair=apply('pf_inverse_cancel',flat(D,A,B))
const stepCert=unpack([ieq(rawProd[0],U),ieq(rawProd[1],V)],cancelPair,pack('hyp',iTrans(forwardE[0],rawProd[0],U,tx,'hyp'),'hyp',iTrans(forwardE[1],rawProd[1],V,ty,'hyp')))
lemma('pf_inverse_normalized_forward',flat(D,A,B,E),stepH,PPStep(D,A,E,B),stepCert)
const output=(D,A,B,E)=>conj(...norms(D,E),Pos(E[0]),Nonneg(E[1]),lt(imag(E[0]),imag(B[0])),PPStep(D,A,E,B))
const stepProof=normalizeI(rX,E[0],normalizeI(rY,E[1],unpack([inorm(E[0]),ieq(rX,E[0])],'hyp',unpack([inorm(E[1]),ieq(rY,E[1])],'hyp',
 witnesses(flat(E),pack('hyp','hyp',apply('pf_inverse_normalized_norm',flat(D,A,B,E)),xPos,yNonneg,apply('pf_inverse_normalized_lt',flat(D,A,B,E)),apply('pf_inverse_normalized_forward',flat(D,A,B,E))))))))
lemma('pf_inverse_step',flat(D,A,B),hs,exists(flat(E),output(D,A,B,E)),stepProof)
// Strong natural induction on the positive real coordinate. The successor
// witness is appended to the exact graph after one verified inverse descent.
const eqCoords=(L,R)=>flat(L).map((v,i)=>eq(v,flat(R)[i]))
const stateEq=(L,R)=>conj(...eqCoords(L,R))
const ID=[i1,i0]
const stateReplace=(p,L,R,h='hyp',d='hyp')=>{
 const aa=flat(L),bb=flat(R),shape=x=>[x.slice(0,2),x.slice(2,4)];let now=[...aa],proof=d
 for(let i=0;i<aa.length;i++){const prev=[...now];now[i]=bb[i];proof=change(v=>{const tmp=[...prev];tmp[i]=v;return p(shape(tmp))},aa[i],bb[i],h,proof)}
 return proof
}
const genHs=[inorm(D),...norms(D,A),FF(D,A)]
const genGoal=(C)=>{const q=v('exponent');return ex(q,and(le(q,imag(C[0])),PP(D,A,q,C)))}
const genProps=C=>[...norms(D,C),Pos(C[0]),Nonneg(C[1])]
const P=n=>{const Q=ecode();return every(flat(Q),impl(...genProps(Q),eq(imag(Q[0]),n),genGoal(Q)))}
const idPower=use('pp_trace_base',...flat(D,A), // ppRecord(ID)=pair(pair(1,0),pair(0,0))
 ['pair',['pair',1,0],['pair',0,0]])
const baseBranch=C=>{
 const [U,V]=C,[up,un]=U,[vp,vn]=V
 const uv=PN(D,U,V),xOne=eq(imag(U),1),xP=eq(up,1),yP=eq(vp,0)
 const xPos=apply('pell_general_pos_canon',U),yNonneg=apply('pell_general_nonneg_canon',V)
 const idProof=pack(sym(),sym(),sym(),sym())
 const pp=unpack(eqCoords(ID,C),idProof,witness(0,both(zero(imag(C[0])),stateReplace(R=>PP(D,A,0,R),ID,C,'hyp',idPower))))
 return have(uv,apply('pell_general_norm_extract',flat(D,C)),
  have(xOne,apply('pell_general_y_zero_x_one',flat(D,C)),have(eq(un,0),xPos,have(eq(vn,0),yNonneg,
  have(xP,via(imag(U),rw(un,0,'hyp','ring'),'hyp'),have(yP,via(imag(V),rw(vn,0,'hyp','ring'),'hyp'),pp))))))
}
const nonzeroBranch=(C,t,ih)=>{
 const [U,V]=C,[up,un]=U,[vp,vn]=V,vu=PN(D,U,V),dZ=eq(imag(D),0)
 const posD=apply('pf_d_positive',flat(D,A))
 const dNonzero=intro(mp(eq(0,imag(D)),ne(0,imag(D),apply('pell_general_pos_mag',D)),sym()))
 const vNonzero= intro(mp(eq(imag(V),0),'hyp',via(vp,rw(vn,0,'hyp','ring'),'hyp')))
 const posV=convert(s(vn),vp,s(0),vp,pos(vp,vNonzero),rw(vn,0,'hyp','ring'),'rfl')
 const xLeOne=convert(1,up,s(un),up,'hyp',rw(un,0,'hyp','ring'),'rfl')
 const xNotOne=intro(have(eq(imag(U),1),via(up,rw(un,0,'hyp','ring'),sym()),absurd(mp(eq(imag(V),0),'hyp',apply('pell_general_x_one_y_zero',flat(D,C))))))
 const gtU=convert(s(add(1,un)),up,s(1),up,strict(1,up,xLeOne,xNotOne),rw(un,0,'hyp','ring'),'rfl')
 const less=lt(imag(E[0]),imag(U)),lessN=change(z=>lt(imag(E[0]),z),imag(U),t,'hyp','hyp')
 const prior=invoke(flat(F),[...genProps(F),eq(imag(F[0]),imag(E[0]))],genGoal(F),flat(E),['hyp','hyp','hyp','hyp','hyp','rfl'],ih(imag(E[0]),lessN))
 const reduced=obtainAll(flat(E),output(D,A,C,E),apply('pf_inverse_step',flat(D,A,C)),unpack([...norms(D,E),Pos(E[0]),Nonneg(E[1]),less,PPStep(D,A,E,C)],'hyp',
  obtain(k,and(le(k,imag(E[0])),PP(D,A,k,E)),prior,unpack([le(k,imag(E[0])),PP(D,A,k,E)],'hyp',witness(s(k),both(trans(s(k),s(imag(E[0])),imag(U),succLe(k,imag(E[0]),'hyp'),'hyp'),apply('pp_pair_extend',flat(D,A,k,E,C))))))))
 return have(vu,apply('pell_general_norm_extract',flat(D,C)),have(Pos(D),posD,have(neg(dZ),dNonzero,
  have(eq(un,0),apply('pell_general_pos_canon',U),have(eq(vn,0),apply('pell_general_nonneg_canon',V),have(Pos(V),posV,have(GtOne(U),gtU,reduced)))))))
}

const below=n=>{const i=v('smaller');return all(i,imp(lt(i,n),P(i)))}
const ihAt=(n,t,h)=>{const i=v('smaller');return mp(lt(t,n),spec(i,imp(lt(i,n),P(i)),t),h)}
lemma('pf_generation_base',flat(D,A,C),[...genHs,...genProps(C),eq(imag(C[1]),0)],genGoal(C),baseBranch(C))
lemma('pf_generation_advance',flat(D,A,C,n),[...genHs,...genProps(C),eq(imag(C[0]),n),neg(eq(imag(C[1]),0)),below(n)],genGoal(C),nonzeroBranch(C,n,(t,h)=>ihAt(n,t,h)))
const stepBody=gens(flat(C),intros(6,cases(genGoal(C),eq(imag(C[1]),0),apply('pf_generation_base',flat(D,A,C)),apply('pf_generation_advance',flat(D,A,C,n)))))
lemma('pf_generation_step',flat(D,A,n),[...genHs,below(n)],P(n),stepBody)
lemma('pf_generation_induction',flat(D,A),genHs,all(n,P(n)),strongInduction(P,(t,ih)=>apply('pf_generation_step',flat(D,A,t))))
const finalUse=invoke(flat(C),[...genProps(C),eq(imag(C[0]),imag(B[0]))],genGoal(C),flat(B),['hyp','hyp','hyp','hyp','hyp','rfl'],spec(n,P(n),imag(B[0]),apply('pf_generation_induction',flat(D,A))))
lemma('pf_eq_pow_nonneg',flat(D,A,B),[...genHs,...genProps(B)],genGoal(B),finalUse)
