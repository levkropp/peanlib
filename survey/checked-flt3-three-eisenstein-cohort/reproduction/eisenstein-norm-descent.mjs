import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {normTotal,normProduct,normFunctional,normPos} from './eisenstein-norm-helpers.mjs'
import {DivE} from './eisenstein-lambda-helpers.mjs'
import {L2,L3,L4,L6} from './eisenstein-lambda-powers.mjs'
import {UnitE} from './eisenstein-domain-helpers.mjs'
import {CubeG,MulG,Cubes} from './eisenstein-cubeg-helpers.mjs'
import {normAny} from './eisenstein-cubeunit-helpers.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,weaken,posMul,convert,change,opposite,notLe,notLt,eqLE,timesLt,cancelMulLt,leLt} from '../tools/order.mjs'
import {pos} from '../tools/divisibility.mjs'
const [a,b,c,x,y,z,d,n,k,p,q,r]=vars('a b c x y z d n k p q r'),cu=a=>mul(mul(a,a),a),sq=a=>mul(a,a)
const nxEq=eq(x,cu(b)),normEq=eq(mul(x,mul(y,z)),cu(d))
const yzPos=posMul(y,z)
const lowerX=convert(x,mul(x,mul(y,z)),mul(x,1),mul(x,mul(y,z)),times(x,x,1,mul(y,z),refl(x),yzPos))
const cubeLE=trans(cu(b),x,cu(d),fromEq(cu(b),x,sym()),trans(x,mul(x,mul(y,z)),cu(d),lowerX,fromEq(mul(x,mul(y,z)),cu(d),'hyp')))
const cubeLT=timesLt(sq(d),sq(b),d,b,timesLt(d,b,d,b,'hyp','hyp',weaken(d,b)),'hyp',weaken(d,b))
lemma('ei_cube_nat_mono_cancel',[b,d],[le(cu(b),cu(d)),lt(0,d)],le(b,d),notLt(d,b,intro(conflict(cu(d),cu(b),cubeLT,'hyp'))))
const bLE=apply('ei_cube_nat_mono_cancel',[b,d],[cubeLE,'hyp'])
const strict9=convert(s(mul(3,d)),mul(9,d),add(mul(3,d),1),add(mul(3,d),mul(6,d)),plus(mul(3,d),mul(3,d),1,mul(6,d),refl(mul(3,d)),posMul(6,d,witness(5),'hyp')))
lemma('ei_norm_numeric_descent',[b,d,x,y,z,n,k],[nxEq,normEq,lt(0,y),lt(0,z),lt(0,d),eq(n,mul(9,d)),eq(k,mul(3,b))],lt(k,n),
 convert(s(k),n,s(mul(3,b)),mul(9,d),leLt(mul(3,b),mul(3,d),mul(9,d),times(3,3,b,d,refl(3),bLE),strict9),rw(k,mul(3,b),'hyp','ring'),sym()))
const A=ecode(),B=ecode(),C=ecode(),D=ecode(),X=ecode(),Y=ecode(),Z=ecode(),U=ecode(),Q=ecode(),P=ecode(),V=ecode(),W=ecode(),S=ecode(),E=ecode(),em=emul
const eref=X=>use('ei_eeq_refl',...flat(X))
lemma('ei_norm_any_nonzero',flat(A,a),[normG(A,a),eNonzero(A)],lt(0,a),normalizeE(A,S,unpack([enorm(S),eeq(A,S)],'hyp',
 normPos(S,a,'hyp',iTrans(enraw(S),enraw(A),iN(a),iSym(enraw(A),enraw(S),normCong(A,S)),'hyp'),apply('ei_enz_congr',flat(A,S))))))
lemma('ei_cube_graph_nonzero',flat(A,B),[CubeG(A,B),eNonzero(A)],eNonzero(B),obtainAll(flat(S),Cubes(A,S,B),'hyp',unpack([MulG(A,A,S),MulG(S,A,B)],'hyp',
 have(eNonzero(S),apply('ei_enz_congr',flat(em(A,A),S),[apply('ei_domain_no_zero_product',flat(A,A)),'hyp']),
 apply('ei_enz_congr',flat(em(S,A),B),[apply('ei_domain_no_zero_product',flat(S,A)),'hyp'])))))
const CD=em(L2,D),BX=em(lambda,B),YZ=em(Y,Z),prod=em(X,YZ),UQ=em(U,Q)
const graphUnit=conj(CubeG(B,P),UnitE(V),MulG(P,V,X))
const normGoal=exists(flat(E,k),conj(enorm(E),MulG(lambda,B,E),normG(E,k),lt(k,n),eNonzero(E)))
const dNonzero=apply('ei_ediv_nonzero_divisor',flat(D,C),[witnesses(flat(L2),eTrans(em(D,L2),CD,C,eComm(D,L2),'hyp')),'hyp'])
const yzNorm=normProduct(Y,Z,W,y,z,p)
const productNorm=normProduct(X,W,S,x,p,q)
const unitNormU=apply('ei_all_units_norm_one',flat(U))
const qCube=apply('ei_cube_graph_norm',flat(D,Q,d,r))
const prodNormRead=normProduct(U,Q,S,1,r,q,'hyp','hyp','hyp','hyp')
const eqXYZ=via(mul(x,p),rw(p,mul(y,z),'hyp','ring'),q,sym(),mul(1,r),'hyp',r,'ring','hyp')
const nC=normProduct(L2,D,C,9,d,n,'hyp','ring','hyp','hyp')
const nE=normProduct(lambda,B,E,3,b,k,'hyp','ring','hyp','hyp')
const final=witnesses(flat(E,k),pack('hyp','hyp','hyp',apply('ei_norm_numeric_descent',[b,d,x,y,z,n,k]),
 apply('ei_enz_congr',flat(BX,E),[apply('ei_domain_no_zero_product',flat(lambda,B),[use('ei_lambda_nonzero'),'hyp']),'hyp'])))
const proof= normAny(D,d,have(eNonzero(D),dNonzero,have(lt(0,d),apply('ei_norm_any_nonzero',flat(D,d)),normAny(B,b,normAny(X,x,normAny(Y,y,normAny(Z,z,
 have(lt(0,y),apply('ei_norm_any_nonzero',flat(Y,y)),have(lt(0,z),apply('ei_norm_any_nonzero',flat(Z,z)),
 have(eq(x,cu(b)),apply('ei_cubeunit_norm',flat(X,B,P,V,x,b)),normalizeE(YZ,W,unpack([enorm(W),MulG(Y,Z,W)],'hyp',normTotal(W,p,have(eq(p,mul(y,z)),yzNorm,
 normalizeE(em(X,W),S,unpack([enorm(S),MulG(X,W,S)],'hyp',normTotal(S,q,have(eq(q,mul(x,p)),productNorm,
 have(MulG(U,Q,S),eTrans(UQ,prod,S,eSym(prod,UQ),eTrans(prod,em(X,W),S,eMulCong(X,X,YZ,W,eref(X),'hyp'),'hyp')),
 normAny(Q,r,have(normG(U,1),unitNormU,have(eq(q,mul(1,r)),prodNormRead,have(eq(r,cu(d)),qCube,
 have(normEq,eqXYZ,have(eq(n,mul(9,d)),nC,normalizeE(BX,E,unpack([enorm(E),MulG(lambda,B,E)],'hyp',normTotal(E,k,
 have(eq(k,mul(3,b)),nE,final)))))))))))))))))))))))))))))
lemma('ei_norm_graph_descent',flat(C,D,X,Y,Z,U,Q,B,P,V,n),[eNonzero(C),eNonzero(B),eNonzero(Y),eNonzero(Z),MulG(L2,D,C),CubeG(D,Q),UnitE(U),eeq(prod,UQ),graphUnit,normG(C,n)],normGoal,proof)
