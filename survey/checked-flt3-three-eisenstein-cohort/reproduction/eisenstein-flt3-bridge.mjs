import {icode,ecode,flat,i0,i1,i2,iN,inorm,imag,ieq,ineg,iadd,isub,imul,isq,ezero,eone,omega,lambda,escalar,enorm,eeq,eadd,eneg,esub,emul,econj,enraw,normG,eNonzero,iSym,iTrans,iAddCong,iNegCong,iSubCong,iMulCong,eRefl,eSym,eTrans,eAddCong,eNegCong,eSubCong,eMulCong,eAssoc,eComm,normCong,normalizeI,normalizeE} from './eisenstein-core-helpers.mjs'
import {IRes,DivE,lRes,rCong} from './eisenstein-lambda-helpers.mjs'
import {CopE,LinE} from './eisenstein-coprime-helpers.mjs'
import {UnitE} from './eisenstein-domain-helpers.mjs'
import {CubeG,MulG,Cubes} from './eisenstein-cubeg-helpers.mjs'
import {normAny} from './eisenstein-cubeunit-helpers.mjs'
import {SolCore} from './eisenstein-solution-descent.mjs'
import './eisenstein-full-descent.mjs'
import {vars,v,s,add,mul,eq,le,lt,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses,congr,gap} from '../tools/calculus.mjs'
import {either,divides as dvd} from '../tools/sequence.mjs'
import {modEq as M,coprime as CP,gcd as G} from '../tools/graphs.mjs'
import {msym,mtrans,changeM} from '../tools/modular.mjs'
import {iff} from '../tools/divisibility.mjs'
import {ne,change} from '../tools/order.mjs'
const A=icode(),B=icode(),C=icode(),D=icode(),U=icode(),V=icode(),[ap,an]=A,[bp,bn]=B
const [a,b,k,d,x1,x2,y1,y2]=vars('a b k d x1 x2 y1 y2')
const eA=escalar(A),eB=escalar(B),eC=escalar(C),lamA=DivE(lambda,eA),lrA=lRes(eA,0),srA=IRes(3,A,0),dA=dvd(3,imag(A))
const srPos=changeM(3,ap,0,ap,add(an,0),'hyp','ring',rw(an,0,'hyp','ring'))
const srNeg=msym(3,0,an,changeM(3,0,an,ap,add(an,0),'hyp','hyp','ring'))
const forward=cases(dA,eq(ap,0),change(t=>dvd(3,t),an,imag(A),rw(ap,0,'hyp','ring'),apply('mod_eq_zero_dvd',[3,an],[srNeg])),
 have(eq(an,0),apply('signed_nonzero_negative_forces_zero_positive',[an,ap],[via(mul(ap,an),'ring','hyp'),'hyp']),
 change(t=>dvd(3,t),ap,imag(A),rw(an,0,'hyp','ring'),apply('mod_eq_zero_dvd',[3,ap],[srPos]))))
const backNeg=changeM(3,ap,add(an,0),0,an,msym(3,an,0,apply('dvd_mod_eq_zero_nat',[3,an],[change(t=>dvd(3,t),imag(A),an,rw(ap,0,'hyp','ring'),'hyp')])),sym(),'ring')
const backPos=changeM(3,ap,add(an,0),ap,0,apply('dvd_mod_eq_zero_nat',[3,ap],[change(t=>dvd(3,t),imag(A),ap,rw(an,0,'hyp','ring'),'hyp')]),'ring',sym(rw(an,0,'hyp','ring')))
const backward=cases(srA,eq(ap,0),backNeg,have(eq(an,0),apply('signed_nonzero_negative_forces_zero_positive',[an,ap],[via(mul(ap,an),'ring','hyp'),'hyp']),backPos))
lemma('ei_scalar_lambda_forward',flat(A),[inorm(A),lamA],dA,have(lrA,apply('ei_lambda_dvd_forward',flat(eA)),have(srA,rCong(3,iadd(A,i0),A,0,'ring','hyp'),forward)))
lemma('ei_scalar_lambda_backward',flat(A),[inorm(A),dA],lamA,apply('ei_lambda_dvd_backward',flat(eA),[rCong(3,A,iadd(A,i0),0,'ring',backward)]))
lemma('ei_scalar_lambda_free',flat(A),[inorm(A),neg(dA)],neg(lamA),intro(mp(dA,'hyp',apply('ei_scalar_lambda_forward',flat(A)))))
const sz=eeq(eA,ezero),zeroMag=eq(imag(A),0)
const anZero=via(add(an,0),'ring',add(ap,0),sym(),rw(ap,0,'hyp','ring'))
const apZero=via(add(ap,0),'ring',add(an,0),'hyp',rw(an,0,'hyp','ring'))
lemma('ei_scalar_nonzero',flat(A),[inorm(A),neg(zeroMag)],eNonzero(eA),intro(have(ieq(A,i0),left(ieq(i0,i0)),
 cases('bot',eq(ap,0),mp(zeroMag,'hyp',rw(ap,0,'hyp',rw(an,0,anZero,'ring'))),
 have(eq(an,0),apply('signed_nonzero_negative_forces_zero_positive',[an,ap],[via(mul(ap,an),'ring','hyp'),'hyp']),
 mp(zeroMag,'hyp',rw(an,0,'hyp',rw(ap,0,apZero,'ring'))))))))
// Integer signed Bezout from ordinary magnitude Bezout coefficients, with explicit sign adjustment.
const bz=(a,b)=>{const [x1,x2,y1,y2]=vars('x1 x2 y1 y2');return exists([x1,x2,y1,y2],eq(add(mul(a,x1),mul(b,x2)),add(add(mul(a,y1),mul(b,y2)),1)))}
const gcdOne=pack(use('one_divides',a),use('one_divides',b),gen(k,intros(2,change(t=>dvd(k,t),k,1,invoke([d],[dvd(d,a),dvd(d,b)],eq(d,1),[k]),witness(1,'ring')))))
lemma('ei_nat_coprime_gcd_one',[a,b],[CP(a,b)],G(a,b,1),gcdOne)
lemma('ei_nat_coprime_bezout',[a,b],[CP(a,b)],bz(a,b),apply('bezout',[a,b,1],[apply('ei_nat_coprime_gcd_one',[a,b])]))
const signGoal=exists(flat(U),ieq(imul(U,A),imul(D,iN(imag(A)))))
lemma('ei_signed_magnitude_coeff',flat(A,D),[inorm(A)],signGoal,cases(signGoal,eq(ap,0),witnesses(flat(ineg(D)),rw(ap,0,'hyp','ring')),have(eq(an,0),apply('signed_nonzero_negative_forces_zero_positive',[an,ap],[via(mul(ap,an),'ring','hyp'),'hyp']),witnesses(flat(D),rw(an,0,'hyp','ring')))))
const coeffA=[x1,y1],coeffB=[x2,y2],bzEq=eq(add(mul(imag(A),x1),mul(imag(B),x2)),add(add(mul(imag(A),y1),mul(imag(B),y2)),1))
const nLin=iadd(imul(coeffA,iN(imag(A))),imul(coeffB,iN(imag(B)))),sLin=iadd(imul(U,A),imul(V,B))
const goalLin=LinE(eA,eB,escalar(U),escalar(V))
const eqScalar=eAddCong(emul(escalar(U),eA),escalar(imul(U,A)),emul(escalar(V),eB),escalar(imul(V,B)),use('ei_scalar_mul',...flat(U,A)),use('ei_scalar_mul',...flat(V,B)))
const sLinEq=iTrans(sLin,nLin,i1,iAddCong(imul(U,A),imul(coeffA,iN(imag(A))),imul(V,B),imul(coeffB,iN(imag(B)))),via(bzEq[1],'ring',bzEq[2],'hyp','ring'))
lemma('ei_scalar_coprime_bezout',flat(A,B),[inorm(A),inorm(B),CP(imag(A),imag(B))],CopE(eA,eB),
 obtainAll([x1,x2,y1,y2],bzEq,apply('ei_nat_coprime_bezout',[imag(A),imag(B)]),
 obtainAll(flat(U),ieq(imul(U,A),imul(coeffA,iN(imag(A)))),apply('ei_signed_magnitude_coeff',flat(A,coeffA)),
 obtainAll(flat(V),ieq(imul(V,B),imul(coeffB,iN(imag(B)))),apply('ei_signed_magnitude_coeff',flat(B,coeffB)),
 witnesses(flat(escalar(U),escalar(V)),eTrans(goalLin,escalar(sLin),eone,eTrans(goalLin,eadd(escalar(imul(U,A)),escalar(imul(V,B))),escalar(sLin),eqScalar,both('ring','ring')),both(sLinEq,'ring')))))))
const iCube=A=>imul(imul(A,A),A),cA=escalar(iCube(A)),cB=escalar(iCube(B)),cC=escalar(iCube(C))
lemma('ei_scalar_cube_graph',flat(A),[],CubeG(eA,cA),witnesses(flat(escalar(isq(A))),both(use('ei_scalar_mul',...flat(A,A)),use('ei_scalar_mul',...flat(isq(A),A)))))
lemma('ei_unit_one',[],[],UnitE(eone),witnesses(flat(eone),both('ring','ring')))
const Hpre=[inorm(A),inorm(B),inorm(C),neg(eq(imag(C),0)),neg(dvd(3,imag(A))),neg(dvd(3,imag(B))),dvd(3,imag(C)),CP(imag(A),imag(B))]
const signSum=ieq(iadd(iCube(A),iCube(B)),iCube(C))
const S=ecode(),T=ecode(),W=ecode(),E=ecode(),P=ecode(),Q=ecode(),R=ecode(),n=v('norm')
const noSol=n=>{const A=ecode(),B=ecode(),C=ecode(),U=ecode(),P=ecode(),Q=ecode(),R=ecode();return every(flat(A,B,C,U,P,Q,R),impl(SolCore(A,B,C,U,P,Q,R),normG(C,n),'bot'))}
const eqFinal=eTrans(eadd(cA,cB),cC,emul(eone,cC),both('hyp','ring'),eSym(emul(eone,cC),cC,eTrans(emul(eone,cC),emul(cC,eone),cC,eComm(eone,cC),use('ei_emul_one',...flat(cC)))))
const sol=pack(apply('ei_scalar_nonzero',flat(C)),apply('ei_scalar_lambda_free',flat(A)),apply('ei_scalar_lambda_free',flat(B)),apply('ei_scalar_lambda_backward',flat(C)),apply('ei_scalar_coprime_bezout',flat(A,B)),use('ei_unit_one'),use('ei_scalar_cube_graph',...flat(A)),use('ei_scalar_cube_graph',...flat(B)),use('ei_scalar_cube_graph',...flat(C)),eqFinal)
const noUse=invoke(flat(S,T,W,E,P,Q,R),[SolCore(S,T,W,E,P,Q,R),normG(W,n)],'bot',flat(eA,eB,eC,eone,cA,cB,cC),[sol,'hyp'],spec(k,noSol(k),n,use('ei_generalized_flt3_impossible')))
lemma('ei_flt3_exact_case2_h',flat(A,B,C),Hpre,neg(signSum),intro(normAny(eC,n,noUse)))
