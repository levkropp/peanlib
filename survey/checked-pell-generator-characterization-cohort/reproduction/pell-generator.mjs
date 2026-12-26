import './pell-nonsquare-iff.mjs'
import './pell-full-signed-generation.mjs'
import './pell-general-zpowers.mjs'
import './pell-fundamental-monotonic.mjs'
import {FF,norms} from './pell-fundamental.mjs'
import {Pos,Neg,Nonneg,GtOne,PN,rawPell} from './pell-general-invariants.mjs'
import {PP,PPStep} from './pell-general-powers.mjs'
import {ZP} from './pell-general-zpowers.mjs'
import {prodX,prodY} from './pell-general-product.mjs'
import {magVariant} from './pell-positive-variant.mjs'
import {icode,ecode,flat,imag,inorm,ieq,ile,i0,i1,iN,ineg,isq,imul,iadd,isub} from './eisenstein-core-helpers.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap,entries,request,lower} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul,posPred} from '../tools/order.mjs'
import {pos} from '../tools/divisibility.mjs'
import {either} from '../tools/sequence.mjs'
const D=icode(),A=ecode(),B=ecode(),C=ecode(),E=icode(),F=ecode(),G=ecode(),H=ecode()
const [dp,dn]=D,[X,Y]=A,[U,V]=B,[P,Q]=C,[xp,xn]=X,[yp,yn]=Y,[up,un]=U,[vp,vn]=V,[cp,cn]=P,[qp,qn]=Q,[ep,en]=E
const [n,k,i,j,d,t]=vars('n k i j d t')
const hn=[inorm(D),...norms(D,A),GtOne(X),Pos(Y)]
const coords=(A,B)=>flat(A).map((x,i)=>eq(x,flat(B)[i]))
const stateEq=(A,B)=>conj(...coords(A,B))
const inv=B=>[B[0],ineg(B[1])],opp=B=>[ineg(B[0]),ineg(B[1])]
const M=B=>[iN(imag(B[0])),iN(imag(B[1]))]
const sid=[i1,i0]
const genWitness=(D,A,B,E,C)=>conj(inorm(E),ZP(D,A,E,C),either(stateEq(B,C),stateEq(B,opp(C))))
const Gen=(D,A)=>{const B=ecode(),E=icode(),C=ecode();return every(flat(B),impl(...norms(D,B),exists(flat(E,C),genWitness(D,A,B,E,C))))}
const GenP=(D,A)=>conj(GtOne(A[0]),Pos(A[1]),Gen(D,A))
const minF=(D,A)=>{const B=ecode();return every(flat(B),impl(...norms(D,B),GtOne(B[0]),le(imag(A[0]),imag(B[0]))))}
const ppX=(n,B)=>invoke(flat(F),[PP(D,A,n,F)],Pos(F[0]),flat(B),['hyp'],spec(i,every(flat(F),imp(PP(D,A,i,F),Pos(F[0]))),n,apply('pp_power_x_positive',flat(D,A))))
const ppY=(n,B)=>invoke(flat(F),[PP(D,A,s(n),F)],Pos(F[1]),flat(B),['hyp'],spec(i,every(flat(F),imp(PP(D,A,s(i),F),Pos(F[1]))),n,apply('pp_power_y_positive',flat(D,A))))
const ppNorm=(n,B)=>invoke(flat(F),[PP(D,A,n,F)],conj(...norms(D,F)),flat(B),['hyp'],spec(i,every(flat(F),imp(PP(D,A,i,F),conj(...norms(D,F)))),n,apply('pp_power_invariant',flat(D,A))))
const xPos=apply('pell_general_gtone_pos',X)
const dPos=have(PN(D,X,Y),apply('pell_general_norm_extract',flat(D,A)),apply('pell_general_d_positive_gtone',flat(D,A)))
const raw=prodX(D,U,V,X,Y),parts=[inorm(P),ieq(raw,P),inorm(Q),ieq(prodY(U,V,X,Y),Q)]
const xs=add(mul(up,xp),mul(dp,mul(vp,yp)))
const allCanon=rw(dn,0,'hyp',rw(xn,0,'hyp',rw(yn,0,'hyp',rw(un,0,'hyp',rw(vn,0,'hyp','ring')))))
const xSumEq=via(ieq(raw,P)[1],rw(cn,0,'hyp',allCanon),ieq(raw,P)[2],'hyp',allCanon)
const xBound=convert(imag(X),imag(P),xp,cp,trans(xp,mul(up,xp),cp,convert(xp,mul(up,xp),mul(1,xp),mul(up,xp),times(1,up,xp,xp,'hyp',refl(xp))),witness(mul(dp,mul(vp,yp)),'hyp')),rw(xn,0,'hyp','ring'),rw(cn,0,'hyp','ring'))
const xChain=[
 [Pos(D),dPos],[Pos(X),xPos],[Pos(U),ppX(n,B)],[Nonneg(V),apply('pf_power_y_nonnegative',flat(D,A,n,B))],
 [Pos(P),ppX(s(n),C)],[eq(dn,0),apply('pell_general_pos_canon',D)],
 [eq(xn,0),apply('pell_general_pos_canon',X)],[eq(yn,0),apply('pell_general_pos_canon',Y)],
 [eq(un,0),apply('pell_general_pos_canon',U)],[eq(vn,0),apply('pell_general_nonneg_canon',V)],[eq(cn,0),apply('pell_general_pos_canon',P)],
 [lt(0,up),leLt(0,un,up,zero(un),'hyp')],[eq(xs,cp),xSumEq]]
const chain=xChain.reduceRight((b,[p,h])=>have(p,h,b),xBound)
lemma('pell_generator_x_step_bound',flat(D,A,n,B,C),[...hn,PP(D,A,n,B),PP(D,A,s(n),C)],le(imag(X),imag(P)),
 unpack(norms(D,B),ppNorm(n,B),unpack(norms(D,C),ppNorm(s(n),C),
 unpack(parts,apply('pp_pair_succ',flat(D,A,n,B,C)),chain))))
const total=(n,B,body)=>obtainAll(flat(B),PP(D,A,n,B),spec(i,exists(flat(F),PP(D,A,i,F)),n,use('pp_pair_total',...flat(D,A))),body)
lemma('pell_generator_x_power_bound',flat(D,A,n,C),[...hn,lt(0,n),PP(D,A,n,C)],le(imag(X),imag(P)),
 obtain(k,eq(n,s(k)),posPred(n),have(PP(D,A,s(k),C),change(t=>PP(D,A,t,C),n,s(k),'hyp','hyp'),
 total(k,B,apply('pell_generator_x_step_bound',flat(D,A,k,B,C))))))
const P0=change(t=>PP(D,A,t,C),ep,0,'hyp',mp(eq(en,0),left(ZP(D,A,E,C)[2])))
const posZ=mp(eq(en,0),left(ZP(D,A,E,C)[2]))
const en0=apply('signed_nonzero_negative_forces_zero_positive',E)
const eqN=invoke(flat(F),[PP(D,A,en,F)],stateEq(C,inv(F)),flat(B),['hyp'],mp(lt(0,en),mp(eq(ep,0),right(ZP(D,A,E,C)[1]))))
const noZero=neg(eq(ep,0))
const positiveExp=have(lt(0,ep),pos(ep,'hyp'),apply('pell_generator_x_power_bound',flat(D,A,ep,C),[...hn.map(()=> 'hyp'),'hyp',posZ]))
const zeroExp=unpack(coords(sid,C),apply('pp_pair_zero',flat(D,A,C),[P0]),absurd(conflict(add(1,cn),cp,'hyp',fromEq(cp,add(1,cn),via(1,sym(),rw(cn,0,sym(),'ring'))))))
const negExp=have(eq(ep,0),en0,have(lt(0,en),pos(en),total(en,B,unpack(coords(C,inv(B)),eqN,
 convert(imag(X),imag(P),imag(X),imag(U),apply('pell_generator_x_power_bound',flat(D,A,en,B)),'rfl',rw(cp,up,'hyp',rw(cn,un,'hyp','ring')))))))
lemma('pell_generator_x_zpower_bound',flat(D,A,E,C),[...hn,inorm(E),ZP(D,A,E,C),GtOne(P)],le(imag(X),imag(P)),
 cases(le(imag(X),imag(P)),eq(en,0),cases(le(imag(X),imag(P)),eq(ep,0),zeroExp,positiveExp),negExp))
const gB=Gen(D,A),gp=GenP(D,A)
const genAt=invoke(flat(F),norms(D,F),exists(flat(E,G),genWitness(D,A,F,E,G)),flat(B),norms(D,B).map(()=> 'hyp'))
const cGt=convert(s(add(1,cn)),cp,s(add(1,un)),up,'hyp',rw(cn,un,sym(),'ring'),'hyp')
const eqBranch=unpack(coords(B,C),'hyp',have(GtOne(P),cGt,
 convert(imag(X),imag(U),imag(X),imag(P),apply('pell_generator_x_zpower_bound',flat(D,A,E,C)),'rfl',rw(cp,up,sym(),rw(cn,un,sym(),'ring')))))
const oppBranch=unpack(coords(B,opp(C)),mp(neg(stateEq(B,C)),'hyp','hyp'),
 have(Pos(P),apply('zp_x_pos',flat(D,A,E,C),[inorm(D),...norms(D,A),inorm(E),ZP(D,A,E,C),'hyp'].map(()=> 'hyp')),
 absurd(conflict(un,up,apply('pell_general_gtone_pos',U),convert(up,un,cn,cp,weaken(cn,cp,'hyp'),'hyp',sym())))))
const genProof=have(Pos(X),xPos,obtainAll(flat(E,C),genWitness(D,A,B,E,C),genAt,
 unpack([inorm(E),ZP(D,A,E,C),either(stateEq(B,C),stateEq(B,opp(C)))],'hyp',
 cases(le(imag(X),imag(U)),stateEq(B,C),eqBranch,oppBranch))))
lemma('pell_generator_implies_minimum',flat(D,A,B),[...hn,gB,...norms(D,B),GtOne(U)],le(imag(X),imag(U)),genProof)
lemma('pell_generator_implies_fundamental',flat(D,A),[inorm(D),...norms(D,A),gp],FF(D,A),
 unpack([GtOne(X),Pos(Y),gB],'hyp',pack('hyp','hyp',gens(flat(B),intros(4,apply('pell_generator_implies_minimum',flat(D,A,B)))))))
const posE=[k,0],negE=[0,k]
const ppM=PP(D,A,k,C)
const directZ=both(intro('hyp'),intros(2,absurd(conflict(0,0,'hyp',zero(0)))))
lemma('pell_generator_pos_zpower',flat(D,A,k,C),[ppM],ZP(D,A,posE,C),directZ)
const invC=inv(C)
const ppWhenZero=change(t=>PP(D,A,t,C),k,0,'hyp','hyp')
const eqInv0=unpack(coords(sid,C),apply('pp_pair_zero',flat(D,A,C),[ppWhenZero]),
 change(z=>PP(D,A,0,[P,[Q[1],z]]),Q[1],Q[0],via(0,sym(),'hyp'),
   change(z=>PP(D,A,0,[P,[z,Q[1]]]),Q[0],Q[1],via(0,sym(),'hyp'),ppWhenZero)))
const invEq=unpack(coords(C,F),invoke(flat(G,H),[PP(D,A,k,G),PP(D,A,k,H)],stateEq(G,H),flat(C,F),['hyp','hyp'],spec(i,every(flat(G,H),impl(PP(D,A,i,G),PP(D,A,i,H),stateEq(G,H))),k,use('pp_pair_unique',...flat(D,A)))),pack('hyp','hyp','hyp','hyp'))
const negGen=both(intro(eqInv0),intros(2,gens(flat(F),intro(invEq))))
lemma('pell_generator_neg_zpower',flat(D,A,k,C),[ppM],ZP(D,A,negE,invC),negGen)
const M0=M(B)
const gSigned=ex(k,conj(le(k,imag(U)),PP(D,A,k,M0),magVariant(B,M0)))
const gTarget=exists(flat(E,C),genWitness(D,A,B,E,C))
const choose=(ee,cc,proof,variant)=>witnesses(flat(ee,cc),pack('ring',proof,variant))
const posZc=apply('pell_generator_pos_zpower',flat(D,A,k,M0)),negZc=apply('pell_generator_neg_zpower',flat(D,A,k,M0))
const firstC=choose(posE,M0,posZc,intro(absurd(mp(stateEq(B,M0),'hyp','hyp'))))
const secondC=choose(negE,inv(M0),negZc,intro(absurd(mp(stateEq(B,inv(M0)),'hyp','hyp'))))
const thirdC=choose(posE,M0,posZc,intro('hyp'))
const fourthC=choose(negE,inv(M0),negZc,intro('hyp'))
const alt0=stateEq(B,M0),alt1=stateEq(B,inv(M0)),alt2=stateEq(B,opp(M0)),alt3=stateEq(B,opp(inv(M0)))
const chooseVariant=cases(gTarget,alt0,firstC,have(either(alt1,either(alt2,alt3)),mp(neg(alt0),'hyp','hyp'),
 cases(gTarget,alt1,secondC,have(either(alt2,alt3),mp(neg(alt1),'hyp','hyp'),cases(gTarget,alt2,thirdC,have(alt3,mp(neg(alt2),'hyp','hyp'),fourthC))))))
lemma('pell_fundamental_implies_generator',flat(D,A),[inorm(D),...norms(D,A),FF(D,A)],GenP(D,A),
 have(GtOne(X),left(FF(D,A)[2]),have(Pos(Y),left(FF(D,A)[2][2],right(FF(D,A)[1])),
 pack('hyp','hyp',gens(flat(B),intros(3,obtain(k,conj(le(k,imag(U)),PP(D,A,k,M0),magVariant(B,M0)),apply('pf_signed_generation',flat(D,A,B)),unpack([le(k,imag(U)),PP(D,A,k,M0),magVariant(B,M0)],'hyp',chooseVariant))))))))
const gpB=GenP(D,B)
const uniqueMag=[eq(imag(X),imag(U)),eq(imag(Y),imag(V))]
const canonX=apply('pell_general_pos_canon',X),canonY=apply('pell_general_pos_canon',Y),canonU=apply('pell_general_pos_canon',U),canonV=apply('pell_general_pos_canon',V)
const uniq=unpack(uniqueMag,apply('pf_unique',flat(D,A,B)),
 have(Pos(X),xPos,have(Pos(U),apply('pell_general_gtone_pos',U),have(eq(xn,0),canonX,have(eq(yn,0),canonY,have(eq(un,0),canonU,have(eq(vn,0),canonV,
 pack(via(imag(X),rw(xn,0,'hyp','ring'),imag(U),'hyp',rw(un,0,'hyp','ring')),via(0,'hyp',sym()),
 via(imag(Y),rw(yn,0,'hyp','ring'),imag(V),'hyp',rw(vn,0,'hyp','ring')),via(0,'hyp',sym())))))))))
lemma('pell_positive_generator_unique',flat(D,A,B),[inorm(D),...norms(D,A),...norms(D,B),gp,gpB],stateEq(A,B),
 unpack([GtOne(X),Pos(Y),Gen(D,A)],'hyp',unpack([GtOne(U),Pos(V),Gen(D,B)],'hyp',
 have(FF(D,A),apply('pell_generator_implies_fundamental',flat(D,A)),have(FF(D,B),apply('pell_generator_implies_fundamental',flat(D,B)),uniq)))))
import {B as Bound,C as Cap} from './pell-approx-interval.mjs'
import {len,ns} from './pell-approx-collision.mjs'
import {sq,sqLE} from '../tools/sqrt.mjs'
const [x,y,z,w,bound]=vars('x y z w bound')
const Dn=iN(d),An=[iN(x),iN(y)],sol=(d,x,y)=>and(lt(0,y),eq(sq(x),add(mul(d,sq(y)),1)))
const limit=(d,t)=>mul(add(add(sq(d),mul(2,d)),2),sq(t))
const least=(d,x)=>{const z=v('z'),y=v('y');return all(z,imp(ex(y,sol(d,z,y)),le(x,z)))}
const natInput=[lt(1,x),sol(d,x,y),least(d,x)]
const magNorm=eq(sq(imag(U)),add(mul(d,sq(imag(V))),1))
const nativeNorm=via(sq(x),'ring',add(mul(d,sq(y)),1),'hyp','ring')
const nNorm=rawPell(Dn,An[0],An[1])
const bNorm=PN(Dn,U,V)
const bMag=via(add(sq(imag(U)),mul(0,sq(imag(V)))),'ring',add(1,mul(d,sq(imag(V)))),'hyp','ring')
const minAt=mp(ex(w,sol(d,imag(U),w)),spec(z,imp(ex(w,sol(d,z,w)),le(x,z)),imag(U)),witness(imag(V),both(apply('pell_large_x_nonzero_y',[d,imag(U),imag(V)]),'hyp')))
const minPrf=have(lt(1,imag(U)),apply('pell_general_gtone_mag',U),have(magNorm,bMag,convert(imag(An[0]),imag(U),x,imag(U),minAt)))
lemma('pell_natural_minimum_fundamental',[d,x,y],natInput,conj(...norms(Dn,An),FF(Dn,An)),
 unpack(sol(d,x,y).slice(1),'hyp',have(nNorm,nativeNorm,pack('ring','ring','hyp',pack(convert(s(add(1,0)),x,2,x,'hyp'),convert(1,y,1,y,'hyp'),
 gens(flat(B),intros(4,have(bNorm,apply('pell_general_norm_extract',flat(Dn,B)),minPrf))))))))
const Uprops=conj(...norms(Dn,An),GenP(Dn,An))
const exGen=exists([x,y],conj(le(x,limit(d,t)),le(y,limit(d,t)),Uprops,every(flat(B),impl(...norms(Dn,B),GenP(Dn,B),stateEq(An,B)))))
const minFields=[le(x,limit(d,t)),le(y,limit(d,t)),lt(1,x),sol(d,x,y),least(d,x)]
const actualG=have(GenP(Dn,An),apply('pell_fundamental_implies_generator',flat(Dn,An),['ring','hyp','hyp','hyp','hyp']),
 witnesses([x,y],pack('hyp','hyp',pack('hyp','hyp','hyp','hyp'),gens(flat(B),intros(4,apply('pell_positive_generator_unique',flat(Dn,An,B),['ring',...Array(8).fill('hyp')]))))))
lemma('pell_generator_exists_unique_bounded',[d,t],[lt(0,d),ns(d),Bound(d,len(d),t)],exGen,
 obtainAll([x,y],conj(...minFields),apply('scope_pell_minimum_bounded',[d,t]),unpack(minFields,'hyp',
 unpack([...norms(Dn,An),FF(Dn,An)],apply('pell_natural_minimum_fundamental',[d,x,y]),actualG))))
const paForm=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))}
const natNames=['pp_pair_zero','pp_pair_total','pp_pair_unique','pp_pair_succ','pp_power_invariant','pp_power_x_positive','pp_power_y_positive']
lemma('scope_generator_power_signed_bundle',[],[],and(conj(...natNames.map(paForm)),paForm('pf_signed_generation')),both(pack(...natNames.map(k=>use(k))),use('pf_signed_generation')))
const terminalNames=['scope_pell_minimum_full','scope_generator_power_signed_bundle','pell_generator_implies_fundamental','pell_fundamental_implies_generator','pell_positive_generator_unique','pell_generator_exists_unique_bounded']
lemma('scope_pell_generator_characterization',[],[],conj(...terminalNames.map(paForm)),pack(...terminalNames.map(k=>use(k))))
