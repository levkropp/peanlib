import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {division as Div,modEq as M,distance as D,odd as O} from '../tools/graphs.mjs'
import {divides as dvd} from '../tools/sequence.mjs'
import {pos,factor} from '../tools/divisibility.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {mtrans,msym,changeM} from '../tools/modular.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [m,h,a,b,c,d,r,k,t,u,A,B,p]=vars('m half a b c d r k t u A B p')
const [ap0,an0,bp0,bn0,cp0,cn0,dp0,dn0,z0,z1,z2,z3]=vars('ap an bp bn cp cn dp dn z0 z1 z2 z3')
const as=[a,b,c,d],P=[ap0,bp0,cp0,dp0],N=[an0,bn0,cn0,dn0],zs=[z0,z1,z2,z3]
const sq=x=>mul(x,x),sum=(...xs)=>xs.reduce((a,b)=>add(a,b)),norm=(...xs)=>sum(...xs.map(sq)),twice=x=>mul(2,x),cross=(a,b)=>mul(2,mul(a,b)),gEq=(a,b,t)=>eq(add(a,t),b)
const normal=(p,n)=>eq(mul(p,n),0),centerMod=(m,a,p,n)=>M(m,add(a,n),p)
const Center=(m,a,p,n)=>conj(normal(p,n),lt(twice(add(p,n)),m),centerMod(m,a,p,n))
const centerExists=(m,a)=>{const [p,n]=vars('positive negative');return exists([p,n],Center(m,a,p,n))}
const mEq=eq(m,add(twice(h),1))
const posM=change(v=>lt(0,v),add(twice(h),1),m,sym(),witness(twice(h),'ring'))
const remM=change(v=>M(m,v,r),add(mul(m,k),r),a,'hyp',use('nat_mod_eq_modulus_mul_add',m,k,r))
const halfBound=x=>change(v=>lt(twice(x),v),s(twice(h)),m,via(add(twice(h),1),'ring',sym()),leLt(twice(x),twice(h),s(twice(h)),times(2,2,x,h,refl(2),'hyp'),refl(s(twice(h)))))
const positiveCenter=witnesses([r,0],pack('ring',change(v=>lt(v,m),twice(r),twice(add(r,0)),'ring',halfBound(r)),changeM(m,add(a,0),r,a,r,remM)))
const negativeBound=cancel(t,h,s(h),change(v=>le(add(t,s(h)),v),add(t,r),add(h,s(h)),via(add(r,t),'ring',m,'hyp',add(twice(h),1),'hyp','ring'),plus(t,t,s(h),r,refl(t),notLe(r,h))))
const negativeCenter=gap(t,r,m,
have(le(t,h),negativeBound,witnesses([0,t],pack('ring',change(v=>lt(v,m),twice(t),twice(add(0,t)),'ring',halfBound(t)),
mtrans(m,add(a,t),m,0,changeM(m,add(a,t),m,add(a,t),add(r,t),apply('nat_mod_eq_add_right',[m,a,r,t],[remM]),'ring','hyp'),use('nat_modulus_mod_eq_zero',m))))),weaken(r,m))
lemma('f4_center_odd',[m,h,a],[mEq],centerExists(m,a),
obtainAll([k,r],Div(a,m,k,r),apply('division_total',[a,m],[posM]),unpack([lt(r,m),eq(add(mul(m,k),r),a)],'hyp',
cases(centerExists(m,a),le(r,h),positiveCenter,negativeCenter))))
// Opposite residues have equal squares.
const opp=M(m,add(a,b),0),AB=mul(a,b)
const zeroA=changeM(m,add(AB,sq(a)),0,mul(add(a,b),a),mul(0,a),apply('nat_mod_eq_mul_right',[m,add(a,b),0,a]))
const zeroB=changeM(m,add(AB,sq(b)),0,mul(add(a,b),b),mul(0,b),apply('nat_mod_eq_mul_right',[m,add(a,b),0,b]))
lemma('f4_opposite_square',[m,a,b],[opp],M(m,sq(a),sq(b)),
apply('nat_mod_eq_add_left_cancel_prime',[m,sq(a),sq(b),AB],[mtrans(m,add(AB,sq(a)),0,add(AB,sq(b)),zeroA,msym(m,add(AB,sq(b)),0,zeroB))]))
const centerSquare=M(m,sq(a),sq(add(p,t)))
const posSquare=changeM(m,sq(a),sq(add(p,t)),sq(a),sq(p),apply('nat_mod_eq_mul',[m,a,p,a,p],[changeM(m,a,p,add(a,t),p,'hyp',rw(t,0,'hyp')),changeM(m,a,p,add(a,t),p,'hyp',rw(t,0,'hyp'))]),'ring',rw(t,0,'hyp'))
const negSquare=changeM(m,sq(a),sq(add(p,t)),sq(a),sq(t),apply('f4_opposite_square',[m,a,t],[changeM(m,add(a,t),0,add(a,t),p,'hyp','ring','hyp')]),'ring',rw(p,0,'hyp'))
lemma('f4_center_square',[m,a,p,t],[normal(p,t),centerMod(m,a,p,t)],centerSquare,
cases(centerSquare,eq(p,0),negSquare,have(eq(t,0),['dne',intro(mp(eq(mul(p,t),0),apply('product_nonzero',[p,t]),'hyp'))],posSquare)))
const zeroMag=eq(add(p,t),0)
const coordZero=(p,t)=>eqLE(p,0,trans(p,add(p,t),0,witness(t,'ring'),fromEq(add(p,t),0,'hyp')),zero(p))
lemma('f4_center_zero_dvd',[m,a,p,t],[zeroMag,centerMod(m,a,p,t)],dvd(m,a),
have(eq(p,0),coordZero(p,t),have(eq(t,0),eqLE(t,0,trans(t,add(p,t),0,witness(p,'ring'),fromEq(add(p,t),0,'hyp')),zero(t)),
apply('mod_eq_zero_dvd',[m,a],[changeM(m,a,0,add(a,t),p,'hyp',rw(t,0,'hyp'),'hyp')]))))
// Signed quaternion product of (a,b,c,d) and conjugate centered residues.
// Each pair [index of coefficient, index of residue, sign] gives a summand.
const rows=[[[0,0,1],[1,1,1],[2,2,1],[3,3,1]],[[0,1,-1],[1,0,1],[2,3,-1],[3,2,1]],
[[0,2,-1],[1,3,1],[2,0,1],[3,1,-1]],[[0,3,-1],[1,2,-1],[2,1,1],[3,0,1]]]
const coeff=(term,side)=>term[2]===side?P[term[1]]:N[term[1]]
const sideTerm=(term,side)=>mul(as[term[0]],coeff(term,side))
const L=rows.map(row=>sum(...row.map(t=>sideTerm(t,1)))),R=rows.map(row=>sum(...row.map(t=>sideTerm(t,-1))))
const Mags=P.map((p,i)=>add(p,N[i])),normA=norm(...as),normR=norm(...Mags),normZ=norm(...zs)
const normalPs=P.map((p,i)=>normal(p,N[i])),centerPs=P.map((p,i)=>centerMod(m,as[i],p,N[i]))
const gapPs=zs.map((z,i)=>D(L[i],R[i],z))
lemma('f4_center_gap_sq_left',[A,B,t],[gEq(A,B,t)],eq(add(sq(A),sq(B)),add(sq(t),cross(A,B))),
via(add(sq(A),sq(add(A,t))),rw(B,add(A,t),sym()),add(sq(t),cross(A,add(A,t))),'ring',rw(add(A,t),B,'hyp')))
const gIdent=eq(add(sq(A),sq(B)),add(sq(t),cross(A,B)))
lemma('f4_center_gap_sq',[A,B,t],[D(A,B,t)],gIdent,
cases(gIdent,gEq(A,B,t),apply('f4_center_gap_sq_left',[A,B,t]),
via(add(sq(B),sq(A)),'ring',add(sq(t),cross(B,A)),apply('f4_center_gap_sq_left',[B,A,t],[mp(neg(gEq(A,B,t)),'hyp')]),'ring')))
// Keep polynomial proof work bounded: the unsigned four-square identity,
// vector expansion, and scalar polar cancellation are separate PA lemmas.
const S0=xs=>xs.length?sum(...xs):0
const uArray=X=>rows.flatMap(row=>[S0(row.filter(t=>t[2]===1).map(t=>mul(as[t[0]],X[t[1]]))),S0(row.filter(t=>t[2]===-1).map(t=>mul(as[t[0]],X[t[1]])))])
const F=X=>sum(...[0,1,2,3].map(i=>add(sq(X[2*i]),sq(X[2*i+1]))))
const C=X=>sum(...[0,1,2,3].map(i=>mul(X[2*i],X[2*i+1])))
const swap=X=>X.flatMap((x,i)=>i%2===0?[X[i+1],x]:[])
const vecAdd=(X,Y)=>X.map((x,i)=>add(x,Y[i]))
const dot=(X,Y)=>sum(...X.map((x,i)=>mul(x,Y[i])))
const Dsame=(X,Y)=>dot(X,Y),Dopp=(X,Y)=>dot(X,swap(Y))
const U=uArray(P),V=uArray(N),W=uArray(Mags),LR=L.flatMap((l,i)=>[l,R[i]])
const G=vars('g0 g1 g2 g3 g4 g5 g6 g7'),J=vars('j0 j1 j2 j3 j4 j5 j6 j7'),X=vars('x0 x1 x2 x3'),Y=vars('y0 y1 y2 y3')
const unsigned=uArray(X)
lemma('f4_unsigned_poly',[...as,...X],[],eq(F(unsigned),add(mul(normA,norm(...X)),twice(C(unsigned)))),'ring')
lemma('f4_vector_f_expand',[...G,...J],[],eq(F(vecAdd(G,J)),add(add(F(G),F(J)),twice(Dsame(G,J)))),'ring')
lemma('f4_vector_c_expand',[...G,...J],[],eq(C(vecAdd(G,J)),add(add(C(G),C(J)),Dopp(G,J))),'ring')
lemma('f4_domain_norm_expand',[...X,...Y],[],eq(norm(...vecAdd(X,Y)),add(add(norm(...X),norm(...Y)),twice(dot(X,Y)))),'ring')
lemma('f4_swap_f',[...G],[],eq(F(swap(G)),F(G)),'ring')
lemma('f4_swap_c',[...G],[],eq(C(swap(G)),C(G)),'ring')
lemma('f4_swap_dot',[...G,...J],[],eq(Dopp(G,swap(J)),Dsame(G,J)),'ring')
const linear=W.map((w,i)=>eq(w,add(U[i],V[i])))
const signedLinear=LR.map((w,i)=>eq(w,add(U[i],swap(V)[i])))
lemma('f4_w_linear',[...as,...P,...N],[],conj(...linear),pack(...linear.map(_=>'ring')))
lemma('f4_lr_linear',[...as,...P,...N],[],conj(...signedLinear),pack(...signedLinear.map(_=>'ring')))
// Use explicit congruence of a selected coordinate, not global rewrite of 0.
const liftVec=(f,X,Y)=>{
 const go=i=>{const u=v('coordinate'),step=congr(u,f([...Y.slice(0,i),u,...X.slice(i+1)]),X[i],Y[i],'hyp')
 return i===X.length-1?step:via(f([...Y.slice(0,i+1),...X.slice(i+1)]),step,go(i+1))}
 return go(0)
}
const fw=eq(F(W),add(add(F(U),F(V)),twice(Dsame(U,V))))
lemma('f4_w_f',[...as,...P,...N],[],fw,
unpack(linear,use('f4_w_linear',...as,...P,...N),via(F(vecAdd(U,V)),liftVec(F,W,vecAdd(U,V)),apply('f4_vector_f_expand',[...U,...V]))))
const cw=eq(C(W),add(add(C(U),C(V)),Dopp(U,V)))
lemma('f4_w_c',[...as,...P,...N],[],cw,
unpack(linear,use('f4_w_linear',...as,...P,...N),via(C(vecAdd(U,V)),liftVec(C,W,vecAdd(U,V)),apply('f4_vector_c_expand',[...U,...V]))))
const flr=eq(F(LR),add(add(F(U),F(V)),twice(Dopp(U,V))))
lemma('f4_lr_f',[...as,...P,...N],[],flr,
unpack(signedLinear,use('f4_lr_linear',...as,...P,...N),via(F(vecAdd(U,swap(V))),liftVec(F,LR,vecAdd(U,swap(V))),
add(add(F(U),F(swap(V))),twice(Dopp(U,V))),apply('f4_vector_f_expand',[...U,...swap(V)]),rw(F(swap(V)),F(V),apply('f4_swap_f',V),'rfl'))))
const clr=eq(C(LR),add(add(C(U),C(V)),Dsame(U,V)))
lemma('f4_lr_c',[...as,...P,...N],[],clr,
unpack(signedLinear,use('f4_lr_linear',...as,...P,...N),via(C(vecAdd(U,swap(V))),liftVec(C,LR,vecAdd(U,swap(V))),
add(add(C(U),C(swap(V))),Dopp(U,swap(V))),apply('f4_vector_c_expand',[...U,...swap(V)]),
rw(C(swap(V)),C(V),apply('f4_swap_c',V),'rfl'))))
const sumPN=dot(P,N),pnZero=P.reduceRight((w,x,i)=>rw(mul(x,N[i]),0,'hyp',w),'ring')
const nrEq=eq(normR,add(norm(...P),norm(...N)))
lemma('f4_normal_domain_sum',[...P,...N],normalPs,nrEq,
via(add(add(norm(...P),norm(...N)),twice(sumPN)),apply('f4_domain_norm_expand',[...P,...N]),rw(sumPN,0,pnZero)))
const [fp,fn,fw0,cu,cv,ds,do0,aa,np,nn,fr,cr,nr]=vars('fp fn fw cu cv ds do aa np nn fr cr nr')
const absEqP=eq(fp,add(mul(aa,np),twice(cu))),absEqN=eq(fn,add(mul(aa,nn),twice(cv)))
const absEqW=eq(fw0,add(mul(aa,add(np,nn)),twice(add(add(cu,cv),do0))))
const absFW=eq(fw0,add(add(fp,fn),twice(ds)))
const twoNZ=intro(mp(eq(0,2),ne(0,2,witness(1)),sym()))
lemma('f4_polar_abstract',[fp,fn,fw0,cu,cv,ds,do0,aa,np,nn],[absEqP,absEqN,absEqW,absFW],eq(ds,do0),
mulCancel(ds,do0,2,
via(twice(ds),'ring',twice(do0),mp(eq(add(add(fp,fn),twice(ds)),add(add(fp,fn),twice(do0))),use('add_left_cancel',twice(ds),twice(do0),add(fp,fn)),
via(fw0,sym(),add(mul(aa,add(np,nn)),twice(add(add(cu,cv),do0))),'hyp',
add(add(add(mul(aa,np),twice(cu)),add(mul(aa,nn),twice(cv))),twice(do0)),'ring',
rw(add(mul(aa,np),twice(cu)),fp,sym(),rw(add(mul(aa,nn),twice(cv)),fn,sym())))),'ring'),twoNZ))
const polyP=apply('f4_unsigned_poly',[...as,...P]),polyN=apply('f4_unsigned_poly',[...as,...N]),polyW=apply('f4_unsigned_poly',[...as,...Mags])
const polarW=via(add(mul(normA,normR),twice(C(W))),polyW,
rw(normR,add(norm(...P),norm(...N)),apply('f4_normal_domain_sum',[...P,...N]),rw(C(W),add(add(C(U),C(V)),Dopp(U,V)),apply('f4_w_c',[...as,...P,...N]))))
lemma('f4_normal_polar',[...as,...P,...N],normalPs,eq(Dsame(U,V),Dopp(U,V)),
apply('f4_polar_abstract',[F(U),F(V),F(W),C(U),C(V),Dsame(U,V),Dopp(U,V),normA,norm(...P),norm(...N)],[polyP,polyN,polarW,apply('f4_w_f',[...as,...P,...N])]))
lemma('f4_signed_poly_abstract',[fp,fn,cu,cv,ds,do0,aa,np,nn,fr,cr,nr],
[absEqP,absEqN,eq(fr,add(add(fp,fn),twice(do0))),eq(cr,add(add(cu,cv),ds)),eq(ds,do0),eq(nr,add(np,nn))],eq(fr,add(mul(aa,nr),twice(cr))),
via(add(add(fp,fn),twice(do0)),'hyp',add(add(add(mul(aa,np),twice(cu)),add(mul(aa,nn),twice(cv))),twice(do0)),
rw(fp,add(mul(aa,np),twice(cu)),'hyp',rw(fn,add(mul(aa,nn),twice(cv)),'hyp')),
add(mul(aa,add(np,nn)),twice(add(add(cu,cv),do0))),'ring',
rw(add(np,nn),nr,sym(),rw(do0,ds,sym(),rw(add(add(cu,cv),ds),cr,sym())))))
lemma('f4_signed_poly',[...as,...P,...N],normalPs,eq(F(LR),add(mul(normA,normR),twice(C(LR)))),
apply('f4_signed_poly_abstract',[F(U),F(V),C(U),C(V),Dsame(U,V),Dopp(U,V),normA,norm(...P),norm(...N),F(LR),C(LR),normR],
[polyP,polyN,apply('f4_lr_f',[...as,...P,...N]),apply('f4_lr_c',[...as,...P,...N]),apply('f4_normal_polar',[...as,...P,...N]),apply('f4_normal_domain_sum',[...P,...N])]))
// Move from formal split polynomial to absolute differences via generic atom rearrangements.
const [j0,j1,j2,j3,k0,k1,k2,k3]=vars('j0 j1 j2 j3 k0 k1 k2 k3')
const js=[j0,j1,j2,j3],ks=[k0,k1,k2,k3]
lemma('f4_rearrange_atoms',[...js,...ks],[],eq(add(sum(...ks),sum(...js)),sum(...js.map((x,i)=>add(x,ks[i])))),'ring')
lemma('f4_sum_twice',[...js],[],eq(sum(...js.map(twice)),twice(sum(...js))),'ring')
const crossAll=sum(...L.map((l,i)=>cross(l,R[i]))),gapTerms=zs.map((r,i)=>add(sq(r),cross(L[i],R[i]))),squareTerms=L.map((l,i)=>add(sq(l),sq(R[i])))
const gapRewrite=zs.reduceRight((p,r,i)=>rw(gapTerms[i],squareTerms[i],sym(apply('f4_center_gap_sq',[L[i],R[i],r])),p),'rfl')
const Prod=mul(normA,normR)
const crossEq=apply('f4_sum_twice',L.map((x,i)=>mul(x,R[i])))
lemma('f4_signed_quaternion_norm',[...as,...P.flatMap((p,i)=>[p,N[i]]),...zs],[...normalPs,...gapPs],eq(normZ,Prod),
mp(eq(add(crossAll,normZ),add(crossAll,Prod)),use('add_left_cancel',normZ,Prod,crossAll),
via(sum(...gapTerms),apply('f4_rearrange_atoms',[...zs.map(sq),...L.map((x,i)=>cross(x,R[i]))]),
sum(...squareTerms),gapRewrite,add(Prod,twice(C(LR))),apply('f4_signed_poly',[...as,...P,...N]),
add(Prod,crossAll),rw(twice(C(LR)),crossAll,sym(crossEq),'rfl'),sym(use('add_comm',crossAll,Prod)))))
const subTerms=(row,side)=>row.map(t=>mul(as[t[0]],t[2]===side?add(as[t[1]],N[t[1]]):N[t[1]]))
const termCong=(term,side)=>term[2]===side?apply('nat_mod_eq_mul_left',[m,P[term[1]],add(as[term[1]],N[term[1]]),as[term[0]]],[msym(m,add(as[term[1]],N[term[1]]),P[term[1]])]):use('nat_mod_eq_refl',m,sideTerm(term,side))
const sideCong=(row,side)=>row.reduce((o,t,i)=>{
 if(i===0)return termCong(t,side)
 const x=sum(...row.slice(0,i).map(t=>sideTerm(t,side))),y=sum(...subTerms(row.slice(0,i),side))
 return apply('nat_mod_eq_add',[m,x,y,sideTerm(t,side),subTerms([t],side)[0]],[o,termCong(t,side)])
},null)
const congrRow=i=>{
 const leftNew=sum(...subTerms(rows[i],1)),rightNew=sum(...subTerms(rows[i],-1))
 if(i===0)return mtrans(m,L[0],add(normA,R[0]),R[0],changeM(m,L[0],add(normA,R[0]),L[0],leftNew,sideCong(rows[0],1)),changeM(m,add(normA,R[0]),R[0],add(normA,R[0]),add(0,R[0]),apply('nat_mod_eq_add_right',[m,normA,0,R[0]])))
 return mtrans(m,L[i],rightNew,R[i],changeM(m,L[i],rightNew,L[i],leftNew,sideCong(rows[i],1)),msym(m,R[i],rightNew,sideCong(rows[i],-1)))
}
lemma('f4_quaternion_mod_zero',[m,...as,...P.flatMap((p,i)=>[p,N[i]])],[M(m,normA,0),...centerPs],conj(...L.map((l,i)=>M(m,l,R[i]))),pack(...L.map((l,i)=>congrRow(i))))
lemma('f4_gap_mod_dvd',[m,A,B,t],[M(m,A,B),D(A,B,t)],dvd(m,t),
cases(dvd(m,t),gEq(A,B,t),
apply('mod_eq_zero_dvd',[m,t],[msym(m,0,t,apply('nat_mod_eq_add_left_cancel_prime',[m,0,t,A],[changeM(m,add(A,0),add(A,t),A,B,'hyp','ring',sym())]))]),
apply('mod_eq_zero_dvd',[m,t],[msym(m,0,t,apply('nat_mod_eq_add_left_cancel_prime',[m,0,t,B],[changeM(m,add(B,0),add(B,t),B,A,msym(m,A,B),'ring',sym(mp(neg(gEq(A,B,t)),'hyp')))]))])))
const hNorm=eq(normA,mul(m,p)),rNorm=eq(normR,mul(m,r)),goal=exists([u],eq(u,0)) // unused
const qvs=vars('s0 s1 s2 s3'),normQ=norm(...qvs),qEq=eq(normQ,mul(r,p))
const allMod=conj(...L.map((l,i)=>M(m,l,R[i])))
const nonzeroM=neg(eq(m,0))
const modA=apply('dvd_mod_eq_zero_nat',[m,normA],[witness(p,sym())])
const factQs=(body)=>zs.reduceRight((o,z,i)=>{const mod=M(m,L[i],R[i]);return factor(m,z,qvs[i],o,apply('f4_gap_mod_dvd',[m,L[i],R[i],z]))},body)
const qScale=zs.reduceRight((o,z,i)=>rw(z,mul(m,qvs[i]),sym(),o),'ring')
const qProof=mulCancel(normQ,mul(r,p),sq(m),
via(normZ,sym(qScale),mul(normA,normR),apply('f4_signed_quaternion_norm',[...as,...P.flatMap((p,i)=>[p,N[i]]),...zs]),
mul(mul(m,p),mul(m,r)),rw(normA,mul(m,p),'hyp',rw(normR,mul(m,r),'hyp')),'ring'),
apply('product_nonzero',[m,m]))
const scaledGoal=exists(qvs,qEq)
lemma('f4_signed_quaternion_descend',[m,p,r,...as,...P.flatMap((p,i)=>[p,N[i]])],[nonzeroM,hNorm,rNorm,...normalPs,...centerPs],scaledGoal,
unpack(L.map((l,i)=>M(m,l,R[i])),apply('f4_quaternion_mod_zero',[m,...as,...P.flatMap((p,i)=>[p,N[i]])],[modA,...centerPs.map(_=>'hyp')]),
zs.reduceRight((o,z,i)=>obtain(z,D(L[i],R[i],z),use('distance_total',L[i],R[i]),o),factQs(witnesses(qvs,qProof)))))
const names=['f4_center_odd','f4_center_square','f4_center_zero_dvd','f4_signed_quaternion_descend']
lemma('scope_four_centered_descent',[],[],conj(...names.map(n=>{const e=entries.get(n);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(n=>use(n))))
const proof=request('scope_four_centered_descent'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
