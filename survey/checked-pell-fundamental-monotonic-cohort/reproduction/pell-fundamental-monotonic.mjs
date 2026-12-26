import {FF,norms} from './pell-fundamental.mjs'
import {Pos,Neg,Nonneg,GtOne,rawPell} from './pell-general-invariants.mjs'
import {PP,PPStep} from './pell-general-powers.mjs'
import {prodY} from './pell-general-product.mjs'
import {icode,ecode,flat,imag,inorm,ieq,ile,i0,i1,ineg,isq,imul,iadd,isub} from './eisenstein-core-helpers.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,entries,request,lower} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul,posPred} from '../tools/order.mjs'
import {pos} from '../tools/divisibility.mjs'
const D=icode(),A=ecode(),B=ecode(),C=ecode(),E=ecode(),F=ecode(),[X,Y]=A,[U,V]=B,[P,Q]=C,[xp,xn]=X,[yp,yn]=Y,[up,un]=U,[vp,vn]=V,[cp,cn]=P,[qp,qn]=Q
const [n,m,k,j,i]=vars('n m k j i')
const hn=[inorm(D),...norms(D,A),GtOne(X),Pos(Y)]
const Bnorm=conj(inorm(U),inorm(V),rawPell(D,U,V))
const Cnorm=conj(inorm(P),inorm(Q),rawPell(D,P,Q))
const xPos=apply('pell_general_gtone_pos',X)
const ppX=(n,B)=>invoke(flat(F),[PP(D,A,n,F)],Pos(F[0]),flat(B),['hyp'],spec(i,every(flat(F),imp(PP(D,A,i,F),Pos(F[0]))),n,apply('pp_power_x_positive',flat(D,A))))
const ppY=(n,B)=>invoke(flat(F),[PP(D,A,s(n),F)],Pos(F[1]),flat(B),['hyp'],spec(i,every(flat(F),imp(PP(D,A,s(i),F),Pos(F[1]))),n,apply('pp_power_y_positive',flat(D,A))))
const ppNorm=(n,B)=>invoke(flat(F),[PP(D,A,n,F)],conj(...norms(D,F)),flat(B),['hyp'],spec(i,every(flat(F),imp(PP(D,A,i,F),conj(...norms(D,F)))),n,apply('pp_power_invariant',flat(D,A))))
const coords=(L,R)=>flat(L).map((x,i)=>eq(x,flat(R)[i]))
const sid=[i1,i0]
const ppZero=apply('pp_pair_zero',flat(D,A,B),[change(t=>PP(D,A,t,B),n,0,'hyp','hyp')])
const at0=unpack(coords(sid,B),ppZero,convert(vn,vp,0,0,zero(0),sym(),'hyp'))
const atPos=obtain(k,eq(n,s(k)),posPred(n,pos(n)),have(PP(D,A,s(k),B),change(t=>PP(D,A,t,B),n,s(k),'hyp','hyp'),weaken(vn,vp,ppY(k,B))))
lemma('pf_power_y_nonnegative',flat(D,A,n,B),[...hn,PP(D,A,n,B)],Nonneg(V),have(Pos(X),xPos,cases(Nonneg(V),eq(n,0),at0,atPos)))
const raw=prodY(U,V,X,Y)
const step=apply('pp_pair_succ',flat(D,A,n,B,C))
const sourceParts=[inorm(P),ieq([add(mul(up,xp),mul(un,xn)),add(mul(up,xn),mul(un,xp))],P)] // use actual PPStep x terms by import below
import {prodX} from './pell-general-product.mjs'
const parts=[inorm(P),ieq(prodX(D,U,V,X,Y),P),inorm(Q),ieq(raw,Q)]
const canon=(Z,body)=>have(eq(Z[1],0),apply('pell_general_pos_canon',Z),body)
const yCanon=have(eq(vn,0),apply('pell_general_nonneg_canon',V),null)
const ysum=add(mul(up,yp),mul(vp,xp))
const canonRw=rw(yn,0,'hyp',rw(un,0,'hyp',rw(xn,0,'hyp',rw(vn,0,'hyp','ring'))))
const ySumLt=leLt(vp,mul(vp,xp),ysum,
 convert(vp,mul(vp,xp),mul(vp,1),mul(vp,xp),times(vp,vp,1,xp,refl(vp),'hyp')),
 convert(s(mul(vp,xp)),ysum,s(add(0,mul(vp,xp))),add(mul(up,yp),mul(vp,xp)),plusLt(0,mul(up,yp),mul(vp,xp),mul(vp,xp),posMul(up,yp,'hyp','hyp'),refl(mul(vp,xp)))))
const sumEq=via(raw[0],canonRw,add(raw[0],qn),rw(qn,0,'hyp','ring'),add(raw[1],qp),'hyp',canonRw)
const finalY=convert(s(imag(V)),imag(Q),s(vp),qp,ltLe(vp,ysum,qp,'hyp',fromEq(ysum,qp)),rw(vn,0,'hyp','ring'),rw(qn,0,'hyp','ring'))
const chain=[
 [eq(xn,0),apply('pell_general_pos_canon',X)],
 [eq(yn,0),apply('pell_general_pos_canon',Y)],
 [eq(un,0),apply('pell_general_pos_canon',U)],
 [eq(vn,0),apply('pell_general_nonneg_canon',V)],
 [eq(qn,0),apply('pell_general_pos_canon',Q)],
 [lt(0,up),leLt(0,un,up,zero(un),'hyp')],
 [lt(0,yp),leLt(0,yn,yp,zero(yn),'hyp')],
 [lt(1,xp),convert(s(1),xp,s(add(1,xn)),xp,'hyp',rw(xn,0,'hyp','ring'),'rfl')],
 [le(1,xp),weaken(1,xp)],
 [lt(vp,ysum),ySumLt],
 [eq(ysum,qp),sumEq]]
const yBound=chain.reduceRight((body,[f,p])=>have(f,p,body),finalY)
lemma('pf_power_y_succ_strict',flat(D,A,n,B,C),[...hn,PP(D,A,n,B),PP(D,A,s(n),C)],lt(imag(V),imag(Q)),
 have(Pos(X),xPos,have(Pos(U),ppX(n,B),have(Pos(Q),ppY(n,C),have(Nonneg(V),apply('pf_power_y_nonnegative',flat(D,A,n,B)),
 unpack(norms(D,B),ppNorm(n,B),unpack(parts,step,yBound)))))))
const property=m=>{const S=ecode(),T=ecode(),j=v('smaller');return every([j,...flat(S,T)],impl(lt(j,m),PP(D,A,j,S),PP(D,A,m,T),lt(imag(S[1]),imag(T[1]))))}
const base=gens([j,...flat(B,C)],intros(3,absurd(conflict(j,0,'hyp',zero(j)))))
const G=ecode()
const smaller=have(lt(j,m),strict(j,m,unsucc(j,m)),obtainAll(flat(E),PP(D,A,m,E),use('pp_pair_total',...flat(D,A),m),
 ltLe(imag(V),imag(E[1]),imag(Q),
  invoke([i,...flat(F),...flat(G)],[lt(i,m),PP(D,A,i,F),PP(D,A,m,G)],lt(imag(F[1]),imag(G[1])),[j,...flat(B,E)]),
  weaken(imag(E[1]),imag(Q),apply('pf_power_y_succ_strict',flat(D,A,m,E,C))))))
const equalJ=apply('pf_power_y_succ_strict',flat(D,A,m,B,C),[...hn.map(()=> 'hyp'),change(t=>PP(D,A,t,B),j,m,'hyp','hyp'),'hyp'])
const succCase=gens([j,...flat(B,C)],intros(3,cases(lt(imag(V),imag(Q)),eq(j,m),equalJ,smaller)))
lemma('pf_power_y_strict',flat(D,A),hn,all(m,property(m)),induct(m,base,succCase))
