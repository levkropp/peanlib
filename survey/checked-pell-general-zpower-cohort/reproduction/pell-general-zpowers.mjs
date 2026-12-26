import {PP} from './pell-general-powers.mjs'
import {Pos,Neg,rawPell} from './pell-general-invariants.mjs'
import {icode,ecode,flat,inorm,ieq,i0,i1,ineg} from './eisenstein-core-helpers.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,mp,pack,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,entries,request,lower} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,conflict,strict,ne,ltLe,leLt,weaken,convert,change,notLe,posSucc,posPred} from '../tools/order.mjs'
import {pos} from '../tools/divisibility.mjs'
const D=icode(),A=ecode(),E=icode(),B=ecode(),C=ecode(),F=ecode()
const [ep,en]=E,[k,i]=vars('k index')
const coordEq=(A,B)=>flat(A).map((x,i)=>eq(x,flat(B)[i]))
const stateEq=(A,B)=>conj(...coordEq(A,B))
const negState=B=>[B[0],ineg(B[1])]
const zpos=(D,A,E,C)=>imp(eq(E[1],0),PP(D,A,E[0],C))
const zneg=(D,A,E,C)=>{const B=ecode();return impl(eq(E[0],0),lt(0,E[1]),every(flat(B),imp(PP(D,A,E[1],B),stateEq(C,negState(B)))))}
export const ZP=(D,A,E,C)=>and(zpos(D,A,E,C),zneg(D,A,E,C))
const norms=[inorm(D),inorm(A[0]),inorm(A[1]),rawPell(D,A[0],A[1])]
const common=[...norms,inorm(E),ZP(D,A,E,C),Pos(A[0])]
const ys=[...common,Pos(A[1])]
const normalZero=apply('signed_nonzero_negative_forces_zero_positive',[ep,en])
const zp=mp(eq(en,0),left(zneg(D,A,E,C)))
const zn=invoke(flat(F),[PP(D,A,en,F)],stateEq(C,negState(F)),flat(B),['hyp'],
  mp(lt(0,en),mp(eq(ep,0),right(zpos(D,A,E,C)))))
const natX=(n,B,p='hyp')=>invoke(flat(F),[PP(D,A,n,F)],Pos(F[0]),flat(B),[p],
  spec(i,every(flat(F),imp(PP(D,A,i,F),Pos(F[0]))),n,apply('pp_power_x_positive',flat(D,A))))
const natY=(n,B,p='hyp')=>invoke(flat(F),[PP(D,A,s(n),F)],Pos(F[1]),flat(B),[p],
  spec(i,every(flat(F),imp(PP(D,A,s(i),F),Pos(F[1]))),n,apply('pp_power_y_positive',flat(D,A))))
const tot=(n,B,body)=>obtainAll(flat(B),PP(D,A,n,B),use('pp_pair_total',...flat(D,A),n),body)
const transport=(P,B,C,h)=>change(t=>P([t,C[1]]),B[0],C[0],sym(),change(t=>P([B[0],t]),B[1],C[1],sym(),h))
const xNeg=have(eq(ep,0),normalZero,have(lt(0,en),pos(en),tot(en,B,
  unpack(coordEq(C,negState(B)),zn,transport(Pos,B[0],C[0],natX(en,B))))))
lemma('zp_x_pos',flat(D,A,E,C),common,Pos(C[0]),cases(Pos(C[0]),eq(en,0),natX(ep,C,zp),xNeg))
const yPositive=have(eq(en,0),apply('pell_general_pos_canon',E),have(lt(0,ep),leLt(0,en,ep,zero(en),'hyp'),
  obtain(k,eq(ep,s(k)),posPred(ep),natY(k,C,change(t=>PP(D,A,t,C),ep,s(k),'hyp',zp)))))
lemma('zp_y_pos',flat(D,A,E,C),[...ys,Pos(E)],Pos(C[1]),yPositive)
const yNegative=have(eq(ep,0),apply('pell_general_neg_canon',E),have(lt(0,en),leLt(0,ep,en,zero(ep),'hyp'),
  obtain(k,eq(en,s(k)),posPred(en),tot(en,B,
    unpack(coordEq(C,negState(B)),zn,transport(Neg,ineg(B[1]),C[1],
      natY(k,B,change(t=>PP(D,A,t,B),en,s(k),'hyp','hyp'))))))))
lemma('zp_y_neg',flat(D,A,E,C),[...ys,Neg(E)],Neg(C[1]),yNegative)
const epEn=via(add(ep,0),'ring',add(en,0),'hyp','ring')
const epZero=via(en,epEn,'hyp')
const zeroBad=have(eq(ep,0),normalZero,have(eq(en,0),via(ep,sym(epEn),'hyp'),absurd(mp(eq(en,0),'hyp','hyp'))))
const enZero=cases(eq(en,0),eq(en,0),'hyp',zeroBad)
const C0=change(t=>PP(D,A,t,C),ep,0,epZero,zp)
const id=[i1,i0]
const yZero=have(eq(ep,en),epEn,have(eq(en,0),enZero,
  unpack(coordEq(id,C),apply('pp_pair_zero',flat(D,A,C),[C0]),rw(C[1][0],0,sym(),rw(C[1][1],0,sym(),'ring')))))
lemma('zp_y_zero',flat(D,A,E,C),[...ys,ieq(E,i0)],ieq(C[1],i0),yZero)
export const znames=['zp_x_pos','zp_y_pos','zp_y_neg','zp_y_zero']
lemma('scope_pell_zpower',[],[],conj(...znames.map(k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...znames.map(k=>use(k))))
