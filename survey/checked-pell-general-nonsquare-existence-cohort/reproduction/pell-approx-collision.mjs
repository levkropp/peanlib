import './pell-approx-label.mjs'
import {B,NN,C,K} from './pell-approx-interval.mjs'
import {label,pow4,Knorm} from './pell-approx-label.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {sq} from '../tools/sqrt.mjs'
import {inorm,ieq} from './eisenstein-core-helpers.mjs'
import {division as D,modEq as M} from '../tools/graphs.mjs'
import {entry,either} from '../tools/sequence.mjs'
import {mapsInto} from '../tools/finite.mjs'
import {valid,readValid,tabulated,tabulate} from '../tools/tabulate.mjs'
const [d,i,j,b,c,x,y,p,n,r,t,q,w,h,z,k,T,a,e,f,X,Y,P,N,R,S,Q,W,code,stride,ii,jj,bb,cc]=vars('d i j b c x y normpositive normnegative rx ry qx qy label z k bound a e f X Y P N R S Q W code stride ii jj bb cc')
const ns=d=>{const k=v('root');return all(k,neg(eq(d,sq(k))))}
const m=add(p,n)
const len=d=>s(pow4(C(d)))
const fields=(d,i,h,b,c,x,y,p,n,r,t,q,w)=>[
 B(d,i,b),B(d,s(i),c),lt(b,y),le(y,c),le(x,mul(d,y)),Knorm(d,x,y,p,n),
 D(x,add(p,n),q,r),D(y,add(p,n),w,t),lt(p,C(d)),lt(n,C(d)),lt(r,C(d)),lt(t,C(d)),eq(h,label(d,p,n,r,t))]
const names=[b,c,x,y,p,n,r,t,q,w]
const rec=(i,h)=>{const [b,c,x,y,p,n,r,t,q,w]=vars('blo bhi ax ay normpos normneg rx ry qx qy');return exists([b,c,x,y,p,n,r,t,q,w],conj(...fields(d,i,h,b,c,x,y,p,n,r,t,q,w)))}
const pBound=leLt(p,m,C(d),witness(n,'rfl'),'hyp')
const nBound=leLt(n,m,C(d),witness(p,'ring'),'hyp')
const rBound=ltLe(r,m,C(d),'hyp',weaken(m,C(d)))
const tBound=ltLe(t,m,C(d),'hyp',weaken(m,C(d)))
const yBound=trans(y,NN(d,b),c,'hyp',convert(NN(d,b),c,NN(d,b),mul(sq(b),b),apply('pell_interval_next_bound',[d,b]),'rfl',sym()))
const Aparts=[lt(b,y),le(y,NN(d,b)),le(x,mul(d,y)),lt(sq(x),add(mul(d,sq(y)),C(d))),lt(mul(d,sq(y)),add(sq(x),C(d))),neg(eq(sq(x),mul(d,sq(y))))]
const normparts=[inorm([p,n]),ieq([sq(x),mul(d,sq(y))],[p,n]),lt(0,m),lt(m,C(d))]
const recProof=obtain(b,B(d,i,b),apply('pell_interval_total',[d,i]),
 obtain(c,B(d,s(i),c),apply('pell_interval_total',[d,s(i)]),
 have(le(K(d),b),apply('pell_interval_base_bound',[d,i,b]),
 have(eq(c,mul(sq(b),b)),apply('pell_interval_cube',[d,i,b,c]),
 obtainAll([x,y],conj(...Aparts),apply('pell_unbounded_bounded_norm',[d,b]),unpack(Aparts,'hyp',
 have(le(y,c),yBound,
 obtainAll([p,n],Knorm(d,x,y,p,n),apply('pell_approx_norm_code',[d,x,y]),unpack(normparts,'hyp',
 obtainAll([q,r],D(x,m,q,r),apply('division_total',[x,m]),unpack(D(x,m,q,r).slice(1),'hyp',
 obtainAll([w,t],D(y,m,w,t),apply('division_total',[y,m]),unpack(D(y,m,w,t).slice(1),'hyp',
 witnesses([label(d,p,n,r,t),...names],pack('hyp','hyp','hyp','hyp','hyp',pack(...normparts.map(()=> 'hyp')),both('hyp','hyp'),both('hyp','hyp'),pBound,nBound,rBound,tBound,'rfl')))))))))))))))
lemma('pell_interval_record_total',[d,i],[lt(0,d),ns(d)],ex(h,rec(i,h)),recProof)
const fs=fields(d,i,h,...names)
lemma('pell_interval_record_label_bound',[d,i,h],[rec(i,h)],lt(h,pow4(C(d))),
 obtainAll(names,conj(...fs),'hyp',unpack(fs,'hyp',change(u=>lt(u,pow4(C(d))),label(d,p,n,r,t),h,sym(),apply('pell_label_bound',[d,p,n,r,t])))))
tabulate('pell_approx_record_table',[d],rec)
const val=valid(rec,code,stride,len(d))
const dupFields=[lt(i,j),lt(j,len(d)),entry(code,stride,i,h),entry(code,stride,j,h)]
const map=gens([i,h],intros(2,apply('pell_interval_record_label_bound',[d,i,h],[readValid(rec,code,stride,len(d),i,h)])))
const duplicate=have(mapsInto(code,stride,len(d),pow4(C(d))),map,apply('pell_finite_duplicate',[code,stride,len(d),pow4(C(d))],['hyp',refl(len(d))]))
const rec1=readValid(rec,code,stride,len(d),i,h,ltLe(i,j,len(d),'hyp',weaken(j,len(d),'hyp')), 'hyp')
const rec2=readValid(rec,code,stride,len(d),j,h)
lemma('pell_interval_collision',[d],[lt(0,d),ns(d)],exists([i,j,h],conj(lt(i,j),lt(j,len(d)),rec(i,h),rec(j,h))),
 obtainAll([code,stride],val,tabulated('pell_approx_record_table',[d],rec,len(d),gen(i,intro(apply('pell_interval_record_total',[d,i])))),
 obtainAll([i,j,h],conj(...dupFields),duplicate,unpack(dupFields,'hyp',witnesses([i,j,h],pack('hyp','hyp',rec1,rec2))))))
export {rec,len,ns,fields}
lemma('pell_interval_mono',[d,i,j,b,c],[le(i,j),B(d,i,b),B(d,j,c)],le(b,c),
 cases(le(b,c),eq(i,j),fromEq(b,c,apply('pell_interval_unique',[d,j,b,c],[change(u=>B(d,u,b),i,j,'hyp','hyp'),'hyp'])),
 weaken(b,c,apply('pell_interval_strict',[d,i,j,b,c],[strict(i,j,'hyp','hyp'),'hyp','hyp']))))
const names2=[bb,cc,X,Y,P,N,R,S,Q,W],fs2=fields(d,j,h,...names2)
const pr=eq(label(d,p,n,r,t),label(d,P,N,R,S))
const pEq=[eq(p,P),eq(n,N),eq(r,R),eq(t,S)]
const yY=leLt(y,bb,Y,trans(y,c,bb,'hyp',apply('pell_interval_mono',[d,s(i),j,c,bb])), 'hyp')
const yB=trans(y,c,T,'hyp',apply('pell_interval_mono',[d,s(i),len(d),c,T],[trans(s(i),j,len(d),'hyp',weaken(j,len(d),'hyp')),'hyp','hyp']))
const YB=trans(Y,cc,T,'hyp',apply('pell_interval_mono',[d,s(j),len(d),cc,T]))
const joint=conj(lt(y,Y),le(y,T),le(Y,T),le(x,mul(d,y)),le(X,mul(d,Y)),Knorm(d,x,y,p,n),Knorm(d,X,Y,p,n),D(x,m,q,r),D(y,m,w,t),D(X,m,Q,r),D(Y,m,W,t))
const matchVal=unpack(pEq,apply('pell_label_inj',[d,p,n,r,t,P,N,R,S]),witnesses([x,y,X,Y,p,n,r,t,q,w,Q,W],pack(yY,yB,YB,'hyp','hyp','hyp',
 change(u=>Knorm(d,X,Y,p,u),N,n,sym(),change(u=>Knorm(d,X,Y,u,N),P,p,sym(),'hyp')),
 'hyp','hyp',change(u=>D(X,m,Q,u),R,r,sym(),change(u=>D(X,add(p,u),Q,R),N,n,sym(),change(u=>D(X,add(u,N),Q,R),P,p,sym(),'hyp'))),
 change(u=>D(Y,m,W,u),S,t,sym(),change(u=>D(Y,add(p,u),W,S),N,n,sym(),change(u=>D(Y,add(u,N),W,S),P,p,sym(),'hyp'))))))
const collapse=obtainAll(names,conj(...fs),'hyp',unpack(fs,'hyp',
 obtainAll(names2,conj(...fs2),'hyp',unpack(fs2,'hyp',
 have(pr,via(h,sym(),'hyp'),matchVal)))))
lemma('pell_approx_same_norm_residue',[d,T],[lt(0,d),ns(d),B(d,len(d),T)],exists([x,y,X,Y,p,n,r,t,q,w,Q,W],joint),
 obtainAll([i,j,h],conj(lt(i,j),lt(j,len(d)),rec(i,h),rec(j,h)),apply('pell_interval_collision',[d]),
 unpack([lt(i,j),lt(j,len(d)),rec(i,h),rec(j,h)],'hyp',collapse)))
export {joint}
