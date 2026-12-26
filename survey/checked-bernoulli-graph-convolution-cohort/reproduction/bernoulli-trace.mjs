import {Coeff} from './bernoulli-coeff.mjs'
import {Term,Sum} from './bernoulli-fold.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,succLe,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {entry} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {sum,summation,uniqueSum,peel} from '../tools/sums.mjs'
import {appendCode,prefix,copyEntry} from '../tools/append.mjs'
import {readBack} from '../tools/tabulate.mjs'
import {factorial as F} from '../tools/graphs.mjs'
import {readFact,sameFact} from '../tools/recursion.mjs'
import {inorm,ieq,normalizeI,iNormEq} from './eisenstein-core-helpers.mjs'
const [a,b,c,d,A,B,C,D,n,i,j,l,p,q,P,Q,f,u,w,g,vv,h,x,y,X,Y]=vars('pCode pStride nCode nStride newPCode newPStride newNCode newNStride n i j length p q P Q fact sumP sumN fact2 sumP2 sumN2 x y X Y')
const bal=(p,q,f,u,w)=>eq(add(p,u),add(q,add(f,w)))
const rparts=(a,b,c,d,n,p,q,f,u,w)=>[F(s(n),f),Sum(a,b,n,n,u),Sum(c,d,n,n,w),bal(p,q,f,u,w)]
export const Row=(a,b,c,d,n,p,q)=>{const [f,u,w]=vars('fact sumP sumN');return and(inorm([p,q]),exists([f,u,w],conj(...rparts(a,b,c,d,n,p,q,f,u,w))))}
const R0=[add(f,w),u],R1=[p,q]
const normEq=iNormEq(R0,R1)
const balProof=via(ieq(R0,R1)[2],'ring',ieq(R0,R1)[1],sym(),'ring')
lemma('bernoulli_row_total',[a,b,c,d,n],[],exists([p,q],Row(a,b,c,d,n,p,q)),
 readFact(s(n),f,obtain(u,Sum(a,b,n,n,u),use('bernoulli_fold_total',a,b,n,n),
 obtain(w,Sum(c,d,n,n,w),use('bernoulli_fold_total',c,d,n,n),
 normalizeI(R0,R1,unpack([inorm(R1),ieq(R0,R1)],'hyp',witnesses([p,q],both('hyp',witnesses([f,u,w],pack('hyp','hyp','hyp',balProof))))))))))
const rn1=rparts(a,b,c,d,n,p,q,f,u,w),rn2=rparts(a,b,c,d,n,P,Q,g,vv,h)
const dF=sameFact(s(n),f,g)
const dU=uniqueSum('bernoulli_fold',[a,b,n],(i,z)=>Term(a,b,n,i,z),n,u,vv)
const dW=uniqueSum('bernoulli_fold',[c,d,n],(i,z)=>Term(c,d,n,i,z),n,w,h)
const eq1=via(bal(p,q,f,u,w)[2],'ring',bal(p,q,f,u,w)[1],sym(),'ring')
const eq2=via(bal(P,Q,g,vv,h)[2],rw(f,g,'hyp',rw(w,h,'hyp','ring')),bal(P,Q,g,vv,h)[2],'ring',bal(P,Q,g,vv,h)[1],sym(),rw(u,vv,'hyp','ring'))
const pairUnique=apply('signed_normalize_graph_functional',[...R0,p,q,P,Q],['hyp','hyp',eq1,eq2])
const rowUnique=have(eq(f,g),dF,have(eq(u,vv),dU,have(eq(w,h),dW,pairUnique)))
lemma('bernoulli_row_unique',[a,b,c,d,n,p,q,P,Q],[Row(a,b,c,d,n,p,q),Row(a,b,c,d,n,P,Q)],and(eq(p,P),eq(q,Q)),
 unpack([inorm([p,q]),exists([f,u,w],conj(...rn1))],'hyp',unpack([inorm([P,Q]),exists([g,vv,h],conj(...rn2))],'hyp',
 obtainAll([f,u,w],conj(...rn1),'hyp',unpack(rn1,'hyp',obtainAll([g,vv,h],conj(...rn2),'hyp',unpack(rn2,'hyp',rowUnique)))))))
const pf=prefix(a,b,A,B,l),nf=prefix(c,d,C,D,l)
const oldParts=rparts(a,b,c,d,n,p,q,f,u,w),newParts=rparts(A,B,C,D,n,p,q,f,u,w)
const oldRow=Row(a,b,c,d,n,p,q),newRow=Row(A,B,C,D,n,p,q)
const transfer=(from,to,back)=>unpack([inorm([p,q]),exists([f,u,w],conj(...from))],'hyp',obtainAll([f,u,w],conj(...from),'hyp',unpack(from,'hyp',
 both('hyp',witnesses([f,u,w],pack('hyp',
 apply('bernoulli_sum_prefix_'+(back?'back':'forward'),[a,b,A,B,n,l,n,u]),
 apply('bernoulli_sum_prefix_'+(back?'back':'forward'),[c,d,C,D,n,l,n,w]),'hyp'))))))
lemma('bernoulli_row_prefix_forward',[a,b,c,d,A,B,C,D,l,n,p,q],[pf,nf,le(n,l),oldRow],newRow,transfer(oldParts,newParts,false))
lemma('bernoulli_row_prefix_back',[a,b,c,d,A,B,C,D,l,n,p,q],[pf,nf,le(n,l),newRow],oldRow,transfer(newParts,oldParts,true))
export const Valid=(a,b,c,d,n)=>{const [i,p,q]=vars('i p q');return every([i,p,q],impl(lt(i,n),entry(a,b,i,p),entry(c,d,i,q),Row(a,b,c,d,i,p,q)))}
export const Bern=(n,p,q)=>{const [a,b,c,d]=vars('pCode pStride nCode nStride');return exists([a,b,c,d],conj(Valid(a,b,c,d,s(n)),entry(a,b,n,p),entry(c,d,n,q)))}
const at=(a,b,c,d,l,i,p,q,pr,ep,en)=>{const [j,x,y]=vars('index p q');return invoke([j,x,y],[lt(j,l),entry(a,b,j,x),entry(c,d,j,y)],Row(a,b,c,d,j,x,y),[i,p,q],[pr,ep,en])}
const resultLen=n=>exists([a,b,c,d],Valid(a,b,c,d,n))
const earlier=have(lt(i,n),strict(i,n,unsucc(i,n,'hyp'),'hyp'),apply('bernoulli_row_prefix_forward',[a,b,c,d,A,B,C,D,n,i,x,y],['hyp','hyp',weaken(i,n,'hyp'),
 at(a,b,c,d,n,i,x,y,'hyp',readBack(a,b,A,B,n,i,x),readBack(c,d,C,D,n,i,y))]))
const lastOld=apply('bernoulli_row_prefix_forward',[a,b,c,d,A,B,C,D,n,n,p,q],['hyp','hyp',refl(n),'hyp'])
const last=have(eq(p,x),sameEntry(A,B,n,p,x,'hyp',change(t=>entry(A,B,t,x),i,n,'hyp','hyp')),
 have(eq(q,y),sameEntry(C,D,n,q,y,'hyp',change(t=>entry(C,D,t,y),i,n,'hyp','hyp')),
 change(t=>Row(A,B,C,D,t,x,y),n,i,sym(),
 change(t=>Row(A,B,C,D,n,x,t),q,y,'hyp',change(t=>Row(A,B,C,D,n,t,q),p,x,'hyp',lastOld)))))
const nextValid=gens([i,x,y],intros(3,cases(Row(A,B,C,D,i,x,y),eq(i,n),last,earlier)))
const traceStep=obtainAll([a,b,c,d],Valid(a,b,c,d,n),'hyp',
 obtainAll([p,q],Row(a,b,c,d,n,p,q),apply('bernoulli_row_total',[a,b,c,d,n]),
 appendCode(a,b,n,p,A,B,appendCode(c,d,n,q,C,D,witnesses([A,B,C,D],nextValid)))))
const traceBase=witnesses([0,0,0,0],gens([i,x,y],intros(3,absurd(conflict(i,0,'hyp',zero(i))))))
lemma('bernoulli_trace_total',[],[],all(n,resultLen(n)),induct(n,traceBase,traceStep))
lemma('bernoulli_scaled_total',[n],[],exists([p,q],Bern(n,p,q)),
 obtainAll([a,b,c,d],Valid(a,b,c,d,s(n)),spec(j,resultLen(j),s(n),use('bernoulli_trace_total')),
 obtain(p,entry(a,b,n,p),readEntry(a,b,n),obtain(q,entry(c,d,n,q),readEntry(c,d,n),witnesses([p,q,a,b,c,d],pack('hyp','hyp','hyp'))))))
import {strongInduction} from '../tools/prime-divisors.mjs'
const [m,ii,jj,z,zp,zn,Zp,Zn]=vars('otherLength ii jj z zp zn Zp Zn')
const agreeAt=i=>{const [p,q,P,Q]=vars('p q P Q');return every([p,q,P,Q],impl(lt(i,n),lt(i,m),entry(a,b,i,p),entry(c,d,i,q),entry(A,B,i,P),entry(C,D,i,Q),and(eq(p,P),eq(q,Q))))}
const agreeStep=(i,ih)=>{
 const past=(j,p,q,P,Q)=>invoke([zp,zn,Zp,Zn],[lt(j,n),lt(j,m),entry(a,b,j,zp),entry(c,d,j,zn),entry(A,B,j,Zp),entry(C,D,j,Zn)],and(eq(zp,Zp),eq(zn,Zn)),[p,q,P,Q],[
   ltLe(j,i,n,'hyp',weaken(i,n,'hyp')),ltLe(j,i,m,'hyp',weaken(i,m,'hyp')),'hyp','hyp','hyp','hyp'],ih(j,'hyp'))
 const pCopy=gens([j,x],intros(2,obtain(y,entry(c,d,j,y),readEntry(c,d,j),
  obtain(X,entry(A,B,j,X),readEntry(A,B,j),obtain(Y,entry(C,D,j,Y),readEntry(C,D,j),
  change(t=>entry(A,B,j,t),X,x,sym(left(eq(y,Y),past(j,x,y,X,Y))),'hyp'))))))
 const qCopy=gens([j,y],intros(2,obtain(x,entry(a,b,j,x),readEntry(a,b,j),
  obtain(X,entry(A,B,j,X),readEntry(A,B,j),obtain(Y,entry(C,D,j,Y),readEntry(C,D,j),
  change(t=>entry(C,D,j,t),Y,y,sym(right(eq(x,X),past(j,x,y,X,Y))),'hyp'))))))
 const row1=at(a,b,c,d,n,i,p,q,'hyp','hyp','hyp'),row2=at(A,B,C,D,m,i,P,Q,'hyp','hyp','hyp')
 return gens([p,q,P,Q],intros(6,have(prefix(a,b,A,B,i),pCopy,have(prefix(c,d,C,D,i),qCopy,
 have(Row(a,b,c,d,i,p,q),row1,have(Row(A,B,C,D,i,P,Q),row2,
 have(Row(A,B,C,D,i,p,q),apply('bernoulli_row_prefix_forward',[a,b,c,d,A,B,C,D,i,i,p,q],['hyp','hyp',refl(i),'hyp']),apply('bernoulli_row_unique',[A,B,C,D,i,p,q,P,Q]))))))))
}
lemma('bernoulli_trace_agree',[a,b,c,d,A,B,C,D,n,m],[Valid(a,b,c,d,n),Valid(A,B,C,D,m)],all(i,agreeAt(i)),strongInduction(agreeAt,agreeStep))
const Bparts=(a,b,c,d,n,p,q)=>[Valid(a,b,c,d,s(n)),entry(a,b,n,p),entry(c,d,n,q)]
const bothBern=invoke([zp,zn,Zp,Zn],[lt(n,s(n)),lt(n,s(n)),entry(a,b,n,zp),entry(c,d,n,zn),entry(A,B,n,Zp),entry(C,D,n,Zn)],and(eq(zp,Zp),eq(zn,Zn)),[p,q,P,Q],[refl(s(n)),refl(s(n)),'hyp','hyp','hyp','hyp'],
 spec(i,every([zp,zn,Zp,Zn],impl(lt(i,s(n)),lt(i,s(n)),entry(a,b,i,zp),entry(c,d,i,zn),entry(A,B,i,Zp),entry(C,D,i,Zn),and(eq(zp,Zp),eq(zn,Zn)))),n,
 apply('bernoulli_trace_agree',[a,b,c,d,A,B,C,D,s(n),s(n)])))
lemma('bernoulli_scaled_unique',[n,p,q,P,Q],[Bern(n,p,q),Bern(n,P,Q)],and(eq(p,P),eq(q,Q)),
 obtainAll([a,b,c,d],conj(...Bparts(a,b,c,d,n,p,q)),'hyp',unpack(Bparts(a,b,c,d,n,p,q),'hyp',
 obtainAll([A,B,C,D],conj(...Bparts(A,B,C,D,n,P,Q)),'hyp',unpack(Bparts(A,B,C,D,n,P,Q),'hyp',bothBern)))))
const restrict=gens([j,x,y],intros(3,at(a,b,c,d,s(n),j,x,y,ltLe(j,s(i),s(n),'hyp',succLe(i,n,'hyp')),'hyp','hyp')))
lemma('bernoulli_trace_restrict',[a,b,c,d,n,i],[Valid(a,b,c,d,s(n)),le(i,n)],Valid(a,b,c,d,s(i)),restrict)
lemma('bernoulli_trace_cell',[a,b,c,d,n,i,p,q],[Valid(a,b,c,d,s(n)),le(i,n),entry(a,b,i,p),entry(c,d,i,q)],Bern(i,p,q),
 witnesses([a,b,c,d],pack(apply('bernoulli_trace_restrict',[a,b,c,d,n,i]),'hyp','hyp')))
