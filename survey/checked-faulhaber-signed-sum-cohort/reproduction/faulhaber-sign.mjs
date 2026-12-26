import {UTerm,USum,Uniform,UniformConv,Base} from './faulhaber-uniform.mjs'
import {Valid} from './bernoulli-trace.mjs'
import {ATerm,ASum} from './faulhaber-transform.mjs'
import './faulhaber-inversion.mjs'
import {AltTerm} from './faulhaber-alternating.mjs'
import {linearSumLaw} from './faulhaber-fold-laws.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,succLe,posSucc} from '../tools/order.mjs'
import {choose as C,even as E,factorial as F} from '../tools/graphs.mjs'
import {entry} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {readChoose} from '../tools/pascal.mjs'
import {sameChoose,firstChoose} from '../tools/choose.mjs'
import {sum,summation,peel,uniqueSum} from '../tools/sums.mjs'
import {tabulate,tabulated,valid,readValid} from '../tools/tabulate.mjs'
const [A,B,Cc,D,SA,SB,SC,SD,m,r,i,z,t,u,w,x,y,p,q,h,c,d,X,Y,U,V,W,Z,Fm,ap,an,bp,bn,k,l,a,b]=vars('A B C D SA SB SC SD m r i z t u w x y p q h c d X Y U V W Z Fm ap an bp bn k l a b')
export const SwapTerm=(A,B,Cc,D,i,z)=>{const [x,y]=vars('pos neg');return exists([x,y],conj(entry(A,B,i,x),entry(Cc,D,i,y),imp(E(i),eq(z,x)),imp(neg(E(i)),eq(z,y))))}
const sf=(A,B,Cc,D,i,z,x,y)=>[entry(A,B,i,x),entry(Cc,D,i,y),imp(E(i),eq(z,x)),imp(neg(E(i)),eq(z,y))]
const sterm=(A,B,Cc,D)=>(i,z)=>SwapTerm(A,B,Cc,D,i,z)
export const Swap=(A,B,Cc,D,m,SA,SB)=>valid(sterm(A,B,Cc,D),SA,SB,m)
lemma('faulhaber_swap_term_total',[A,B,Cc,D,i],[],ex(z,SwapTerm(A,B,Cc,D,i,z)),obtain(x,entry(A,B,i,x),readEntry(A,B,i),obtain(y,entry(Cc,D,i,y),readEntry(Cc,D,i),cases(ex(z,SwapTerm(A,B,Cc,D,i,z)),E(i),witnesses([x,x,y],pack('hyp','hyp',intro('rfl'),intro(absurd(mp(E(i),'hyp'))))),witnesses([y,x,y],pack('hyp','hyp',intro(absurd(mp(E(i),'hyp'))),intro('rfl')))))))
tabulate('faulhaber_swap_tabulate',[A,B,Cc,D],sterm(A,B,Cc,D))
lemma('faulhaber_swap_total',[A,B,Cc,D,m],[],exists([SA,SB],Swap(A,B,Cc,D,m,SA,SB)),tabulated('faulhaber_swap_tabulate',[A,B,Cc,D],sterm(A,B,Cc,D),m,gen(i,intro(apply('faulhaber_swap_term_total',[A,B,Cc,D,i])))))
const openA=(S,A,B,r,i,z,h,x,body,pr='hyp')=>{const ff=[AltTerm(S,r,i,h),entry(A,B,i,x),eq(z,mul(h,x))];return obtainAll([h,x],conj(...ff),pr,unpack(ff,'hyp',body))}
const fields=(S,r,i,z,a)=>[C(r,i,a),imp(S===0?E(i):neg(E(i)),eq(z,a)),imp(S===0?neg(E(i)):E(i),eq(z,0))]
const openAlt=(S,r,i,z,a,body,pr='hyp')=>obtain(a,conj(...fields(S,r,i,z,a)),pr,unpack(fields(S,r,i,z,a),'hyp',body))
const uf=[entry(SA,SB,i,x),C(r,i,h),eq(z,mul(x,h))]
const sw=readValid(sterm(A,B,Cc,D),SA,SB,m,i,x,'hyp','hyp','hyp')
const pEq=sameEntry(A,B,i,p,U),qEq=sameEntry(Cc,D,i,q,V),cEq=sameChoose(r,i,c,h),dEq=sameChoose(r,i,d,h)
const tE=via(mul(x,h),'hyp',mul(p,h),rw(x,p,mp(E(i),'hyp'),'ring'),mul(U,c),rw(p,U,pEq,rw(h,c,sym(cEq),'ring')),mul(a,U),rw(c,a,sym(mp(E(i),'hyp')),'ring'),t,sym(),add(t,0),'ring',rw(0,u,sym(via(mul(b,V),'hyp',rw(b,0,mp(E(i),'hyp'),'ring'))),'ring'))
const tO=via(mul(x,h),'hyp',mul(q,h),rw(x,q,mp(neg(E(i)),'hyp'),'ring'),mul(V,d),rw(q,V,qEq,rw(h,d,sym(dEq),'ring')),mul(b,V),rw(d,b,sym(mp(neg(E(i)),'hyp')),'ring'),u,sym(),add(0,u),'ring',rw(0,t,sym(via(mul(a,U),'hyp',rw(a,0,mp(neg(E(i)),'hyp'),'ring'))),'ring'))
// Explicit intermediate equalities are shared rather than repeated source terms.
const caseE=have(eq(x,p),mp(E(i),'hyp'),have(eq(a,c),mp(E(i),'hyp'),have(eq(b,0),mp(E(i),'hyp'),tE)))
const caseO=have(eq(x,q),mp(neg(E(i)),'hyp'),have(eq(a,0),mp(neg(E(i)),'hyp'),have(eq(b,d),mp(neg(E(i)),'hyp'),tO)))
const solve=cases(eq(z,add(t,u)),E(i),caseE,caseO)
lemma('faulhaber_signed_swap_cell',[A,B,Cc,D,m,SA,SB,r,i,z,t,u],[lt(i,m),Swap(A,B,Cc,D,m,SA,SB),UTerm(SA,SB,r,i,z),ATerm(0,A,B,r,i,t),ATerm(1,Cc,D,r,i,u)],eq(z,add(t,u)),
 obtainAll([x,h],conj(...uf),'hyp',unpack(uf,'hyp',obtainAll([p,q],conj(...sf(A,B,Cc,D,i,x,p,q)),sw,unpack(sf(A,B,Cc,D,i,x,p,q),'hyp',openA(0,A,B,r,i,t,a,U,openAlt(0,r,i,a,c,openA(1,Cc,D,r,i,u,b,V,openAlt(1,r,i,b,d,solve)))))))))
const gs=[{name:'faulhaber_uniform',params:[SA,SB,r],term:(i,z)=>UTerm(SA,SB,r,i,z)},{name:'faulhaber_transform_even_alt',params:[A,B,r],term:(i,z)=>ATerm(0,A,B,r,i,z)},{name:'faulhaber_transform_odd_alt',params:[Cc,D,r],term:(i,z)=>ATerm(1,Cc,D,r,i,z)}]
linearSumLaw('faulhaber_signed_swap_fold',[A,B,Cc,D,SA,SB,r],gs,x=>x[0],x=>add(x[1],x[2]))
const pt=L=>{const [i,z,t,u]=vars('index z t u');return every([i,z,t,u],impl(lt(i,L),UTerm(SA,SB,r,i,z),ATerm(0,A,B,r,i,t),ATerm(1,Cc,D,r,i,u),eq(z,add(t,u))))}
const ptProof=gens([i,z,t,u],intros(4,apply('faulhaber_signed_swap_cell',[A,B,Cc,D,m,SA,SB,r,i,z,t,u],[ltLe(i,l,m,'hyp','hyp'),'hyp','hyp','hyp','hyp'])))
const [LL,XX,YY,ZZ]=vars('length X Y Z');const foldEq=invoke([XX,YY,ZZ],[USum(SA,SB,r,l,XX),ASum(0,A,B,r,l,YY),ASum(1,Cc,D,r,l,ZZ)],eq(XX,add(YY,ZZ)),[X,Y,Z],['hyp','hyp','hyp'],mp(pt(l),spec(LL,imp(pt(LL),every([XX,YY,ZZ],impl(USum(SA,SB,r,LL,XX),ASum(0,A,B,r,LL,YY),ASum(1,Cc,D,r,LL,ZZ),eq(XX,add(YY,ZZ))))),l,use('faulhaber_signed_swap_fold',A,B,Cc,D,SA,SB,r)),ptProof))
lemma('faulhaber_signed_swap_sum',[A,B,Cc,D,m,SA,SB,r,l,X,Y,Z],[le(l,m),Swap(A,B,Cc,D,m,SA,SB),USum(SA,SB,r,l,X),ASum(0,A,B,r,l,Y),ASum(1,Cc,D,r,l,Z)],eq(X,add(Y,Z)),foldEq)
// At r=1 the only summand is index zero: the even gate is identity, odd gate zero.
for(const S of [0,1]){
 const nm=S===0?'faulhaber_transform_even':'faulhaber_transform_odd'
 const case0=S===0?via(mul(c,U),'hyp',rw(c,1,via(h,mp(E(0),'hyp',witness(0,'ring')),firstChoose(1,h)),rw(U,p,sameEntry(A,B,0,U,p),'ring'))):via(mul(c,U),'hyp',rw(c,0,mp(E(0),'hyp',witness(0,'ring')),'ring'))
 const result=S===0?p:0
 lemma(nm+'_alt_zero_index',[A,B,z,p],[entry(A,B,0,p),ATerm(S,A,B,1,0,z)],eq(z,result),openA(S,A,B,1,0,z,c,U,openAlt(S,1,0,c,h,case0)))
 const e=via(add(U,V),'hyp',rw(U,0,apply(nm+'_alt_zero',[A,B,1,U]),rw(V,result,apply(nm+'_alt_zero_index',[A,B,V,p]),'ring')))
 lemma(nm+'_alt_one',[A,B,z,p],[entry(A,B,0,p),ASum(S,A,B,1,1,z)],eq(z,result),peel(nm+'_alt',[A,B,1],(i,z)=>ATerm(S,A,B,1,i,z),0,z,U,V,e))
}
const uv=[entry(A,B,0,x),C(1,0,h),eq(z,mul(x,h))]
lemma('faulhaber_uniform_one_cell',[A,B,z,p],[entry(A,B,0,p),UTerm(A,B,1,0,z)],eq(z,p),obtainAll([x,h],conj(...uv),'hyp',unpack(uv,'hyp',via(mul(x,h),'hyp',rw(x,p,sameEntry(A,B,0,x,p),rw(h,1,firstChoose(1,h),'ring'))))))
lemma('faulhaber_uniform_one',[A,B,z,p],[entry(A,B,0,p),USum(A,B,1,1,z)],eq(z,p),peel('faulhaber_uniform',[A,B,1],(i,z)=>UTerm(A,B,1,i,z),0,z,U,V,via(add(U,V),'hyp',rw(U,0,apply('faulhaber_uniform_zero',[A,B,1,U]),rw(V,p,apply('faulhaber_uniform_one_cell',[A,B,V,p]),'ring')))))
export const SignedConv=(SA,SB,SC,SD,m,Fm)=>{const [r,X,Y]=vars('row X Y');return every([r,X,Y],impl(le(r,m),USum(SA,SB,r,r,X),USum(SC,SD,r,r,Y),and(imp(eq(r,1),eq(X,add(Y,Fm))),imp(neg(eq(r,1)),eq(X,Y)))))}
const strong=(A,B,Cc,D,m,Fm,r)=>{const [j,X,Y]=vars('lower j X Y');return gens([j,X,Y],intros(3,invoke([k,U,V],[le(k,m),USum(A,B,k,k,U),USum(Cc,D,k,k,V)],eq(U,add(V,mul(k,Fm))),[j,X,Y],[trans(j,r,m),'hyp','hyp'])))}
const pSumEq=apply('faulhaber_signed_swap_sum',[A,B,Cc,D,m,SA,SB,r,r,X,ap,bn]),qSumEq=apply('faulhaber_signed_swap_sum',[Cc,D,A,B,m,SC,SD,r,r,Y,bp,an])
const rowStrong=strong(A,B,Cc,D,m,Fm,r)
const parityCancel=cases(eq(add(ap,bn),add(bp,an)),E(r),apply('faulhaber_signed_conv_even',[A,B,Cc,D,r,Fm,ap,an,bp,bn],['hyp','hyp',rowStrong,'hyp','hyp','hyp','hyp']),apply('faulhaber_signed_conv_odd',[A,B,Cc,D,r,Fm,ap,an,bp,bn],['hyp','hyp',rowStrong,'hyp','hyp','hyp','hyp']))
const alt=(S,A,B,z)=>ASum(S,A,B,r,r,z),readAlt=(S,A,B,z,body)=>obtain(z,alt(S,A,B,z),use('faulhaber_transform_'+(S===0?'even':'odd')+'_alt_total',A,B,r,r),body)
lemma('faulhaber_signed_large',[A,B,Cc,D,m,Fm,SA,SB,SC,SD,r,X,Y],[UniformConv(A,B,Cc,D,m,Fm),Swap(A,B,Cc,D,m,SA,SB),Swap(Cc,D,A,B,m,SC,SD),lt(1,r),le(r,m),USum(SA,SB,r,r,X),USum(SC,SD,r,r,Y)],eq(X,Y),
 readAlt(0,A,B,ap,readAlt(1,A,B,an,readAlt(0,Cc,D,bp,readAlt(1,Cc,D,bn,via(add(ap,bn),pSumEq,add(bp,an),parityCancel,sym(qSumEq)))))))
const swapZero=(A,B,Cc,D,m,SA,SB,x,p)=>{const [u,v]=vars('orig positive negative');const fields=sf(A,B,Cc,D,0,x,u,v);return obtainAll([u,v],conj(...fields),readValid(sterm(A,B,Cc,D),SA,SB,m,0,x,'hyp','hyp','hyp'),unpack(fields,'hyp',via(u,mp(E(0),'hyp',witness(0,'ring')),sameEntry(A,B,0,u,p))))}
lemma('faulhaber_swap_zero_entry',[A,B,Cc,D,m,SA,SB,x,p],[lt(0,m),Swap(A,B,Cc,D,m,SA,SB),entry(SA,SB,0,x),entry(A,B,0,p)],eq(x,p),swapZero(A,B,Cc,D,m,SA,SB,x,p))
const uvp=invoke([k,u,w],[le(k,m),USum(A,B,k,k,u),USum(Cc,D,k,k,w)],eq(u,add(w,mul(k,Fm))),[1,U,V],['hyp','hyp','hyp'])
const sx=apply('faulhaber_swap_zero_entry',[A,B,Cc,D,m,SA,SB,x,p]),sy=apply('faulhaber_swap_zero_entry',[Cc,D,A,B,m,SC,SD,y,q])
const origP=apply('faulhaber_uniform_one',[A,B,U,p]),origQ=apply('faulhaber_uniform_one',[Cc,D,V,q])
const newP=apply('faulhaber_uniform_one',[SA,SB,X,x]),newQ=apply('faulhaber_uniform_one',[SC,SD,Y,y])
const oneEq=via(x,newP,p,sx,U,sym(origP),add(V,mul(1,Fm)),uvp,rw(V,q,origQ,rw(q,y,sym(sy),rw(y,Y,sym(newQ),'ring'))))
lemma('faulhaber_signed_one',[A,B,Cc,D,m,Fm,SA,SB,SC,SD,X,Y],[UniformConv(A,B,Cc,D,m,Fm),Swap(A,B,Cc,D,m,SA,SB),Swap(Cc,D,A,B,m,SC,SD),le(1,m),USum(SA,SB,1,1,X),USum(SC,SD,1,1,Y)],eq(X,add(Y,Fm)),
 obtain(x,entry(SA,SB,0,x),readEntry(SA,SB,0),obtain(y,entry(SC,SD,0,y),readEntry(SC,SD,0),obtain(p,entry(A,B,0,p),readEntry(A,B,0),obtain(q,entry(Cc,D,0,q),readEntry(Cc,D,0),obtain(U,USum(A,B,1,1,U),use('faulhaber_uniform_total',A,B,1,1),obtain(V,USum(Cc,D,1,1,V),use('faulhaber_uniform_total',Cc,D,1,1),oneEq)))))))
const zeroAns=both(intro(absurd(mp(eq(0,1),ne(0,1,posSucc(0)),via(r,sym(),'hyp')))),intro(via(0,apply('faulhaber_uniform_zero',[SA,SB,0,X],[change(t=>USum(SA,SB,t,t,X),r,0,'hyp','hyp')]),sym(apply('faulhaber_uniform_zero',[SC,SD,0,Y],[change(t=>USum(SC,SD,t,t,Y),r,0,'hyp','hyp')])))))
const oneP=apply('faulhaber_signed_one',[A,B,Cc,D,m,Fm,SA,SB,SC,SD,X,Y],['hyp','hyp','hyp',change(t=>le(t,m),r,1,'hyp','hyp'),change(t=>USum(SA,SB,t,t,X),r,1,'hyp','hyp'),change(t=>USum(SC,SD,t,t,Y),r,1,'hyp','hyp')])
const oneAns=both(intro(oneP),intro(absurd(mp(eq(r,1),'hyp','hyp'))))
const large=both(intro(absurd(mp(eq(r,1),'hyp','hyp'))),intro(apply('faulhaber_signed_large',[A,B,Cc,D,m,Fm,SA,SB,SC,SD,r,X,Y])))
const gt=notLe(r,1,intro(mp(eq(r,1),'hyp',eqLE(r,1,'hyp',strict(0,r,zero(r),intro(mp(eq(r,0),'hyp',sym())))))))
const target=and(imp(eq(r,1),eq(X,add(Y,Fm))),imp(neg(eq(r,1)),eq(X,Y)))
const allCases=cases(target,eq(r,0),zeroAns,cases(target,eq(r,1),oneAns,have(lt(1,r),gt,large)))
lemma('faulhaber_signed_convolution',[A,B,Cc,D,m,Fm,SA,SB,SC,SD],[UniformConv(A,B,Cc,D,m,Fm),Swap(A,B,Cc,D,m,SA,SB),Swap(Cc,D,A,B,m,SC,SD)],SignedConv(SA,SB,SC,SD,m,Fm),gens([r,X,Y],intros(3,allCases)))
export const SignedUniform=(m,Fm,SA,SB,SC,SD)=>{const [A,B,Cc,D]=vars('uniform A B C D');return exists([A,B,Cc,D],conj(Uniform(m,Fm,A,B,Cc,D),Swap(A,B,Cc,D,m,SA,SB),Swap(Cc,D,A,B,m,SC,SD),SignedConv(SA,SB,SC,SD,m,Fm)))}
const uf2=[Valid(p,q,x,y,m),Base(p,q,m,A,B),Base(x,y,m,Cc,D),F(m,Fm),UniformConv(A,B,Cc,D,m,Fm)]
lemma('faulhaber_uniform_conv_project',[m,Fm,A,B,Cc,D],[Uniform(m,Fm,A,B,Cc,D)],UniformConv(A,B,Cc,D,m,Fm),obtainAll([p,q,x,y],conj(...uf2),'hyp',unpack(uf2,'hyp','hyp')))
lemma('faulhaber_signed_uniform_total',[m],[],exists([Fm,SA,SB,SC,SD],SignedUniform(m,Fm,SA,SB,SC,SD)),
 obtainAll([Fm,A,B,Cc,D],Uniform(m,Fm,A,B,Cc,D),apply('faulhaber_uniform_bundle_total',[m]),obtainAll([SA,SB],Swap(A,B,Cc,D,m,SA,SB),apply('faulhaber_swap_total',[A,B,Cc,D,m]),obtainAll([SC,SD],Swap(Cc,D,A,B,m,SC,SD),apply('faulhaber_swap_total',[Cc,D,A,B,m]),witnesses([Fm,SA,SB,SC,SD,A,B,Cc,D],pack('hyp','hyp','hyp',apply('faulhaber_signed_convolution',[A,B,Cc,D,m,Fm,SA,SB,SC,SD],[apply('faulhaber_uniform_conv_project',[m,Fm,A,B,Cc,D]),'hyp','hyp'])))))))
