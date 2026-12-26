import {UTerm,USum,UniformConv} from './faulhaber-uniform.mjs'
import {AltTerm,AltSum} from './faulhaber-alternating.mjs'
import {KTerm,KSum} from './faulhaber-kernel.mjs'
import {ATerm,ASum,MRows,MCols} from './faulhaber-transform.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,succLe,posSucc} from '../tools/order.mjs'
import {choose as C,even as E} from '../tools/graphs.mjs'
import {entry} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {readChoose} from '../tools/pascal.mjs'
import {sameChoose,firstChoose} from '../tools/choose.mjs'
import {addRightCan} from '../tools/divisibility.mjs'
import {sum,summation,peel,uniqueSum} from '../tools/sums.mjs'
const [r,Fm,P,Q,K,L,EA,OA,EB,OB,aA,oA,aB,oB,A,B,Cc,D,H,X,Y,U,V,x,y,z,t]=vars('r Fm P Q K L EA OA EB OB aA oA aB oB A B C D H X Y U V x y z t')
const peq=eq(P,add(Q,mul(r,Fm))), rowE=eq(add(EA,aB),add(add(EB,aA),mul(Fm,K))),rowO=eq(add(OA,oB),add(add(OB,oA),mul(Fm,L))),target=eq(add(aA,oB),add(aB,oA))
for(const ei of [true,false]){
 const tag=ei?'even':'odd',cor=ei?eq(add(K,r),L):eq(K,add(L,r)),ca=ei?eq(add(EA,P),OA):eq(EA,add(OA,P)),cb=ei?eq(add(EB,Q),OB):eq(EB,add(OB,Q))
 const offset=add(Q,mul(r,Fm))
 let body
 if(ei){
   const left=add(EA,oB),right=add(add(EB,oA),mul(Fm,K))
   const reduction=via(add(add(EA,P),oB),rw(P,offset,'hyp','ring'),add(OA,oB),rw(add(EA,P),OA,'hyp','ring'),rowO[2],'hyp',add(add(add(EB,Q),oA),mul(Fm,add(K,r))),rw(OB,add(EB,Q),sym(),rw(L,add(K,r),sym(),'ring')),'ring')
   const red=addRightCan(left,right,offset,reduction)
   const hyp=eq(left,right)
   const cancelEq=via(add(aA,left),'ring',add(aA,right),rw(left,right,'hyp','ring'),add(rowE[2],oA),'ring',add(rowE[1],oA),rw(rowE[2],rowE[1],sym(),'ring'),'ring')
   body=have(hyp,red,addRightCan(target[1],target[2],EA,cancelEq))
 }else{
   const left=add(OA,aB),right=add(add(OB,aA),mul(Fm,L))
   const reduction=via(add(add(OA,P),aB),rw(P,offset,'hyp','ring'),add(EA,aB),rw(add(OA,P),EA,sym(),'ring'),rowE[2],'hyp',add(add(add(OB,Q),aA),mul(Fm,add(L,r))),rw(EB,add(OB,Q),'hyp',rw(K,add(L,r),'hyp','ring')),'ring')
   const red=addRightCan(left,right,offset,reduction),hyp=eq(left,right)
   // (aA+oB)+OA = aA+(OB+oA+F L) = (OA+aB)+oA.
   const cancelEq=via(add(aA,rowO[1]),'ring',add(aA,rowO[2]),rw(rowO[1],rowO[2],'hyp','ring'),add(right,oA),'ring',add(left,oA),rw(right,left,sym(),'ring'),'ring')
   body=have(hyp,red,addRightCan(target[1],target[2],OA,cancelEq))
 }
 lemma('faulhaber_signed_transform_algebra_'+tag,[r,Fm,P,Q,K,L,EA,OA,EB,OB,aA,oA,aB,oB],[peq,rowE,rowO,cor,ca,cb],target,body)
 // Transport full column balance through the actual PA finite double-sum interchange.
 const parity=ei?E(r):neg(E(r)),tag0=ei?'even':'odd',rel=ei?eq(add(X,z),Y):eq(X,add(Y,z))
 const fub=(S,X,U)=>{const k=S===0?'faulhaber_transform_even':'faulhaber_transform_odd';const [m,x,y]=vars('m x y');return invoke([x,y],[MRows(S,A,B,r,r,r,x),MCols(S,A,B,r,r,r,y)],eq(x,y),[X,U],['hyp','hyp'],spec(m,every([x,y],impl(MRows(S,A,B,r,m,r,x),MCols(S,A,B,r,m,r,y),eq(x,y))),r,use(k+'_fubini',A,B,r,r)))}
 const cv=apply('faulhaber_transform_cols_balance_'+tag0,[A,B,r,U,V,z]);const p=ei?via(add(U,z),rw(X,U,fub(0,X,U),'ring'),V,cv,sym(fub(1,Y,V))):via(U,fub(0,X,U),add(V,z),cv,rw(V,Y,sym(fub(1,Y,V)),'ring'))
 lemma('faulhaber_transform_rowcol_'+tag,[A,B,r,X,Y,z],[parity,MRows(0,A,B,r,r,r,X),MRows(1,A,B,r,r,r,Y),USum(A,B,r,r,z)],rel,
 obtain(U,MCols(0,A,B,r,r,r,U),use('faulhaber_transform_even_cols_total',A,B,r,r,r),obtain(V,MCols(1,A,B,r,r,r,V),use('faulhaber_transform_odd_cols_total',A,B,r,r,r),p)))
 // Complete signed lower-row convolution when r>1. The alternating correction is exactly the i=1 truncated kernel.
 const Pq=invoke([x,y,z],[le(x,r),USum(A,B,x,x,y),USum(Cc,D,x,x,z)],eq(y,add(z,mul(x,Fm))),[r,P,Q],[refl(r),'hyp','hyp'])
 const correction=apply('faulhaber_kernel_truncated_'+tag,[r,1,H,K,L])
 const corEq=have(eq(H,r),apply('nat_choose_one_right',[r,H]),rw(r,H,sym(),'hyp')) // use explicit equality conversion below
 const corProof=ei?change(t=>eq(add(K,t),L),H,r,apply('nat_choose_one_right',[r,H]),correction):change(t=>eq(K,add(L,t)),H,r,apply('nat_choose_one_right',[r,H]),correction)
 const caP=apply('faulhaber_transform_rowcol_'+tag,[A,B,r,EA,OA,P]),cbP=apply('faulhaber_transform_rowcol_'+tag,[Cc,D,r,EB,OB,Q])
 const eP=apply('faulhaber_transform_even_rows_balance',[A,B,Cc,D,r,Fm,EA,EB,aA,aB,K]),oP=apply('faulhaber_transform_odd_rows_balance',[A,B,Cc,D,r,Fm,OA,OB,oA,oB,L])
 const pairU=(P,Q)=>[USum(A,B,r,r,P),USum(Cc,D,r,r,Q),peq]
 const pairK=(K,L)=>[KSum(0,r,1,r,K),KSum(1,r,1,r,L),cor]
 const pairR=(A,B,P,EA,OA)=>[MRows(0,A,B,r,r,r,EA),MRows(1,A,B,r,r,r,OA),ei?eq(add(EA,P),OA):eq(EA,add(OA,P))]
 const uEx=exists([P,Q],conj(...pairU(P,Q)))
 const kEx=exists([K,L],conj(...pairK(K,L)))
 const rEx=(A,B,P)=>exists([EA,OA],conj(...pairR(A,B,P,EA,OA)))
 lemma('faulhaber_signed_conv_pair_u_'+tag,[A,B,Cc,D,r,Fm],[UniformConv(A,B,Cc,D,r,Fm)],uEx,
   obtain(P,USum(A,B,r,r,P),use('faulhaber_uniform_total',A,B,r,r),obtain(Q,USum(Cc,D,r,r,Q),use('faulhaber_uniform_total',Cc,D,r,r),witnesses([P,Q],pack('hyp','hyp',Pq)))))
 lemma('faulhaber_signed_conv_pair_k_'+tag,[r],[lt(1,r),parity],kEx,
   readChoose(r,1,H,obtain(K,KSum(0,r,1,r,K),use('faulhaber_kernel_even_total',r,1,r),obtain(L,KSum(1,r,1,r,L),use('faulhaber_kernel_odd_total',r,1,r),witnesses([K,L],pack('hyp','hyp',corProof))))))
 lemma('faulhaber_signed_conv_pair_r_'+tag,[A,B,r,P],[parity,USum(A,B,r,r,P)],rEx(A,B,P),
   obtain(EA,MRows(0,A,B,r,r,r,EA),use('faulhaber_transform_even_rows_total',A,B,r,r,r),obtain(OA,MRows(1,A,B,r,r,r,OA),use('faulhaber_transform_odd_rows_total',A,B,r,r,r),witnesses([EA,OA],pack('hyp','hyp',caP)))))
 const common=[lt(1,r),parity,UniformConv(A,B,Cc,D,r,Fm),ASum(0,A,B,r,r,aA),ASum(1,A,B,r,r,oA),ASum(0,Cc,D,r,r,aB),ASum(1,Cc,D,r,r,oB)]
 const eqs=[rowE,rowO,ca,cb],rowEqXs=[EA,OA,EB,OB],rowEqEx=exists(rowEqXs,conj(...eqs))
 const rowEqPrem=[parity,UniformConv(A,B,Cc,D,r,Fm),ASum(0,A,B,r,r,aA),ASum(1,A,B,r,r,oA),ASum(0,Cc,D,r,r,aB),ASum(1,Cc,D,r,r,oB),USum(A,B,r,r,P),USum(Cc,D,r,r,Q),KSum(0,r,1,r,K),KSum(1,r,1,r,L)]
 const rowEqVars=[A,B,Cc,D,r,Fm,aA,oA,aB,oB,P,Q,K,L]
 const eAnswer=witnesses(rowEqXs,pack(eP,oP,'hyp','hyp'))
 const rowB=pairR(Cc,D,Q,EB,OB)
 const deriveR2=obtainAll([EB,OB],conj(...rowB),apply('faulhaber_signed_conv_pair_r_'+tag,[Cc,D,r,Q]),unpack(rowB,'hyp',eAnswer))
 const deriveR1=obtainAll([EA,OA],conj(...pairR(A,B,P,EA,OA)),apply('faulhaber_signed_conv_pair_r_'+tag,[A,B,r,P]),unpack(pairR(A,B,P,EA,OA),'hyp',deriveR2))
 lemma('faulhaber_signed_conv_row_eqs_'+tag,rowEqVars,rowEqPrem,rowEqEx,deriveR1)
 const answer=apply('faulhaber_signed_transform_algebra_'+tag,[r,Fm,P,Q,K,L,EA,OA,EB,OB,aA,oA,aB,oB],['hyp','hyp','hyp','hyp','hyp','hyp'])
 const deriveE=obtainAll(rowEqXs,conj(...eqs),apply('faulhaber_signed_conv_row_eqs_'+tag,rowEqVars),unpack(eqs,'hyp',answer))
 const deriveK=obtainAll([K,L],conj(...pairK(K,L)),apply('faulhaber_signed_conv_pair_k_'+tag,[r]),unpack(pairK(K,L),'hyp',deriveE))
 const deriveU=obtainAll([P,Q],conj(...pairU(P,Q)),apply('faulhaber_signed_conv_pair_u_'+tag,[A,B,Cc,D,r,Fm]),unpack(pairU(P,Q),'hyp',deriveK))
 lemma('faulhaber_signed_conv_'+tag,[A,B,Cc,D,r,Fm,aA,oA,aB,oB],common,target,deriveU)
}
