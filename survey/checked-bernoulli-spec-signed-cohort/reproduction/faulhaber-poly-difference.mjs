import {PolyTerm,Poly,PowerSum,Difference} from './faulhaber-telescope.mjs'
import {BinTerm,BinSum,binTerm} from './faulhaber-binexp.mjs'
import {UTerm,USum} from './faulhaber-uniform.mjs'
import {SignedConv,SignedUniform} from './faulhaber-sign.mjs'
import {fubiniSchema} from './faulhaber-fubini-schema.mjs'
import {linearSumLaw,trimSumLaw} from './faulhaber-fold-laws.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,succLe,plusLt,posSucc} from '../tools/order.mjs'
import {choose as C,power as P,sub as Sub} from '../tools/graphs.mjs'
import {entry} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {readChoose} from '../tools/pascal.mjs'
import {sameChoose} from '../tools/choose.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {readSub} from '../tools/log-division.mjs'
import {subEq} from '../tools/truncated.mjs'
import {addCan,addRightCan} from '../tools/divisibility.mjs'
import {sum,summation,peel,uniqueSum} from '../tools/sums.mjs'
const [A,B,Cc,D,m,n,x,i,j,k,l,g,h,a,b,c,d,e,f,p,q,u,w,z,t,X,Y,Z,U,V,W,Fm,vv,gg,aa,bb,pp,qq,rr,ss,R0,R1]=vars('A B C D m n x i j k l g h a b c d e f p q u w z t X Y Z U V W Fm vv gg aa bb pp qq rr ss R0 R1')
const rawFields=(A,B,m,x,i,j,z,g,a,b,p,v)=>[Sub(m,i,g),C(m,i,a),C(g,j,b),P(x,j,p),entry(A,B,i,v),eq(z,mul(mul(mul(a,b),p),v))]
const Raw=(A,B,m,x,i,j,z)=>{const [g,a,b,p,v]=vars('exp choose1 choose2 power value');return exists([g,a,b,p,v],conj(...rawFields(A,B,m,x,i,j,z,g,a,b,p,v)))}
export const PMTerm=(A,B,m,x,i,j,z)=>and(imp(lt(add(i,j),m),Raw(A,B,m,x,i,j,z)),imp(neg(lt(add(i,j),m)),eq(z,0)))
const term=(A,B,m,x)=>(i,j,z)=>PMTerm(A,B,m,x,i,j,z)
const condition=lt(add(i,j),m),raw=Raw(A,B,m,x,i,j,z)
const build=readSub(m,i,g,readChoose(m,i,a,readChoose(g,j,b,readPower(x,j,p,obtain(vv,entry(A,B,i,vv),readEntry(A,B,i),witness(mul(mul(mul(a,b),p),vv),both(intro(witnesses([g,a,b,p,vv],pack('hyp','hyp','hyp','hyp','hyp','ring'))),intro(absurd(mp(condition,'hyp'))))))))))
lemma('faulhaber_pm_cell_total',[A,B,m,x,i,j],[],ex(z,PMTerm(A,B,m,x,i,j,z)),cases(ex(z,PMTerm(A,B,m,x,i,j,z)),condition,build,witness(0,both(intro(absurd(mp(condition,'hyp'))),intro('rfl')))))
const openRaw=(A,B,m,x,i,j,z,g,a,b,p,v,body,pr='hyp')=>obtainAll([g,a,b,p,v],conj(...rawFields(A,B,m,x,i,j,z,g,a,b,p,v)),pr,unpack(rawFields(A,B,m,x,i,j,z,g,a,b,p,v),'hyp',body))
const selected=(A,B,m,x,i,j,z,h='hyp',pr='hyp')=>mp(lt(add(i,j),m),left(imp(neg(lt(add(i,j),m)),eq(z,0)),pr),h)
const unselected=(A,B,m,x,i,j,z,h='hyp',pr='hyp')=>mp(neg(lt(add(i,j),m)),right(imp(lt(add(i,j),m),Raw(A,B,m,x,i,j,z)),pr),h)
const eqG=apply('sub_unique',[m,i,g,gg]),eqA=sameChoose(m,i,a,aa),eqB=sameChoose(g,j,b,bb,'hyp',change(t=>C(t,j,bb),gg,g,sym(eqG),'hyp')),eqP=samePower(x,j,p,pp),eqV=sameEntry(A,B,i,vv,qq)
const unique=via(mul(mul(mul(a,b),p),vv),'hyp',mul(mul(mul(aa,bb),pp),qq),rw(a,aa,eqA,rw(b,bb,eqB,rw(p,pp,eqP,rw(vv,qq,eqV,'ring')))),sym())
lemma('faulhaber_pm_cell_unique',[A,B,m,x,i,j,z,t],[PMTerm(A,B,m,x,i,j,z),PMTerm(A,B,m,x,i,j,t)],eq(z,t),cases(eq(z,t),condition,
 openRaw(A,B,m,x,i,j,z,g,a,b,p,vv,openRaw(A,B,m,x,i,j,t,gg,aa,bb,pp,qq,unique,selected(A,B,m,x,i,j,t)),selected(A,B,m,x,i,j,z)),via(0,unselected(A,B,m,x,i,j,z),sym(unselected(A,B,m,x,i,j,t)))))
const sch=fubiniSchema('faulhaber_pm',[A,B,m,x],term(A,B,m,x),(i,j)=>apply('faulhaber_pm_cell_total',[A,B,m,x,i,j]),(i,j,z,t)=>apply('faulhaber_pm_cell_unique',[A,B,m,x,i,j,z,t]))
export const PMRow=(A,B,m,x,i,l,z)=>sum((j,z)=>PMTerm(A,B,m,x,i,j,z),l,z)
export const PMCol=(A,B,m,x,j,l,z)=>sum((i,z)=>PMTerm(A,B,m,x,i,j,z),l,z)
export const PMRows=(A,B,m,x,n,l,z)=>sum((i,z)=>PMRow(A,B,m,x,i,l,z),n,z)
export const PMCols=(A,B,m,x,n,l,z)=>sum((j,z)=>PMCol(A,B,m,x,j,n,z),l,z)
const rowTerm=(j,z)=>PMTerm(A,B,m,x,i,j,z),colTerm=(i,z)=>PMTerm(A,B,m,x,i,j,z)
const insideRow=change(t=>lt(t,m),add(j,i),add(i,j),'ring',change(t=>lt(add(j,i),t),add(g,i),m,via(add(i,g),'ring','hyp'),plusLt(j,g,i,i,'hyp',refl(i))))
const insideCol=change(t=>lt(add(i,j),t),add(g,j),m,via(add(j,g),'ring','hyp'),plusLt(i,g,j,j,'hyp',refl(j)))
const outsideRow=unselected(A,B,m,x,i,add(g,k),z,intro(absurd(conflict(add(i,add(g,k)),m,'hyp',convert(m,add(i,add(g,k)),add(i,g),add(add(i,g),k),witness(k,'ring'),sym(),'ring')))))
const outsideCol=unselected(A,B,m,x,add(g,k),j,z,intro(absurd(conflict(add(add(g,k),j),m,'hyp',convert(m,add(add(g,k),j),add(j,g),add(add(j,g),k),witness(k,'ring'),sym(),'ring')))))
lemma('faulhaber_pm_row_outside',[A,B,m,x,i,g,k,z],[eq(add(i,g),m),PMTerm(A,B,m,x,i,add(g,k),z)],eq(z,0),outsideRow)
lemma('faulhaber_pm_col_outside',[A,B,m,x,j,g,k,z],[eq(add(j,g),m),PMTerm(A,B,m,x,add(g,k),j,z)],eq(z,0),outsideCol)
trimSumLaw('faulhaber_pm_row_trim',[A,B,m,x,i,g],'faulhaber_pm_row',[A,B,m,x,i],rowTerm,g)
trimSumLaw('faulhaber_pm_col_trim',[A,B,m,x,j,g],'faulhaber_pm_col',[A,B,m,x,j],colTerm,g)
for(const side of ['row','col']){
 const idx=side==='row'?i:j,TM=side==='row'?rowTerm:colTerm,SUM=side==='row'?PMRow:PMCol,nm='faulhaber_pm_'+side
 const [k,z,t]=vars('trim k z t'),pt=gens([k,z],intro(apply(nm+'_outside',[A,B,m,x,idx,g,k,z])))
 const L=v('length'),X0=v('x'),Y0=v('y');const prop=L=>every([X0,Y0],impl(SUM(A,B,m,x,idx,add(g,L),X0),SUM(A,B,m,x,idx,g,Y0),eq(X0,Y0)))
 const past=mp(every([k,z],imp(TM(add(g,k),z),eq(z,0))),use(nm+'_trim',A,B,m,x,idx,g),pt)
 const eqv=invoke([X0,Y0],[SUM(A,B,m,x,idx,add(g,l),X0),SUM(A,B,m,x,idx,g,Y0)],eq(X0,Y0),[X,Y],[change(t=>SUM(A,B,m,x,idx,t,X),m,add(g,l),sym(),'hyp'),'hyp'],spec(L,prop(L),l,past))
 lemma(nm+'_tail',[A,B,m,x,idx,g,X,Y],[eq(add(idx,g),m),SUM(A,B,m,x,idx,m,X),SUM(A,B,m,x,idx,g,Y)],eq(X,Y),gap(l,g,m,eqv,witness(idx,via(add(idx,g),'ring','hyp'))))
}
// A row is a constant multiple of a truncated ordinary binomial expansion.
const bf=[C(g,j,bb),P(x,j,pp),eq(t,mul(bb,pp))]
const rowEq=via(mul(mul(mul(a,b),p),vv),'hyp',mul(mul(mul(c,bb),pp),d),rw(a,c,sameChoose(m,i,a,c),rw(b,bb,sameChoose(gg,j,b,bb,'hyp',change(t=>C(t,j,bb),g,gg,sym(apply('sub_unique',[m,i,gg,g])),'hyp')),rw(p,pp,samePower(x,j,p,pp),rw(vv,d,sameEntry(A,B,i,vv,d),'ring')))),mul(mul(c,d),mul(bb,pp)),'ring',rw(mul(bb,pp),t,sym(),'ring'))
lemma('faulhaber_pm_row_cell',[A,B,m,x,i,g,j,c,d,z,t],[eq(add(i,g),m),Sub(m,i,g),lt(j,g),C(m,i,c),entry(A,B,i,d),PMTerm(A,B,m,x,i,j,z),BinTerm(g,x,j,t)],eq(z,mul(mul(c,d),t)),
 openRaw(A,B,m,x,i,j,z,gg,a,b,p,vv,obtainAll([bb,pp],conj(...bf),'hyp',unpack(bf,'hyp',rowEq)),selected(A,B,m,x,i,j,z,insideRow)))
const rg={name:'faulhaber_pm_row',params:[A,B,m,x,i],term:rowTerm},bg={name:'faulhaber_bin_sum',params:[g,x],term:binTerm(g,x)}
linearSumLaw('faulhaber_pm_row_scale',[A,B,m,x,i,g,c,d],[rg,bg],z=>z[0],z=>mul(mul(c,d),z[1]))
const rp=L=>{const [j,z,t]=vars('j z t');return every([j,z,t],impl(lt(j,L),PMTerm(A,B,m,x,i,j,z),BinTerm(g,x,j,t),eq(z,mul(mul(c,d),t))))}
const rowPt=gens([j,z,t],intros(3,apply('faulhaber_pm_row_cell',[A,B,m,x,i,g,j,c,d,z,t])))
const [LL,XX,YY]=vars('L X Y');const rowScale=invoke([XX,YY],[PMRow(A,B,m,x,i,g,XX),BinSum(g,x,g,YY)],eq(XX,mul(mul(c,d),YY)),[X,Y],['hyp','hyp'],mp(rp(g),spec(LL,imp(rp(LL),every([XX,YY],impl(PMRow(A,B,m,x,i,LL,XX),BinSum(g,x,LL,YY),eq(XX,mul(mul(c,d),YY))))),g,use('faulhaber_pm_row_scale',A,B,m,x,i,g,c,d)),rowPt))
lemma('faulhaber_pm_row_value',[A,B,m,x,i,g,c,d,X,Y],[eq(add(i,g),m),Sub(m,i,g),C(m,i,c),entry(A,B,i,d),PMRow(A,B,m,x,i,g,X),BinSum(g,x,g,Y)],eq(X,mul(mul(c,d),Y)),rowScale)
// Column coefficient product interchange exactly C(m,i)C(m-i,j)=C(m,j)C(m-j,i).
const uf=[entry(A,B,i,rr),C(g,i,ss),eq(t,mul(rr,ss))]
const [rest,geq]=vars('remaining overlap');const gEq=apply('sub_unique',[m,i,gg,geq]) // replaced by actual additive equations below
const gapFact=gap(k,add(i,j),m,have(eq(gg,add(j,k)),addCan(gg,add(j,k),i,via(m,subEq(m,i,gg,weaken(i,m,leLt(i,add(i,j),m,witness(j,'ring'),'hyp'))),add(add(i,j),k),sym(),'ring')),have(eq(g,add(i,k)),addCan(g,add(i,k),j,via(m,'hyp',add(add(i,j),k),sym(),'ring')),
 apply('faulhaber_choose_interchange',[i,j,k,m,a,b,c,ss],[via(add(add(i,j),k),'ring','hyp'),'hyp',change(t=>C(t,j,b),gg,add(j,k),'hyp','hyp'),'hyp',change(t=>C(t,i,ss),g,add(i,k),'hyp','hyp')]))),weaken(add(i,j),m,'hyp'))
const prodEq=gapFact
const colEq=via(mul(mul(mul(a,b),p),vv),'hyp',mul(mul(mul(c,ss),p),vv),rw(mul(a,b),mul(c,ss),prodEq,'ring'),mul(mul(c,d),mul(rr,ss)),rw(p,d,samePower(x,j,p,d),rw(vv,rr,sameEntry(A,B,i,vv,rr),'ring')),rw(mul(rr,ss),t,sym(),'ring'))
lemma('faulhaber_pm_col_cell',[A,B,m,x,j,g,i,c,d,z,t],[eq(add(j,g),m),lt(i,g),C(m,j,c),P(x,j,d),PMTerm(A,B,m,x,i,j,z),UTerm(A,B,g,i,t)],eq(z,mul(mul(c,d),t)),
 have(lt(add(i,j),m),insideCol,openRaw(A,B,m,x,i,j,z,gg,a,b,p,vv,obtainAll([rr,ss],conj(...uf),'hyp',unpack(uf,'hyp',colEq)),selected(A,B,m,x,i,j,z))))
const cg={name:'faulhaber_pm_col',params:[A,B,m,x,j],term:colTerm},ug={name:'faulhaber_uniform',params:[A,B,g],term:(i,z)=>UTerm(A,B,g,i,z)}
linearSumLaw('faulhaber_pm_col_scale',[A,B,m,x,j,g,c,d],[cg,ug],z=>z[0],z=>mul(mul(c,d),z[1]))
const cp=L=>{const [i,z,t]=vars('i z t');return every([i,z,t],impl(lt(i,L),PMTerm(A,B,m,x,i,j,z),UTerm(A,B,g,i,t),eq(z,mul(mul(c,d),t))))}
const colPt=gens([i,z,t],intros(3,apply('faulhaber_pm_col_cell',[A,B,m,x,j,g,i,c,d,z,t])))
const colScale=invoke([XX,YY],[PMCol(A,B,m,x,j,g,XX),USum(A,B,g,g,YY)],eq(XX,mul(mul(c,d),YY)),[X,Y],['hyp','hyp'],mp(cp(g),spec(LL,imp(cp(LL),every([XX,YY],impl(PMCol(A,B,m,x,j,LL,XX),USum(A,B,g,LL,YY),eq(XX,mul(mul(c,d),YY))))),g,use('faulhaber_pm_col_scale',A,B,m,x,j,g,c,d)),colPt))
lemma('faulhaber_pm_col_value',[A,B,m,x,j,g,c,d,X,Y],[eq(add(j,g),m),C(m,j,c),P(x,j,d),PMCol(A,B,m,x,j,g,X),USum(A,B,g,g,Y)],eq(X,mul(mul(c,d),Y)),colScale)
// Exact polynomial value and last binomial term.
const pf=[Sub(m,i,gg),entry(A,B,i,vv),C(m,i,aa),P(x,gg,pp),eq(z,mul(mul(vv,aa),pp))]
const pval=via(mul(mul(vv,aa),pp),'hyp',mul(mul(d,c),h),rw(vv,d,sameEntry(A,B,i,vv,d),rw(aa,c,sameChoose(m,i,aa,c),rw(pp,h,samePower(x,g,pp,h,change(t=>P(x,t,pp),gg,g,apply('sub_unique',[m,i,gg,g]),'hyp'),'hyp'),'ring'))), 'ring')
lemma('faulhaber_polyterm_value',[A,B,m,x,i,g,c,d,h,z],[Sub(m,i,g),C(m,i,c),entry(A,B,i,d),P(x,g,h),PolyTerm(A,B,m,x,i,z)],eq(z,mul(mul(c,d),h)),obtainAll([gg,vv,aa,pp],conj(...pf),'hyp',unpack(pf,'hyp',pval)))
const binDiag=[C(g,g,a),P(x,g,p),eq(t,mul(a,p))]
lemma('faulhaber_bin_diag',[g,x,t,h],[P(x,g,h),BinTerm(g,x,g,t)],eq(t,h),obtainAll([a,p],conj(...binDiag),'hyp',unpack(binDiag,'hyp',via(mul(a,p),'hyp',rw(a,1,apply('nat_choose_self',[g,a]),rw(p,h,samePower(x,g,p,h),'ring'))))))
const diagTerm=obtain(t,BinTerm(g,x,g,t),readChoose(g,g,a,readPower(x,g,p,witnesses([mul(a,p),a,p],pack('hyp','hyp','ring')))),change(t=>BinTerm(g,x,g,t),t,h,apply('faulhaber_bin_diag',[g,x,t,h]),'hyp'))
lemma('faulhaber_bin_diag_term',[g,x,h],[P(x,g,h)],BinTerm(g,x,g,h),diagTerm)
const fullBin=apply('faulhaber_bin_sum_snoc',[g,x,g,U,h],['hyp',apply('faulhaber_bin_diag_term',[g,x,h])])
const eBin=invoke([z],[BinSum(g,x,s(g),z)],P(s(x),g,z),[add(U,h)],[fullBin],spec(j,all(z,imp(BinSum(j,x,s(j),z),P(s(x),j,z))),g,use('faulhaber_bin_sum_power',x)))
lemma('faulhaber_bin_prefix_power',[g,x,U,h],[BinSum(g,x,g,U),P(x,g,h)],P(s(x),g,add(U,h)),eBin)
const pNext=apply('faulhaber_polyterm_value',[A,B,m,s(x),i,g,c,d,add(U,h),Y],['hyp','hyp','hyp',apply('faulhaber_bin_prefix_power',[g,x,U,h]),'hyp'])
const pOld=apply('faulhaber_polyterm_value',[A,B,m,x,i,g,c,d,h,X])
const rowTail=apply('faulhaber_pm_row_tail',[A,B,m,x,i,g,Z,W])
const rowV=apply('faulhaber_pm_row_value',[A,B,m,x,i,g,c,d,W,U])
const rowDiff=via(mul(mul(c,d),add(U,h)),pNext,add(mul(mul(c,d),h),mul(mul(c,d),U)),'ring',add(X,W),rw(mul(mul(c,d),h),X,sym(pOld),rw(mul(mul(c,d),U),W,sym(rowV),'ring')),rw(W,Z,sym(rowTail),'ring'))
lemma('faulhaber_pm_row_difference',[A,B,m,x,i,X,Y,Z],[lt(i,m),PolyTerm(A,B,m,x,i,X),PolyTerm(A,B,m,s(x),i,Y),PMRow(A,B,m,x,i,m,Z)],eq(Y,add(X,Z)),
 readSub(m,i,g,have(eq(add(i,g),m),subEq(m,i,g,weaken(i,m,'hyp')),readChoose(m,i,c,obtain(d,entry(A,B,i,d),readEntry(A,B,i),readPower(x,g,h,obtain(U,BinSum(g,x,g,U),use('faulhaber_bin_sum_total',g,x,g),obtain(W,PMRow(A,B,m,x,i,g,W),use('faulhaber_pm_row_total',A,B,m,x,i,g),rowDiff))))))))
const poly=(A,B,m,x)=>(i,z)=>PolyTerm(A,B,m,x,i,z)
const rgs=[{name:'faulhaber_poly',params:[A,B,m,s(x)],term:poly(A,B,m,s(x))},{name:'faulhaber_poly',params:[A,B,m,x],term:poly(A,B,m,x)},{name:'faulhaber_pm_rows',params:[A,B,m,x,m],term:(i,z)=>PMRow(A,B,m,x,i,m,z)}]
linearSumLaw('faulhaber_pm_rows_difference_fold',[A,B,m,x],rgs,z=>z[0],z=>add(z[1],z[2]))
const ppL=L=>{const [i,Y,X,Z]=vars('index Y X Z');return every([i,Y,X,Z],impl(lt(i,L),PolyTerm(A,B,m,s(x),i,Y),PolyTerm(A,B,m,x,i,X),PMRow(A,B,m,x,i,m,Z),eq(Y,add(X,Z))))}
const newPoints=vars('point i new old row');const ppoint=gens(newPoints.slice(1),intros(4,apply('faulhaber_pm_row_difference',[A,B,m,x,newPoints[1],newPoints[3],newPoints[2],newPoints[4]])))
const [XL,YL,ZL]=vars('old new row');
// Fix the order of the universally quantified fold result: new,old,row.
const foldDiff2=invoke([YL,XL,ZL],[Poly(A,B,m,s(x),m,YL),Poly(A,B,m,x,m,XL),PMRows(A,B,m,x,m,m,ZL)],eq(YL,add(XL,ZL)),[Y,X,Z],['hyp','hyp','hyp'],mp(ppL(m),spec(LL,imp(ppL(LL),every([YL,XL,ZL],impl(Poly(A,B,m,s(x),LL,YL),Poly(A,B,m,x,LL,XL),PMRows(A,B,m,x,LL,m,ZL),eq(YL,add(XL,ZL))))),m,use('faulhaber_pm_rows_difference_fold',A,B,m,x)),ppoint))
lemma('faulhaber_pm_rows_difference',[A,B,m,x,X,Y,Z],[Poly(A,B,m,x,m,X),Poly(A,B,m,s(x),m,Y),PMRows(A,B,m,x,m,m,Z)],eq(Y,add(X,Z)),foldDiff2)
// Single nonzero top-degree column. Its finite sum on 0..p is exactly its value.
import {select} from '../tools/matrix.mjs'
const Indicator=(p,K,i,z)=>select(i,p,K,0,z)
const iterm=(p,K)=>(i,z)=>Indicator(p,K,i,z)
summation('faulhaber_indicator',[p,Fm],iterm(p,Fm),i=>apply('matrix_selector_total',[i,p,Fm,0]),(i,z,t)=>apply('matrix_selector',[i,p,Fm,0,z,t]))
const ISum=(p,K,l,z)=>sum(iterm(p,K),l,z)
const izero=mp(neg(eq(i,p)),right(imp(eq(i,p),eq(z,Fm))))
const prop0=L=>{const z=v('indicator sum');return imp(le(L,p),all(z,imp(ISum(p,Fm,L,z),eq(z,0))))}
const ib=intro(gen(z,intro(apply('faulhaber_indicator_zero',[p,Fm,z]))))
const iH=invoke([t],[ISum(p,Fm,l,t)],eq(t,0),[U],['hyp'],mp(le(l,p),'hyp',weaken(l,p,'hyp')))
const ist=intro(gen(z,intro(peel('faulhaber_indicator',[p,Fm],iterm(p,Fm),l,z,U,V,via(add(U,V),'hyp',rw(U,0,iH,rw(V,0,mp(neg(eq(l,p)),right(imp(eq(l,p),eq(V,Fm))),ne(l,p,'hyp')),'ring')))))))
lemma('faulhaber_indicator_before',[p,Fm],[],all(l,prop0(l)),induct(l,ib,ist))
const iz=invoke([t],[ISum(p,Fm,p,t)],eq(t,0),[U],['hyp'],mp(le(p,p),spec(l,prop0(l),p,use('faulhaber_indicator_before',p,Fm)),refl(p)))
lemma('faulhaber_indicator_full',[p,Fm,z],[ISum(p,Fm,s(p),z)],eq(z,Fm),peel('faulhaber_indicator',[p,Fm],iterm(p,Fm),p,z,U,V,via(add(U,V),'hyp',rw(U,0,iz,rw(V,Fm,mp(eq(p,p),left(imp(neg(eq(p,p)),eq(V,0))),'rfl'),'ring')))))
// For m=p+1 and j<m, only g=m-j=1 survives the signed Bernoulli convolution.
const M=s(n),K0=mul(mul(M,Fm),w)
const cv0=apply('faulhaber_pm_col_value',[A,B,M,x,j,g,c,d,U,R0]),cv1=apply('faulhaber_pm_col_value',[Cc,D,M,x,j,g,c,d,V,R1])
const tail0=apply('faulhaber_pm_col_tail',[A,B,M,x,j,g,X,U]),tail1=apply('faulhaber_pm_col_tail',[Cc,D,M,x,j,g,Y,V])
const [j0,X0,Y0]=vars('conv row X Y');const signed=invoke([j0,X0,Y0],[le(j0,M),USum(A,B,j0,j0,X0),USum(Cc,D,j0,j0,Y0)],and(imp(eq(j0,1),eq(X0,add(Y0,Fm))),imp(neg(eq(j0,1)),eq(X0,Y0))),[g,R0,R1],[witness(j,via(add(j,g),'ring','hyp')),'hyp','hyp'])
const gOne=addRightCan(j,n,1,via(M,rw(g,1,'hyp','hyp'),'ring')) // if wrong direction corrected below
const jEq=addRightCan(j,n,1,via(add(j,g),rw(g,1,'hyp','ring'),M,'hyp','ring'))
const cLast=via(add(n,1),apply('nat_choose_succ_self_right',[n,c],[change(t=>C(t,n,c),M,add(n,1),'ring',change(t=>C(M,t,c),j,n,'hyp','hyp'))]),'ring')
const pLast=samePower(x,n,d,w,change(t=>P(x,t,d),j,n,'hyp','hyp'),'hyp')
const goodZ=mp(eq(j,n),left(imp(neg(eq(j,n)),eq(z,0))), 'hyp')
const goodP=mp(eq(g,1),left(imp(neg(eq(g,1)),eq(R0,R1)),signed))
const goodEq=via(U,tail0,mul(mul(c,d),R0),cv0,mul(mul(c,d),add(R1,Fm)),rw(R0,add(R1,Fm),goodP,'ring'),add(mul(mul(c,d),R1),mul(mul(c,d),Fm)),'ring',add(V,K0),rw(mul(mul(c,d),R1),V,sym(cv1),rw(c,M,cLast,rw(d,w,pLast,'ring'))),rw(V,Y,sym(tail1),rw(K0,z,sym(goodZ),'ring')))
const badJ=intro(mp(eq(g,1),'hyp',addCan(g,1,n,via(add(j,g),rw(j,n,'hyp','ring'),M,'hyp','ring'))))
const badZ=mp(neg(eq(j,n)),right(imp(eq(j,n),eq(z,K0))),badJ)
const badP=mp(neg(eq(g,1)),right(imp(eq(g,1),eq(R0,add(R1,Fm))),signed))
const badEq=via(U,tail0,mul(mul(c,d),R0),cv0,mul(mul(c,d),R1),rw(R0,R1,badP,'ring'),V,sym(cv1),Y,sym(tail1),rw(z,0,badZ,'ring'))
const colAnswer=cases(eq(X,add(Y,z)),eq(g,1),have(eq(j,n),jEq,goodEq),badEq)
lemma('faulhaber_pm_col_difference',[A,B,Cc,D,n,x,j,Fm,w,X,Y,z],[lt(j,M),SignedConv(A,B,Cc,D,M,Fm),P(x,n,w),Indicator(n,K0,j,z),PMCol(A,B,M,x,j,M,X),PMCol(Cc,D,M,x,j,M,Y)],eq(X,add(Y,z)),
 readSub(M,j,g,have(eq(add(j,g),M),subEq(M,j,g,weaken(j,M,'hyp')),readChoose(M,j,c,readPower(x,j,d,obtain(R0,USum(A,B,g,g,R0),use('faulhaber_uniform_total',A,B,g,g),obtain(R1,USum(Cc,D,g,g,R1),use('faulhaber_uniform_total',Cc,D,g,g),obtain(U,PMCol(A,B,M,x,j,g,U),use('faulhaber_pm_col_total',A,B,M,x,j,g),obtain(V,PMCol(Cc,D,M,x,j,g,V),use('faulhaber_pm_col_total',Cc,D,M,x,j,g),colAnswer)))))))))
const cols=[{name:'faulhaber_pm_cols',params:[A,B,M,x,M],term:(j,z)=>PMCol(A,B,M,x,j,M,z)},{name:'faulhaber_pm_cols',params:[Cc,D,M,x,M],term:(j,z)=>PMCol(Cc,D,M,x,j,M,z)},{name:'faulhaber_indicator',params:[n,K0],term:iterm(n,K0)}]
linearSumLaw('faulhaber_pm_cols_difference_fold',[A,B,Cc,D,n,x,Fm,w],cols,z=>z[0],z=>add(z[1],z[2]))
const ppCol=L=>{const [j,X,Y,z]=vars('j X Y z');return every([j,X,Y,z],impl(lt(j,L),PMCol(A,B,M,x,j,M,X),PMCol(Cc,D,M,x,j,M,Y),Indicator(n,K0,j,z),eq(X,add(Y,z))))}
const ppV=vars('j u v z'),cpProof=gens(ppV,intros(4,apply('faulhaber_pm_col_difference',[A,B,Cc,D,n,x,ppV[0],Fm,w,...ppV.slice(1)])))
const vvv=vars('X Y Z'),cHS=(L,v)=>[PMCols(A,B,M,x,M,L,v[0]),PMCols(Cc,D,M,x,M,L,v[1]),ISum(n,K0,L,v[2])],cRes=v=>eq(v[0],add(v[1],v[2]))
const cFold=invoke(vvv,cHS(M,vvv),cRes(vvv),[X,Y,Z],['hyp','hyp','hyp'],mp(ppCol(M),spec(LL,imp(ppCol(LL),every(vvv,impl(...cHS(LL,vvv),cRes(vvv)))),M,use('faulhaber_pm_cols_difference_fold',A,B,Cc,D,n,x,Fm,w)),cpProof))
lemma('faulhaber_pm_cols_difference',[A,B,Cc,D,n,x,Fm,w,X,Y],[SignedConv(A,B,Cc,D,M,Fm),P(x,n,w),PMCols(A,B,M,x,M,M,X),PMCols(Cc,D,M,x,M,M,Y)],eq(X,add(Y,K0)),obtain(Z,ISum(n,K0,M,Z),use('faulhaber_indicator_total',n,K0,M),via(add(Y,Z),cFold,rw(Z,K0,apply('faulhaber_indicator_full',[n,K0,Z]),'ring'))))
// Complete polynomial difference from actual row expansion and column balance through Fubini.
const [X1,Y1,U1,V1]=vars('rowP rowN colP colN')
const ff=(A,B,U,V)=>{let [m0,u0,v0]=vars('m u v');return invoke([u0,v0],[PMRows(A,B,M,x,M,M,u0),PMCols(A,B,M,x,M,M,v0)],eq(u0,v0),[U,V],['hyp','hyp'],spec(m0,every([u0,v0],impl(PMRows(A,B,M,x,m0,M,u0),PMCols(A,B,M,x,m0,M,v0),eq(u0,v0))),M,use('faulhaber_pm_fubini',A,B,M,x,M)))}
const rowP=apply('faulhaber_pm_rows_difference',[A,B,M,x,U,X,X1]),rowN=apply('faulhaber_pm_rows_difference',[Cc,D,M,x,V,Y,Y1])
const colDiff=apply('faulhaber_pm_cols_difference',[A,B,Cc,D,n,x,Fm,w,U1,V1])
const finalEq=via(add(add(U,X1),V),rw(X,add(U,X1),rowP,'ring'),add(add(U,U1),V),rw(X1,U1,ff(A,B,X1,U1),'ring'),add(add(U,add(V1,K0)),V),rw(U1,add(V1,K0),colDiff,'ring'),add(add(add(V,Y1),U),K0),rw(V1,Y1,sym(ff(Cc,D,Y1,V1)),'ring'),rw(add(V,Y1),Y,sym(rowN),'ring'))
lemma('faulhaber_discrete_difference',[A,B,Cc,D,n,Fm],[SignedConv(A,B,Cc,D,M,Fm)],Difference(A,B,Cc,D,n,Fm),
 gens([x,U,V,X,Y,w],intros(5,obtain(X1,PMRows(A,B,M,x,M,M,X1),use('faulhaber_pm_rows_total',A,B,M,x,M,M),obtain(Y1,PMRows(Cc,D,M,x,M,M,Y1),use('faulhaber_pm_rows_total',Cc,D,M,x,M,M),obtain(U1,PMCols(A,B,M,x,M,M,U1),use('faulhaber_pm_cols_total',A,B,M,x,M,M),obtain(V1,PMCols(Cc,D,M,x,M,M,V1),use('faulhaber_pm_cols_total',Cc,D,M,x,M,M),finalEq)))))))
