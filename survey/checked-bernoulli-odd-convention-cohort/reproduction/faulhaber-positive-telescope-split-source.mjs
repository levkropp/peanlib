import {PolyTerm,Poly} from './faulhaber-telescope.mjs'
import {BinTerm,BinSum,binTerm} from './faulhaber-binexp.mjs'
import {UTerm,USum,Uniform,UniformConv} from './faulhaber-uniform.mjs'
import {PMTerm,PMCol,PMRow,PMRows,PMCols} from './faulhaber-poly-difference.mjs'
import {linearSumLaw} from './faulhaber-fold-laws.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,succLe,plusLt,posSucc} from '../tools/order.mjs'
import {choose as C,power as P,sub as Sub} from '../tools/graphs.mjs'
import {readPower,samePower} from '../tools/recursion.mjs'
import {readChoose} from '../tools/pascal.mjs'
import {sameChoose,firstChoose} from '../tools/choose.mjs'
import {readSub} from '../tools/log-division.mjs'
import {subEq} from '../tools/truncated.mjs'
import {addRightCan} from '../tools/divisibility.mjs'
import {sum,summation,peel,uniqueSum} from '../tools/sums.mjs'
const [A,B,Cc,D,n,p,x,j,i,g,c,d,a,b,z,t,w,U,V,X,Y,R,S,Fm,h,k,L,W,Z]=vars('A B C D n p x j i g c d a b z t w U V X Y R S Fm h k L W Z')
const M=s(p),K=mul(M,Fm)
const fields=[C(p,j,a),P(x,j,b),eq(z,mul(a,b))]
const [i0,X0,Y0]=vars('i0 X0 Y0');const conv=invoke([i0,X0,Y0],[le(i0,M),USum(A,B,i0,i0,X0),USum(Cc,D,i0,i0,Y0)],eq(X0,add(Y0,mul(i0,Fm))),[g,R,S],[witness(j,via(add(j,g),'ring','hyp')),'hyp','hyp'])
const cf=apply('nat_choose_mul_succ_eq',[p,j,a,c,g],['hyp',change(t=>C(t,j,c),M,add(p,1),'ring','hyp'),change(t=>Sub(t,j,g),M,add(p,1),'ring','hyp')])
const chooseScale=via(mul(a,add(p,1)),sym(cf),'ring')
const pw=samePower(x,j,d,b)
const uv=apply('faulhaber_pm_col_value',[A,B,M,x,j,g,c,d,U,R]),vv=apply('faulhaber_pm_col_value',[Cc,D,M,x,j,g,c,d,V,S])
const tail0=apply('faulhaber_pm_col_tail',[A,B,M,x,j,g,X,U]),tail1=apply('faulhaber_pm_col_tail',[Cc,D,M,x,j,g,Y,V])
const columnEq=via(U,tail0,mul(mul(c,d),R),uv,mul(mul(c,d),add(S,mul(g,Fm))),rw(R,add(S,mul(g,Fm)),conv,'ring'),add(mul(mul(c,d),S),mul(mul(mul(c,g),d),Fm)),'ring',add(V,mul(mul(mul(M,a),b),Fm)),rw(mul(mul(c,d),S),V,sym(vv),rw(mul(c,g),mul(M,a),via(mul(a,M),chooseScale,'ring'),rw(d,b,pw,'ring'))),add(V,mul(K,mul(a,b))),'ring',rw(V,Y,sym(tail1),rw(mul(a,b),z,sym(),'ring')))
lemma('faulhaber_positive_col_difference',[A,B,Cc,D,p,x,j,Fm,X,Y,z],[lt(j,M),UniformConv(A,B,Cc,D,M,Fm),BinTerm(p,x,j,z),PMCol(A,B,M,x,j,M,X),PMCol(Cc,D,M,x,j,M,Y)],eq(X,add(Y,mul(K,z))),
 readSub(M,j,g,have(eq(add(j,g),M),subEq(M,j,g,weaken(j,M,'hyp')),readChoose(M,j,c,readPower(x,j,d,obtainAll([a,b],conj(...fields),'hyp',unpack(fields,'hyp',obtain(R,USum(A,B,g,g,R),use('faulhaber_uniform_total',A,B,g,g),obtain(S,USum(Cc,D,g,g,S),use('faulhaber_uniform_total',Cc,D,g,g),obtain(U,PMCol(A,B,M,x,j,g,U),use('faulhaber_pm_col_total',A,B,M,x,j,g),obtain(V,PMCol(Cc,D,M,x,j,g,V),use('faulhaber_pm_col_total',Cc,D,M,x,j,g),columnEq)))))))))))
const cgs=[{name:'faulhaber_pm_cols',params:[A,B,M,x,M],term:(j,z)=>PMCol(A,B,M,x,j,M,z)},{name:'faulhaber_pm_cols',params:[Cc,D,M,x,M],term:(j,z)=>PMCol(Cc,D,M,x,j,M,z)},{name:'faulhaber_bin_sum',params:[p,x],term:binTerm(p,x)}]
linearSumLaw('faulhaber_positive_cols_fold',[A,B,Cc,D,p,x,Fm],cgs,z=>z[0],z=>add(z[1],mul(K,z[2])))
const pt=L=>{const [j,X,Y,z]=vars('j X Y z');return every([j,X,Y,z],impl(lt(j,L),PMCol(A,B,M,x,j,M,X),PMCol(Cc,D,M,x,j,M,Y),BinTerm(p,x,j,z),eq(X,add(Y,mul(K,z)))))} 
const pts=vars('j X Y z'),point=gens(pts,intros(4,apply('faulhaber_positive_col_difference',[A,B,Cc,D,p,x,pts[0],Fm,...pts.slice(1)])))
const [LL,XX,YY,ZZ]=vars('length X Y Z'),vec=[XX,YY,ZZ];const hs=(l,v)=>[PMCols(A,B,M,x,M,l,v[0]),PMCols(Cc,D,M,x,M,l,v[1]),BinSum(p,x,l,v[2])],res=v=>eq(v[0],add(v[1],mul(K,v[2])))
const colFold=invoke(vec,hs(M,vec),res(vec),[X,Y,Z],['hyp','hyp','hyp'],mp(pt(M),spec(LL,imp(pt(LL),every(vec,impl(...hs(LL,vec),res(vec)))),M,use('faulhaber_positive_cols_fold',A,B,Cc,D,p,x,Fm)),point))
const bin=invoke([z],[BinSum(p,x,M,z)],P(s(x),p,z),[Z],['hyp'],spec(i,all(z,imp(BinSum(i,x,s(i),z),P(s(x),i,z))),p,use('faulhaber_bin_sum_power',x)))
const powEq=samePower(s(x),p,Z,w,bin,'hyp')
lemma('faulhaber_positive_cols_difference',[A,B,Cc,D,p,x,Fm,w,X,Y],[UniformConv(A,B,Cc,D,M,Fm),P(s(x),p,w),PMCols(A,B,M,x,M,M,X),PMCols(Cc,D,M,x,M,M,Y)],eq(X,add(Y,mul(K,w))),obtain(Z,BinSum(p,x,M,Z),use('faulhaber_bin_sum_total',p,x,M),via(add(Y,mul(K,Z)),colFold,rw(Z,w,powEq,'ring'))))
export const PositiveDifference=(A,B,Cc,D,p,Fm)=>{const [x,U,V,X,Y,w]=vars('n p0 n0 p1 n1 power');return every([x,U,V,X,Y,w],impl(Poly(A,B,s(p),x,s(p),U),Poly(Cc,D,s(p),x,s(p),V),Poly(A,B,s(p),s(x),s(p),X),Poly(Cc,D,s(p),s(x),s(p),Y),P(s(x),p,w),eq(add(X,V),add(add(Y,U),mul(mul(s(p),Fm),w)))))} 
const [X1,Y1,U1,V1]=vars('rowP rowN colP colN')
const ff=(A,B,U,V)=>{let [m0,u0,v0]=vars('m u v');return invoke([u0,v0],[PMRows(A,B,M,x,M,M,u0),PMCols(A,B,M,x,M,M,v0)],eq(u0,v0),[U,V],['hyp','hyp'],spec(m0,every([u0,v0],impl(PMRows(A,B,M,x,m0,M,u0),PMCols(A,B,M,x,m0,M,v0),eq(u0,v0))),M,use('faulhaber_pm_fubini',A,B,M,x,M)))}
const rowP=apply('faulhaber_pm_rows_difference',[A,B,M,x,U,X,X1]),rowN=apply('faulhaber_pm_rows_difference',[Cc,D,M,x,V,Y,Y1])
const colDiff=apply('faulhaber_positive_cols_difference',[A,B,Cc,D,p,x,Fm,w,U1,V1])
const finalEq=via(add(add(U,X1),V),rw(X,add(U,X1),rowP,'ring'),add(add(U,U1),V),rw(X1,U1,ff(A,B,X1,U1),'ring'),add(add(U,add(V1,mul(K,w))),V),rw(U1,add(V1,mul(K,w)),colDiff,'ring'),add(add(add(V,Y1),U),mul(K,w)),rw(V1,Y1,sym(ff(Cc,D,Y1,V1)),'ring'),rw(add(V,Y1),Y,sym(rowN),'ring'))
lemma('faulhaber_positive_discrete_difference',[A,B,Cc,D,p,Fm],[UniformConv(A,B,Cc,D,M,Fm)],PositiveDifference(A,B,Cc,D,p,Fm),
 gens([x,U,V,X,Y,w],intros(5,obtain(X1,PMRows(A,B,M,x,M,M,X1),use('faulhaber_pm_rows_total',A,B,M,x,M,M),obtain(Y1,PMRows(Cc,D,M,x,M,M,Y1),use('faulhaber_pm_rows_total',Cc,D,M,x,M,M),obtain(U1,PMCols(A,B,M,x,M,M,U1),use('faulhaber_pm_cols_total',A,B,M,x,M,M),obtain(V1,PMCols(Cc,D,M,x,M,M,V1),use('faulhaber_pm_cols_total',Cc,D,M,x,M,M),finalEq)))))))
// Identical first-order telescope except for the successor power term, preserving all p=0 branches.
const powerTerm=p=>(i,z)=>P(s(i),p,z)
summation('faulhaber_positive_powers',[p],powerTerm(p),i=>readPower(s(i),p,z,witness(z,'hyp')),(i,z,t)=>samePower(s(i),p,z,t))
export const PositivePowerSum=(p,n,z)=>sum(powerTerm(p),n,z)
const Pos=(n,z)=>Poly(A,B,M,n,M,z),Neg=(n,z)=>Poly(Cc,D,M,n,M,z)
const prop=n=>{const [X,Y,S]=vars('pos neg sum');return every([X,Y,S],impl(Pos(n,X),Neg(n,Y),PositivePowerSum(p,n,S),eq(X,add(Y,mul(K,S)))))}
const zeroPoly=(A,B,X)=>{const [L,z]=vars('L z');return invoke([z],[Poly(A,B,M,0,M,z)],eq(z,0),[X],['hyp'],mp(le(M,M),spec(L,imp(le(L,M),all(z,imp(Poly(A,B,M,0,L,z),eq(z,0)))),M,use('faulhaber_polynomial_zero',A,B,M)),refl(M)))}
const base=gens([X,Y,S],intros(3,via(0,zeroPoly(A,B,X),rw(Y,0,zeroPoly(Cc,D,Y),rw(S,0,apply('faulhaber_positive_powers_zero',[p,S]),'ring')))))
const [a0,b0,c0,d0,e0,f0]=vars('a b c d e f');const prev=invoke([a0,b0,c0],[Pos(n,a0),Neg(n,b0),PositivePowerSum(p,n,c0)],eq(a0,add(b0,mul(K,c0))),[U,V,R])
const dd=invoke([a0,b0,c0,d0,e0,f0],[Pos(a0,b0),Neg(a0,c0),Pos(s(a0),d0),Neg(s(a0),e0),P(s(a0),p,f0)],eq(add(d0,c0),add(add(e0,b0),mul(K,f0))),[n,U,V,X,Y,W])
const merged=via(add(add(Y,U),mul(K,W)),dd,add(add(Y,add(V,mul(K,R))),mul(K,W)),rw(U,add(V,mul(K,R)),prev,'ring'),add(add(Y,mul(K,add(R,W))),V),'ring',rw(add(R,W),S,sym(),'ring'))
const solve=addRightCan(X,add(Y,mul(K,S)),V,merged)
const step=gens([X,Y,S],intros(3,peel('faulhaber_positive_powers',[p],powerTerm(p),n,S,R,W,obtain(U,Pos(n,U),use('faulhaber_poly_total',A,B,M,n,M),obtain(V,Neg(n,V),use('faulhaber_poly_total',Cc,D,M,n,M),solve)))))
lemma('faulhaber_positive_telescope_base',[A,B,Cc,D,p,Fm],[],prop(0),base)
lemma('faulhaber_positive_telescope_step',[A,B,Cc,D,p,Fm,n],[PositiveDifference(A,B,Cc,D,p,Fm),prop(n)],prop(s(n)),step)
lemma('faulhaber_positive_telescope',[A,B,Cc,D,p,Fm],[PositiveDifference(A,B,Cc,D,p,Fm)],all(n,prop(n)),induct(n,apply('faulhaber_positive_telescope_base',[A,B,Cc,D,p,Fm]),apply('faulhaber_positive_telescope_step',[A,B,Cc,D,p,Fm,n])))
const terms=(n,X,Y,S)=>[Poly(A,B,M,n,M,X),Poly(Cc,D,M,n,M,Y),PositivePowerSum(p,n,S),eq(X,add(Y,mul(K,S)))]
const [N,x0,y0,z0]=vars('n x y z')
const tProof=invoke([x0,y0,z0],terms(n,x0,y0,z0).slice(0,3),terms(n,x0,y0,z0)[3],[X,Y,S],['hyp','hyp','hyp'],spec(N,every([x0,y0,z0],impl(...terms(N,x0,y0,z0))),n,apply('faulhaber_positive_telescope',[A,B,Cc,D,p,Fm],[apply('faulhaber_positive_discrete_difference',[A,B,Cc,D,p,Fm],[apply('faulhaber_uniform_conv_project',[M,Fm,A,B,Cc,D])])])) )
const inner=gen(n,obtain(X,Poly(A,B,M,n,M,X),use('faulhaber_poly_total',A,B,M,n,M),obtain(Y,Poly(Cc,D,M,n,M,Y),use('faulhaber_poly_total',Cc,D,M,n,M),obtain(S,PositivePowerSum(p,n,S),use('faulhaber_positive_powers_total',p,n),witnesses([X,Y,S],pack('hyp','hyp','hyp',tProof))))))
const target=exists([Fm,A,B,Cc,D],and(Uniform(M,Fm,A,B,Cc,D),all(n,exists([X,Y,S],conj(...terms(n,X,Y,S))))))
lemma('faulhaber_positive_full',[p],[],target,obtainAll([Fm,A,B,Cc,D],Uniform(M,Fm,A,B,Cc,D),apply('faulhaber_uniform_bundle_total',[M]),witnesses([Fm,A,B,Cc,D],both('hyp',inner))))
