import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,congr,lemma,apply,use,have,spec,invoke,induct,absurd,cases,gap,entries,request,lower} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelMulLt,posSucc,posMul} from '../tools/order.mjs'
import {pos,addCan} from '../tools/divisibility.mjs'
import {sq,sqLE} from '../tools/sqrt.mjs'
import {division} from '../tools/graphs.mjs'
import '../tools/division.mjs'
import {entry} from '../tools/sequence.mjs'
import {mapsInto,injective} from '../tools/finite.mjs'
import {readEntry} from '../tools/entry.mjs'
import {valid,readValid,tabulate,tabulated,realize,totalOn} from '../tools/tabulate.mjs'
const [a,b,n,m,i,j,z,w,p,q,r,t,k,u,vv0,h]=vars('code stride length bound i j value aux p q r t k u v h')
const dup=(a,b,n)=>{const [i,j,z]=vars('small large value');return exists([i,j,z],conj(lt(i,j),lt(j,n),entry(a,b,i,z),entry(a,b,j,z)))}
const dupAt=(i,j,z,p,q,r,t)=>witnesses([i,j,z],pack(p,q,r,t))
const neqInj=cases(eq(i,j),le(i,j),
 absurd(mp(dup(a,b,n),'hyp',dupAt(i,j,z,strict(i,j),'hyp','hyp','hyp'))),
 absurd(mp(dup(a,b,n),'hyp',dupAt(j,i,z,notLe(i,j),'hyp','hyp','hyp'))))
const sizeF=M=>{const [n,a,b]=vars('count array stride');return every([n,a,b],impl(mapsInto(a,b,n,M),injective(a,b,n),le(n,M)))}
const [n0,a0,b0,m0]=vars('n a b m')
const sizeBound=invoke([n0,a0,b0],[mapsInto(a0,b0,n0,m),injective(a0,b0,n0)],le(n0,m),[n,a,b],['hyp','hyp'],spec(m0,sizeF(m0),m,use('finite_injection_size')))
const injFromNo=gens([i,j,z],intros(4,cases(eq(i,j),eq(i,j),'hyp',neqInj)))
lemma('pell_finite_duplicate',[a,b,n,m],[mapsInto(a,b,n,m),lt(m,n)],dup(a,b,n),
 ['dne',intro(have(injective(a,b,n),injFromNo,absurd(conflict(m,n,'hyp',sizeBound))))])
const [N,A,I,B,Q,R,S,Q1,Q2,S1,S2,Lx,Ly]=vars('N scaled i bucket quotient remainder tail q1 q2 s1 s2 x y')
const L=mul(N,N)
const bucketEq=(i,b,q,s)=>eq(add(add(mul(L,q),mul(N,b)),s),mul(A,i))
const bucket=(i,b)=>{const [q,s]=vars('quotient tail');return and(lt(b,N),exists([q,s],and(lt(s,N),bucketEq(i,b,q,s))))}
const lPos=posMul(N,N,'hyp','hyp')
const rDiv=division(mul(A,I),L,Q,R),sDiv=division(R,N,B,S)
const lLeR=trans(L,mul(N,B),R,times(N,N,N,B,refl(N),'hyp'),witness(S,'hyp'))
const bLt=notLe(N,B,intro(conflict(R,L,'hyp',lLeR)))
const eqB=via(add(mul(L,Q),add(mul(N,B),S)),'ring',add(mul(L,Q),R),congr(t,add(mul(L,Q),t),add(mul(N,B),S),R,'hyp'),'hyp')
lemma('pell_bucket_total',[N,A,I],[lt(0,N)],ex(B,bucket(I,B)),
 obtainAll([Q,R],rDiv,apply('division_total',[mul(A,I),L],[lPos]),unpack(rDiv.slice(1),'hyp',
 obtainAll([B,S],sDiv,apply('division_total',[R,N]),unpack(sDiv.slice(1),'hyp',
 witness(B,both(bLt,witnesses([Q,S],both('hyp',eqB)))))))))
const P=(i,b)=>bucket(i,b)
tabulate('pell_bucket_table',[N,A],P)
const [code,stride,I1,I2,BB]=vars('table stride i1 i2 bucket')
const valMap=valid(P,code,stride,s(N))
const mapped=gens([i,z],intros(2,left(P(i,z)[2],readValid(P,code,stride,s(N),i,z))))
const total=gen(i,intro(apply('pell_bucket_total',[N,A,i])))
const duplicate=apply('pell_finite_duplicate',[code,stride,s(N),N], [mapped,refl(s(N))])
const bi1=readValid(P,code,stride,s(N),I1,BB,ltLe(I1,I2,s(N),'hyp',weaken(I2,s(N),'hyp')),'hyp')
const bi2=readValid(P,code,stride,s(N),I2,BB)
const extract=i=>{const [q,s]=vars('q s');return exists([q,s],and(lt(s,N),bucketEq(i,BB,q,s)))}
const dupParts=[lt(I1,I2),lt(I2,s(N)),entry(code,stride,I1,BB),entry(code,stride,I2,BB)]
const Duplicated=conj(lt(I1,I2),lt(I2,s(N)),lt(S1,N),lt(S2,N),bucketEq(I1,BB,Q1,S1),bucketEq(I2,BB,Q2,S2))
const doubleBucket=unpack(dupParts,'hyp',
 obtainAll([Q1,S1],and(lt(S1,N),bucketEq(I1,BB,Q1,S1)),right(lt(BB,N),bi1),unpack([lt(S1,N),bucketEq(I1,BB,Q1,S1)],'hyp',
 obtainAll([Q2,S2],and(lt(S2,N),bucketEq(I2,BB,Q2,S2)),right(lt(BB,N),bi2),unpack([lt(S2,N),bucketEq(I2,BB,Q2,S2)],'hyp',
 witnesses([I1,I2,BB,Q1,Q2,S1,S2],pack('hyp','hyp','hyp','hyp','hyp','hyp')))))))
lemma('pell_bucket_duplicate',[N,A],[lt(0,N)],exists([I1,I2,BB,Q1,Q2,S1,S2],Duplicated),
 obtainAll([code,stride],valMap,tabulated('pell_bucket_table',[N,A],P,s(N),total),
 obtainAll([I1,I2,BB],conj(...dupParts),duplicate,doubleBucket)))
const gapY=eq(add(I1,Ly),I2),qGap=eq(add(Q1,Lx),Q2)
const K=mul(N,BB),xi=add(add(mul(L,Q1),K),S1),xj=add(add(mul(L,Q2),K),S2)
const leII=weaken(I1,I2,'hyp')
const leProd=times(A,A,I1,I2,refl(A),leII)
const oneLeN='hyp' // lt(0,N) expands to 1≤N
const NLeL=convert(N,L,mul(1,N),mul(N,N),times(1,N,N,N,oneLeN,refl(N)))
const s2LtL=ltLe(S2,N,L,'hyp',NLeL)
const xjLt=convert(s(xj),add(add(mul(L,Q2),K),L),s(add(S2,add(mul(L,Q2),K))),add(L,add(mul(L,Q2),K)),plusLt(S2,L,add(mul(L,Q2),K),add(mul(L,Q2),K),s2LtL,refl(add(mul(L,Q2),K))))
const upperQ=convert(add(add(mul(L,Q2),K),L),add(mul(L,Q1),K),add(mul(L,s(Q2)),K),add(mul(L,Q1),K),plus(mul(L,s(Q2)),mul(L,Q1),K,K,times(L,L,s(Q2),Q1,refl(L),'hyp'),refl(K)))
const lowerX=witness(S1,'rfl')
const reverseQ=convert(s(mul(A,I2)),mul(A,I1),s(xj),xi,
 ltLe(xj,add(add(mul(L,Q2),K),L),xi,xjLt,trans(add(add(mul(L,Q2),K),L),add(mul(L,Q1),K),xi,upperQ,lowerX)),rw(xj,mul(A,I2),'hyp','ring'),'hyp')
const qLe=notLt(Q2,Q1,intro(conflict(mul(A,I2),mul(A,I1),reverseQ,leProd)))
const yLe=trans(Ly,I2,N,witness(I1,via(add(I1,Ly),'ring','hyp')),unsucc(I2,N,'hyp'))
const sumEq=via(add(xi,mul(A,Ly)),'ring',add(mul(A,I1),mul(A,Ly)),congr(t,add(t,mul(A,Ly)),xi,mul(A,I1),'hyp'),
 mul(A,I2),rw(I2,add(I1,Ly),sym(),'ring'),sym()) // eq(add(xi,A*y), xj)
const cancelK=addCan(add(mul(L,Lx),S2),add(mul(A,Ly),S1),add(mul(L,Q1),K),
 via(xj,rw(Q2,add(Q1,Lx),sym(),'ring'),add(xi,mul(A,Ly)),sym(sumEq),'ring'))
const approxTarget=conj(lt(0,Ly),le(Ly,N),lt(S2,N),lt(S1,N),eq(add(mul(L,Lx),S2),add(mul(A,Ly),S1)))
lemma('pell_positive_gap',[I1,I2],[lt(I1,I2)],ex(Ly,and(lt(0,Ly),gapY)),
 obtain(k,eq(add(s(I1),k),I2),'hyp',witness(s(k),both(posSucc(k),via(add(s(I1),k),'ring','hyp')))))
const diffOutput=obtain(Ly,and(lt(0,Ly),gapY),apply('pell_positive_gap',[I1,I2]),unpack([lt(0,Ly),gapY],'hyp',
 obtain(Lx,qGap,qLe,witnesses([Lx,Ly,S2,S1],pack('hyp',yLe,'hyp','hyp',cancelK)))))
lemma('pell_dirichlet_scaled',[N,A],[lt(0,N)],exists([Lx,Ly,S2,S1],approxTarget),
 obtainAll([I1,I2,BB,Q1,Q2,S1,S2],Duplicated,apply('pell_bucket_duplicate',[N,A]),unpack([lt(I1,I2),lt(I2,s(N)),lt(S1,N),lt(S2,N),bucketEq(I1,BB,Q1,S1),bucketEq(I2,BB,Q2,S2)],'hyp',diffOutput)))
