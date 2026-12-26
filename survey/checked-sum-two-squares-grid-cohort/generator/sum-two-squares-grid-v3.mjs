import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {divides as dvd,entry} from '../tools/sequence.mjs'
import {division as D,modEq as M,sqrt as S} from '../tools/graphs.mjs'
import {mtrans,msym,changeM} from '../tools/modular.mjs'
import {tabulate,tabulated,valid,readValid} from '../tools/tabulate.mjs'
import {mapsInto,injective,inj} from '../tools/finite.mjs'
import {readRoot,sqLE,lowerRoot,upperRoot} from '../tools/sqrt.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [n,t,k,a,b,c,d,x,y,i,j,z,A,B,u,w,q,r]=vars('n t k a b c d x y i j z code stride u w q r')
const sq=x=>mul(x,x),sum=(x,y)=>add(sq(x),sq(y)),neg1=M(n,add(sq(t),1),0)
const norm=M(n,sum(x,y),0),T=mul(t,y),squareEq=M(n,sq(x),sq(T))
const shift=(a,b)=>add(a,mul(t,b)),ModAB=M(n,shift(a,b),shift(c,d))
const madd=(a,b,c,d,p,q)=>apply('nat_mod_eq_add',[n,a,b,c,d],[p,q])
const mscale=(a,b,k,p)=>apply('nat_mod_eq_mul_right',[n,a,b,k],[p])
const mcancel=(a,b,k,p)=>apply('nat_mod_eq_add_left_cancel_prime',[n,a,b,k],[p])
const self=(a)=>use('nat_mod_eq_refl',n,a)
lemma('s2s_mod_square_norm',[n,t,x,y],[neg1,squareEq],norm,
mtrans(n,sum(x,y),add(sq(T),sq(y)),0,madd(sq(x),sq(T),sq(y),sq(y),'hyp',self(sq(y))),
changeM(n,add(sq(T),sq(y)),0,mul(add(sq(t),1),sq(y)),mul(0,sq(y)),mscale(add(sq(t),1),0,sq(y),'hyp'))))
lemma('s2s_mod_norm_same',[n,t,x,y],[neg1,M(n,x,T)],norm,
apply('s2s_mod_square_norm',[n,t,x,y],['hyp',apply('nat_mod_eq_mul',[n,x,T,x,T])]))
const oppositeSum=M(n,add(x,T),0),cross=mul(x,T)
const zeroX=changeM(n,add(cross,sq(x)),0,mul(add(x,T),x),mul(0,x),mscale(add(x,T),0,x,'hyp'))
const zeroT=changeM(n,add(cross,sq(T)),0,mul(add(x,T),T),mul(0,T),mscale(add(x,T),0,T,'hyp'))
lemma('s2s_mod_norm_opposite',[n,t,x,y],[neg1,oppositeSum],norm,
apply('s2s_mod_square_norm',[n,t,x,y],['hyp',mcancel(sq(x),sq(T),cross,mtrans(n,add(cross,sq(x)),0,add(cross,sq(T)),zeroX,msym(n,add(cross,sq(T)),0,zeroT)))]))
const eqGap=(a,b,x)=>eq(add(a,x),b)
const sameSide=(a,b,c,d)=>apply('s2s_mod_norm_opposite',[n,t,x,y],['hyp',msym(n,0,add(x,T),mcancel(0,add(x,T),shift(a,b),
changeM(n,add(shift(a,b),0),add(shift(a,b),add(x,T)),shift(a,b),shift(c,d),'hyp','ring',
sym(via(shift(add(a,x),add(b,y)),'ring',rw(add(a,x),c,'hyp',rw(add(b,y),d,'hyp')))))))])
const crossSide=(a,b,c,d)=>apply('s2s_mod_norm_same',[n,t,x,y],['hyp',msym(n,T,x,mcancel(T,x,shift(a,d),
changeM(n,add(shift(a,d),T),add(shift(a,d),x),shift(a,b),shift(c,d),'hyp',
sym(via(shift(a,add(d,y)),'ring',rw(add(d,y),b,'hyp'))),
sym(via(shift(add(a,x),d),'ring',rw(add(a,x),c,'hyp'))))))])
lemma('s2s_mod_diff_11',[n,t,a,b,c,d,x,y],[neg1,ModAB,eqGap(a,c,x),eqGap(b,d,y)],norm,sameSide(a,b,c,d))
lemma('s2s_mod_diff_12',[n,t,a,b,c,d,x,y],[neg1,ModAB,eqGap(a,c,x),eqGap(d,b,y)],norm,crossSide(a,b,c,d))
lemma('s2s_mod_diff_21',[n,t,a,b,c,d,x,y],[neg1,ModAB,eqGap(c,a,x),eqGap(b,d,y)],norm,
apply('s2s_mod_diff_12',[n,t,c,d,a,b,x,y],['hyp',msym(n,shift(a,b),shift(c,d)),'hyp','hyp']))
lemma('s2s_mod_diff_22',[n,t,a,b,c,d,x,y],[neg1,ModAB,eqGap(c,a,x),eqGap(d,b,y)],norm,
apply('s2s_mod_diff_11',[n,t,c,d,a,b,x,y],['hyp',msym(n,shift(a,b),shift(c,d)),'hyp','hyp']))
const [XX,YY]=vars('sumfirst sumsecond');const N=sum(x,y),sumExists=exists([XX,YY],eq(n,sum(XX,YY))),noSum=neg(sumExists)
lemma('s2s_mod_small_zero',[n,x,y],[noSum,norm,lt(sq(x),n),lt(sq(y),n)],eq(N,0),
cases(eq(N,0),eq(N,0),'hyp',
have(lt(N,add(n,n)),plusLt(sq(x),n,sq(y),n,'hyp',weaken(sq(y),n)),
have(le(n,N),apply('dvd_le',[n,N],[apply('mod_eq_zero_dvd',[n,N]),'hyp']),
have(lt(n,N),strict(n,N,'hyp',intro(mp(sumExists,'hyp',witnesses([x,y],'hyp')))),
absurd(conflict(N,add(n,n),'hyp',
apply('nat_mod_eq_add_le_of_lt',[n,n,N],[mtrans(n,n,0,N,use('nat_modulus_mod_eq_zero',n),msym(n,N,0)),'hyp']))))))))
const sqBound=(x,y)=>witness(sq(y),'ring')
const zeroCoord=(x,y)=>eqLE(x,0,trans(x,sq(x),0,use('self_le_square',x),trans(sq(x),N,0,sqBound(x,y),fromEq(N,0))),zero(x))
lemma('s2s_zero_coords',[x,y],[eq(N,0)],and(eq(x,0),eq(y,0)),both(zeroCoord(x,y),zeroCoord(y,x)))
const boundGap=(a,b,x)=>trans(x,add(a,x),k,witness(a,'ring'),change(u=>le(u,k),b,add(a,x),sym(),unsucc(b,k)))
const sameGap=(a,b,x)=>via(add(a,x),rw(x,0,'hyp'),'hyp')
const C=and(eq(a,c),eq(b,d))
const tight=[lt(a,s(k)),lt(b,s(k)),lt(c,s(k)),lt(d,s(k))]
const collision=(a0,a1,b0,b1,key,ap,bp,flipA,flipB)=>
gap(x,a0,a1,gap(y,b0,b1,
have(le(x,k),boundGap(a0,a1,x),have(le(y,k),boundGap(b0,b1,y),
have(eq(N,0),apply('s2s_mod_small_zero',[n,x,y],['hyp',apply(key,[n,t,a,b,c,d,x,y]),
leLt(sq(x),sq(k),n,sqLE(x,k),'hyp'),leLt(sq(y),sq(k),n,sqLE(y,k),'hyp')]),
unpack([eq(x,0),eq(y,0)],apply('s2s_zero_coords',[x,y]),
both(flipA?sym(sameGap(a0,a1,x)):sameGap(a0,a1,x),flipB?sym(sameGap(b0,b1,y)):sameGap(b0,b1,y)))))),bp),ap)
lemma('s2s_grid_collision',[n,t,k,a,b,c,d],[neg1,noSum,lt(sq(k),n),...tight,ModAB],C,
cases(C,le(a,c),
cases(C,le(b,d),collision(a,c,b,d,'s2s_mod_diff_11','hyp','hyp',false,false),collision(a,c,d,b,'s2s_mod_diff_12','hyp',opposite(b,d),false,true)),
cases(C,le(b,d),collision(c,a,b,d,'s2s_mod_diff_21',opposite(a,c),'hyp',true,false),collision(c,a,d,b,'s2s_mod_diff_22',opposite(a,c),opposite(b,d),true,true))))
const grid=sq(s(k))
const P=(i,z)=>{const [q,r]=vars('q r');return exists([q,r],conj(D(i,s(k),q,r),lt(z,n),M(n,shift(q,r),z)))}
tabulate('s2s_grid_tabulate',[n,t,k],P)
const gridTotal=gen(i,intro(obtainAll([q,r],D(i,s(k),q,r),apply('division_total',[i,s(k)],[posSucc(k)]),
  obtainAll([u,z],D(shift(q,r),n,u,z),apply('division_total',[shift(q,r),n],['hyp']),
    witness(z,witnesses([q,r],pack('hyp',left(eq(add(mul(n,u),z),shift(q,r))),
      change(v=>M(n,v,z),add(mul(n,u),z),shift(q,r),right(lt(z,n)),use('nat_mod_eq_modulus_mul_add',n,u,z)))))))))
// q < s(k) using the index bound and the exact division equation.
const quotientBound=(i,q,r)=>notLe(s(k),q,intro(conflict(i,grid,'hyp',trans(grid,mul(s(k),q),i,times(s(k),s(k),s(k),q,refl(s(k))),witness(r,right(lt(r,s(k))))))))
const Pparts=(i,z,q,r)=>[D(i,s(k),q,r),lt(z,n),M(n,shift(q,r),z)]
const pRead=(i,z,q,r,body)=>obtainAll([q,r],conj(...Pparts(i,z,q,r)),readValid(P,A,B,grid,i,z),unpack(Pparts(i,z,q,r),'hyp',body))
const mapBounds=gens([i,z],intros(2,pRead(i,z,a,b,'hyp')))
const iEqJ=via(add(mul(s(k),a),b),sym(right(lt(b,s(k)))),add(mul(s(k),c),d),rw(a,c,'hyp',rw(b,d,'hyp')),right(lt(d,s(k))))
const injGoal=gens([i,j,z],intros(4,pRead(i,z,a,b,pRead(j,z,c,d,
unpack([eq(a,c),eq(b,d)],apply('s2s_grid_collision',[n,t,k,a,b,c,d],['hyp','hyp','hyp',
quotientBound(i,a,b),left(eq(add(mul(s(k),a),b),i)),quotientBound(j,c,d),left(eq(add(mul(s(k),c),d),j)),
mtrans(n,shift(a,b),z,shift(c,d),'hyp',msym(n,shift(c,d),z))]),iEqJ)))))
lemma('s2s_grid_no_sum_contradiction',[n,t,k],[lt(0,n),neg1,S(n,k),noSum],'bot',
have(lt(sq(k),n),strict(sq(k),n,lowerRoot(n,k),intro(mp(sumExists,'hyp',witnesses([k,0],via(sq(k),sym(),'ring'))))),
obtainAll([A,B],valid(P,A,B,grid),tabulated('s2s_grid_tabulate',[n,t,k],P,grid,gridTotal),
conflict(n,grid,upperRoot(n,k),ap(use('finite_injection_size',n,grid,A,B),[mapsInto(A,B,grid,n),mapBounds],[injective(A,B,grid),injGoal])))))
lemma('s2s_grid',[n,t],[lt(0,n),neg1],sumExists,['dne',intro(readRoot(n,k,apply('s2s_grid_no_sum_contradiction',[n,t,k])))])
const proof=request('s2s_grid'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
const p=prover([]);try{const now=Date.now(),r=await p.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await p.close()}
