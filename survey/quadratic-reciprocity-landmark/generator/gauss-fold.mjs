// Gauss half-residue permutation: all values are zero-based finite indices,
// with the actual signed-min residue represented by successor.
import '../../tools/proofs.mjs'
import {vars,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {entry as E,prime as Pr,divides as dvd} from '../../tools/sequence.mjs'
import {remainder as R,modEq as M,coprime as C} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred} from '../../tools/order.mjs'
import {pos,dvdLE,forward,reverse,iff,addRightCan} from '../../tools/divisibility.mjs'
import {primeNz,primeSplit,primeC} from '../../tools/prime.mjs'
import {remBound,sameRemainder,residuesCongruent} from '../../tools/mod-order.mjs'
import {sameMod,msym,mtrans} from '../../tools/modular.mjs'
import {tabulate,tabulated,valid,readValid} from '../../tools/tabulate.mjs'
import {permutation,permParts} from '../../tools/permutation.mjs'
import {mapsInto,injective} from '../../tools/finite.mjs'
process.env.EULER_SIGMA_LIB='1'
const {finish,formula}=await import('../euclid-euler/sigma-traces.mjs')
const [p,a,l,i,j,x,y,r,t,k,m,b,c,d,e,u,v,w,h]=vars('p a half i j x y residue second k m code stride d e u v w h')
const common=[Pr(p),eq(p,s(add(l,l))),neg(dvd(p,a))]
const nA=i=>mul(a,s(i))
const posP=apply('nat_prime_pos',[p])
const halfStrict=change(t=>lt(l,t),s(add(l,l)),p,sym(),witness(l,'ring'))
const indexStrict=i=>leLt(s(i),l,p,'hyp',halfStrict)
const indexNZ=i=>intro(mp(eq(0,s(i)),ne(0,s(i),posSucc(i)),sym()))
const noDivI=i=>intro(conflict(s(i),p,indexStrict(i),dvdLE(p,s(i),'hyp',indexNZ(i))))
const nMod=r=>M(p,nA(i),r)
const remNZ=intro(mp(dvd(p,s(i)),noDivI(i),primeSplit(p,a,s(i),'hyp',
 apply('mod_eq_zero_dvd',[p,nA(i)],[change(h=>M(p,nA(i),h),r,0,'hyp',msym(p,r,nA(i),sameRemainder(nA(i),p,r)))]))))
lemma('scope_qr_gauss_remainder_nonzero',[p,a,l,i,r],[...common,lt(i,l),R(nA(i),p,r)],neg(eq(r,0)),remNZ)

export const folded=(p,a,l)=>(i,x)=>{const [r]=vars('residue');return exists([r],conj(R(mul(a,s(i)),p,r),imp(le(r,l),eq(r,s(x))),imp(lt(l,r),eq(add(r,s(x)),p))))}
const fold=folded(p,a,l)
const remP=R(nA(i),p,r),lo=le(r,l),hi=lt(l,r)
const foldParts=(i,x,r)=>[R(nA(i),p,r),imp(le(r,l),eq(r,s(x))),imp(lt(l,r),eq(add(r,s(x)),p))]
const nz=apply('scope_qr_gauss_remainder_nonzero',[p,a,l,i,r])
const lowCase=obtain(x,eq(r,s(x)),posPred(r,pos(r,nz)),witness(x,witness(r,pack('hyp',intro('hyp'),intro(absurd(conflict(l,r,'hyp','hyp')))))))
const highCase=obtain(x,eq(add(s(r),x),p),remBound(nA(i),p,r,posP),witness(x,witness(r,pack('hyp',intro(absurd(mp(le(r,l),'hyp','hyp'))),intro(via(add(s(r),x),'ring','hyp'))))))
lemma('scope_qr_gauss_fold_total',[p,a,l,i],[...common,lt(i,l)],exists([x],fold(i,x)),
 obtain(r,remP,use('remainder_total',nA(i),p),cases(exists([x],fold(i,x)),lo,lowCase,highCase)))
const lowEq=(i,x,r)=>mp(le(r,l), 'hyp')
const highEq=(i,x,r)=>mp(lt(l,r),'hyp')
const boundLow=change(t=>le(t,l),r,s(x),lowEq(i,x,r),'hyp')
const boundHigh2=cancel(s(x),l,s(l),trans(add(s(x),s(l)),add(r,s(x)),add(l,s(l)),
 convert(add(s(x),s(l)),add(r,s(x)),add(s(l),s(x)),add(r,s(x)),
 plus(s(l),r,s(x),s(x),notLe(r,l),refl(s(x)))),
 fromEq(add(r,s(x)),add(l,s(l)),via(p,highEq(i,x,r),s(add(l,l)),'hyp','ring'))))
lemma('scope_qr_gauss_fold_bound',[p,a,l,i,x],[...common,lt(i,l),fold(i,x)],lt(x,l),
 obtain(r,conj(...foldParts(i,x,r)),'hyp',unpack(foldParts(i,x,r),'hyp',cases(lt(x,l),le(r,l),boundLow,have(lt(l,r),notLe(r,l),boundHigh2)))))

// Equal folded magnitudes imply residue equality or reflection. Use the
// two exact congruences, cancel the prime-coprime multiplier, and exclude
// a positive index sum below the odd modulus.
const sameResidue=(r,t,e)=>{
 const mc=residuesCongruent(p,nA(i),nA(j),r,t,e,'hyp','hyp')
 const cancelM=apply('mod_eq_cancel_coprime',[p,s(i),s(j),a],[primeC(p,a,'hyp','hyp'),mc])
 const eqS=apply('nat_mod_eq_eq_of_lt_of_lt',[p,s(i),s(j)],[cancelM,indexStrict(i),indexStrict(j)])
 return addRightCan(i,j,1,via(s(i),'ring',s(j),eqS,'ring'))
}
const reflected=(r,t,e)=>{
 const ma=msym(p,r,nA(i),sameRemainder(nA(i),p,r))
 const mb=msym(p,t,nA(j),sameRemainder(nA(j),p,t))
 const sumM=apply('nat_mod_eq_add',[p,nA(i),r,nA(j),t],[ma,mb])
 const mod0=mtrans(p,add(nA(i),nA(j)),add(r,t),0,sumM,change(h=>M(p,h,0),p,add(r,t),sym(e),use('nat_modulus_mod_eq_zero',p)))
 const cM=change(h=>M(p,mul(a,add(s(i),s(j))),h),0,mul(a,0),'ring',change(h=>M(p,h,0),add(nA(i),nA(j)),mul(a,add(s(i),s(j))),'ring',mod0))
 const cancelM=apply('mod_eq_cancel_coprime',[p,add(s(i),s(j)),0,a],[primeC(p,a,'hyp','hyp'),cM])
 const dvdSum=apply('mod_eq_zero_dvd',[p,add(s(i),s(j))],[cancelM])
 const sumBound=change(h=>lt(add(s(i),s(j)),h),s(add(l,l)),p,sym(),leLt(add(s(i),s(j)),add(l,l),s(add(l,l)),plus(s(i),l,s(j),l,'hyp','hyp'),witness(0)))
 const nzSum=intro(conflict(0,add(s(i),s(j)),ltLe(0,s(i),add(s(i),s(j)),posSucc(i),witness(s(j),'rfl')),fromEq(add(s(i),s(j)),0)))
 return absurd(conflict(add(s(i),s(j)),p,sumBound,dvdLE(p,add(s(i),s(j)),dvdSum,nzSum)))
}
const f1=foldParts(i,x,r),f2=foldParts(j,x,t)
const ll=sameResidue(r,t,via(s(x),lowEq(i,x,r),sym(lowEq(j,x,t))))
const lh=reflected(r,t,via(add(t,s(x)),rw(r,s(x),lowEq(i,x,r),'ring'),highEq(j,x,t)))
const hl=reflected(r,t,via(add(r,s(x)),rw(t,s(x),lowEq(j,x,t),'ring'),highEq(i,x,r)))
const hh=sameResidue(r,t,addRightCan(r,t,s(x),via(p,highEq(i,x,r),sym(highEq(j,x,t)))))
const injCases=cases(eq(i,j),le(r,l),cases(eq(i,j),le(t,l),ll,have(lt(l,t),notLe(t,l),lh)),have(lt(l,r),notLe(r,l),cases(eq(i,j),le(t,l),hl,have(lt(l,t),notLe(t,l),hh))))
lemma('scope_qr_gauss_fold_inj',[p,a,l,i,j,x],[...common,lt(i,l),lt(j,l),fold(i,x),fold(j,x)],eq(i,j),
 obtain(r,conj(...f1),'hyp',unpack(f1,'hyp',obtain(t,conj(...f2),'hyp',unpack(f2,'hyp',injCases)))))
tabulate('scope_qr_gauss_tabulate',[p,a,l],fold)
const tbl=valid(fold,b,c,l)
const tabTotal=gen(i,intro(apply('scope_qr_gauss_fold_total',[p,a,l,i])))
const maps=gens([i,x],intros(2,apply('scope_qr_gauss_fold_bound',[p,a,l,i,x],['hyp','hyp','hyp','hyp',readValid(fold,b,c,l,i,x)])))
const inj=gens([i,j,x],intros(4,apply('scope_qr_gauss_fold_inj',[p,a,l,i,j,x],['hyp','hyp','hyp','hyp','hyp',readValid(fold,b,c,l,i,x),readValid(fold,b,c,l,j,x)])))
lemma('scope_qr_gauss_fold_permutation',[p,a,l],common,exists([b,c],and(tbl,permutation(b,c,l))),
 obtainAll([b,c],tbl,tabulated('scope_qr_gauss_tabulate',[p,a,l],fold,l,tabTotal),witnesses([b,c],both('hyp',both(maps,inj)))))
if(!process.env.QR_GAUSS_FOLD_LIB)await finish(process.argv[2]??'scope_qr_gauss_fold_permutation','.work/quadratic-reciprocity')
