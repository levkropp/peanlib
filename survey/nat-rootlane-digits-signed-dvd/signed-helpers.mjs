import '../../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,witnesses,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {refl,zero,plus,times,weaken,change,convert,ltLe,leLt,posSucc,posPred,succLe,strict,unsucc,notLt,eqLE,ne,conflict,fromEq,notLe,trans,timesLt,plusLt,cancel} from '../../tools/order.mjs'
import {modEq as M,remainder as R,quotient as Q} from '../../tools/graphs.mjs'
import {entry as E,divides as DVD} from '../../tools/sequence.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
import {changeM,sameMod,msym,mtrans} from '../../tools/modular.mjs'
const [m,a,b,c,d,e,f,x,y,u,vv,z,j,k]=vars('smMod smA smB smC smD smE smF smX smY smU smV smZ smJ smK')
const pair=[a,b],A=[x,y],B=[u,vv]
const cross=(a,b)=>[add(a[0],b[1]),add(a[1],b[0])]
const PM=(m,a,b)=>M(m,...cross(a,b))
const mulP=(a,b)=>[add(mul(a[0],b[0]),mul(a[1],b[1])),add(mul(a[1],b[0]),mul(a[0],b[1]))]
const addD=(a,z)=>[add(z,a[0]),a[1]]
const mpair=(m,a,b,c,d,p)=>changeM(m,...cross(a,b),...cross(c,d),p)
const [L,Rr]=cross(A,B)
const posM=apply('nat_mod_eq_mul_left',[m,L,Rr,a],['hyp'])
const negM=apply('nat_mod_eq_mul_left',[m,Rr,L,b],[msym(m,L,Rr,'hyp')])
const bothM=apply('nat_mod_eq_add',[m,mul(a,L),mul(a,Rr),mul(b,Rr),mul(b,L)],[posM,negM])
lemma('scope_signed_mod_fixed',[m,a,b,x,y,u,vv],[PM(m,A,B)],PM(m,mulP(pair,A),mulP(pair,B)),changeM(m,...cross(mulP(pair,A),mulP(pair,B)),add(mul(a,L),mul(b,Rr)),add(mul(a,Rr),mul(b,L)),bothM))
const [abL,abR]=cross([a,b],[c,d]),[bcL,bcR]=cross([c,d],[e,f]),[acL,acR]=cross([a,b],[e,f])
const common=add(c,d)
const crossSum=apply('nat_mod_eq_add',[m,abL,abR,bcL,bcR],['hyp','hyp'])
lemma('scope_signed_mod_trans',[m,a,b,c,d,e,f],[PM(m,[a,b],[c,d]),PM(m,[c,d],[e,f])],PM(m,[a,b],[e,f]),apply('nat_mod_eq_add_right_cancel_prime',[m,acL,acR,common],[changeM(m,add(acL,common),add(acR,common),add(abL,bcL),add(abR,bcR),crossSum)]))
const F1=mulP([a,b],A),F2=mulP([c,d],A),F3=mulP([c,d],B)
const leftMul=mpair(m,F1,F2,mulP(A,[a,b]),mulP(A,[c,d]),apply('scope_signed_mod_fixed',[m,x,y,a,b,c,d],['hyp']))
const rightMul=apply('scope_signed_mod_fixed',[m,c,d,x,y,u,vv],['hyp'])
lemma('scope_signed_mod_mul',[m,a,b,c,d,x,y,u,vv],[PM(m,[a,b],[c,d]),PM(m,A,B)],PM(m,F1,F3),apply('scope_signed_mod_trans',[m,...F1,...F2,...F3],[leftMul,rightMul]))
lemma('scope_signed_mod_step',[m,a,b,c,d,x,y,u,vv,z],[PM(m,[a,b],[c,d]),PM(m,A,B)],PM(m,addD(F1,z),addD(F3,z)),changeM(m,...cross(addD(F1,z),addD(F3,z)),add(z,cross(F1,F3)[0]),add(z,cross(F1,F3)[1]),apply('nat_mod_eq_add_left',[m,...cross(F1,F3),z],[apply('scope_signed_mod_mul',[m,a,b,c,d,x,y,u,vv],['hyp','hyp'])])))
const [p0,p1,n0,n1,q0,q1,r0,r1,l,i,jj,p,q,r,t,w,g,aa,bb,cc,dd,ax,bx,cx,dx]=vars('smP0 smP1 smN0 smN1 smQ0 smQ1 smR0 smR1 smLen smI smJJ smP smQ smR smT smW smG smAA smBB smCC smDD smAX smBX smCX smDX')
const tables=[[p0,p1],[n0,n1],[q0,q1],[r0,r1]]
const vals=[ax,bx,cx,dx],prev=[p,q,r,t],outputs=[x,y,u,vv]
const es=(i,V)=>tables.map(([a,b],j)=>E(a,b,i,V[j]))
const next=(V,dig)=>[...addD(mulP([a,b],V.slice(0,2)),dig),...addD(mulP([c,d],V.slice(2,4)),dig)]
const stepAt=(i,V,w)=>es(s(i),next(V,w))
const step=every([jj,...vals],impl(lt(jj,l),...es(jj,vals),ex(g,conj(...stepAt(jj,vals,g)))))
const At=i=>imp(le(i,l),every(vals,impl(...es(i,vals),PM(m,vals.slice(0,2),vals.slice(2,4)))))
function move(m,oldVals,newVals,proof,eqs){
 const A=newVals;
 function go(j,V){
  if(j===4)return proof;
  const W=V.slice();W[j]=oldVals[j]
  return change(z=>{const P=V.slice();P[j]=z;return PM(m,P.slice(0,2),P.slice(2,4))},oldVals[j],newVals[j],eqs[j],go(j+1,W))
 }
 return go(0,A.slice())
}
const eqs=(i,oldVals,newVals)=>tables.map(([a,b],j)=>sym(sameEntry(a,b,i,newVals[j],oldVals[j],'hyp','hyp')))
const zeroVals=[0,0,0,0]
const base=intro(gens(outputs,intros(4,move(m,zeroVals,outputs,use('nat_mod_eq_refl',m,add(0,0)),eqs(0,zeroVals,outputs)))))
const ih=invoke(vals,es(i,vals),PM(m,vals.slice(0,2),vals.slice(2,4)),prev,prev.map(()=> 'hyp'),mp(le(i,l),'hyp',weaken(i,l,'hyp')))
const st=invoke([jj,...vals],[lt(jj,l),...es(jj,vals)],ex(g,conj(...stepAt(jj,vals,g))),[i,...prev],Array(5).fill('hyp'))
const nextVals=next(prev,w)
const nextM=apply('scope_signed_mod_step',[m,a,b,c,d,...prev,w],['hyp',ih])
const nextProof=move(m,nextVals,outputs,nextM,eqs(s(i),nextVals,outputs))
let adv=obtain(w,conj(...stepAt(i,prev,w)),st,unpack(stepAt(i,prev,w),'hyp',nextProof))
for(let j=3;j>=0;j--)adv=obtain(prev[j],E(...tables[j],i,prev[j]),readEntry(...tables[j],i),adv)
const advance=intro(gens(outputs,intros(4,adv)))
const result=have(all(i,At(i)),induct(i,base,advance),invoke(vals,es(l,vals),PM(m,vals.slice(0,2),vals.slice(2,4)),outputs,Array(4).fill('hyp'),mp(le(l,l),spec(jj,At(jj),l),refl(l))))
// Outer outputs must be disjoint from the binders within induction proof.
const outer=[aa,bb,cc,dd]
const final=have(all(i,At(i)),induct(i,base,advance),invoke(vals,es(l,vals),PM(m,vals.slice(0,2),vals.slice(2,4)),outer,Array(4).fill('hyp'),mp(le(l,l),spec(jj,At(jj),l),refl(l))))
lemma('scope_signed_horner_scan',[m,a,b,c,d,...tables.flat(),l,...outer],[PM(m,[a,b],[c,d]),...es(0,zeroVals),...es(l,outer),step],PM(m,outer.slice(0,2),outer.slice(2,4)),final)
const fmla=id=>{const a=entries.get(id);return every(a.xs,impl(...a.hs,a.goal))}
lemma('scope_signed_horner',[],[],and(fmla('beta_append'),fmla('scope_signed_horner_scan')),both(use('beta_append'),use('scope_signed_horner_scan')))
const zeroPair=[0,0]
lemma('scope_signed_div_transfer',[m,a,b,c,d],[PM(m,[a,b],[c,d])],['iff',PM(m,[a,b],zeroPair),PM(m,[c,d],zeroPair)],both(
 intro(apply('scope_signed_mod_trans',[m,c,d,a,b,0,0],[changeM(m,...cross([c,d],[a,b]),...cross([a,b],[c,d]).reverse(),msym(m,...cross([a,b],[c,d]),'hyp')), 'hyp'])),
 intro(apply('scope_signed_mod_trans',[m,a,b,c,d,0,0],['hyp','hyp']))))
lemma('scope_signed_horner_dvd',[],[],conj(fmla('beta_append'),fmla('scope_signed_horner_scan'),fmla('scope_signed_div_transfer')),both(use('beta_append'),both(use('scope_signed_horner_scan'),use('scope_signed_div_transfer'))))
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_signed')).map(([id,r])=>[id,r.formula,r.script])
