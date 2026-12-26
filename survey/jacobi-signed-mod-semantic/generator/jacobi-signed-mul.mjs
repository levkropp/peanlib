import '../../tools/proofs.mjs'
import fs from 'node:fs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {entry as Cell,cells,prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {modEq as M} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred,plusLt} from '../../tools/order.mjs'
import {forward,reverse,iff,addRightCan,dvdLE,pos} from '../../tools/divisibility.mjs'
import {msym,mtrans,changeM,sameMod} from '../../tools/modular.mjs'
import {product,multiply,peelProduct} from '../../tools/product.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_TERMINAL_LIB='1';process.env.JACOBI_SIGN_LIB='1';process.env.LEGENDRE_RESIDUE_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
const {L}=await import('./jacobi-sign.mjs')
await import('./legendre-residue-laws.mjs')
const [a,A,b,B,c,d,n,i,p,q,r,t,w,x,y,z,u,v0,x0,x1,y0,y1,z0,z1,h0,h1,h2]=vars('a A b B c d n i p q r t w x y z u v x0 x1 y0 y1 z0 z1 h0 h1 h2')
function lift(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,lift(a[0],[x,...ctx]))}return [op,...a.map(x=>lift(x,ctx))]}
const Signed=lift(JSON.parse(fs.readFileSync(new URL('legendre-residue-release/survey/legendre-signed-laws-semantic/evidence/full-target.json',import.meta.url),'utf8')))
const congrBal=(p,a,A,r)=>M(p,a,add(A,r))
const existsRow=(p,a,A,z)=>{const rr=v('residue');return ex(rr,and(congrBal(p,a,A,rr),L(p,rr,z)))}
const S=(p,a,A,z)=>and(imp(eq(p,0),eq(z,0)),imp(neg(eq(p,0)),existsRow(p,a,A,z)))
const mkS=(p,a,A,z,r,balance,sign)=>both(intro(absurd(mp(eq(p,0),'hyp'))),intro(witness(r,both(balance,sign))))
const r0=add(a,mul(q,A))
const bal=changeM(p,a,add(A,r0),a,add(mul(p,A),a),msym(p,add(mul(p,A),a),a,use('nat_mod_eq_modulus_mul_add',p,A,a)),'rfl',rw(p,s(q),'hyp','ring'))
const totalGoal=ex(z,S(p,a,A,z))
const noZero=obtain(q,eq(p,s(q)),posPred(p,pos(p)),obtain(z,L(p,r0,z),use('scope_jacobi_l_total',p,r0),witness(z,mkS(p,a,A,z,r0,bal,'hyp'))))
const yesZero=witness(0,both(intro('rfl'),intro(absurd(mp(eq(p,0),'hyp')))))
lemma('scope_signed_jacobi_row_total',[p,a,A],[],totalGoal,cases(totalGoal,eq(p,0),yesZero,noZero))
const getS=(p,a,A,z)=>mp(neg(eq(p,0)),right(imp(eq(p,0),eq(z,0))))
const openS=(p,a,A,z,r,body)=>obtain(r,and(congrBal(p,a,A,r),L(p,r,z)),getS(p,a,A,z),unpack([congrBal(p,a,A,r),L(p,r,z)],'hyp',body))
const uniqM=apply('nat_mod_eq_add_left_cancel_prime',[p,r,t,A],[mtrans(p,add(A,r),a,add(A,t),msym(p,a,add(A,r)))])
const uniqNon=openS(p,a,A,x,r,openS(p,a,A,y,t,apply('scope_legendre_sign_congr',[p,r,t,x,y],[uniqM,'hyp','hyp'])))
const uniqZero=via(0,mp(eq(p,0),left(imp(neg(eq(p,0)),existsRow(p,a,A,x)))),sym(mp(eq(p,0),left(imp(neg(eq(p,0)),existsRow(p,a,A,y))))))
lemma('scope_signed_jacobi_row_unique',[p,a,A,x,y],[S(p,a,A,x),S(p,a,A,y)],eq(x,y),cases(eq(x,y),eq(p,0),uniqZero,uniqNon))
const posPart=add(mul(a,b),mul(A,B)),negPart=add(mul(a,B),mul(A,b))
const rowGoal=M(3,z,mul(x,y))
const mulHs=[Pr(p),congrBal(p,a,A,r),congrBal(p,b,B,t),congrBal(p,posPart,negPart,w),L(p,r,x),L(p,t,y),L(p,w,z)]
const [pp,aa,AA,bb,BB,rr,tt,ww,xx,yy,zz]=vars('P a0 A0 b0 B0 r0 t0 w0 x00 y00 z00')
const mulHs2=[Pr(pp),congrBal(pp,aa,AA,rr),congrBal(pp,bb,BB,tt),congrBal(pp,add(mul(aa,bb),mul(AA,BB)),add(mul(aa,BB),mul(AA,bb)),ww),L(pp,rr,xx),L(pp,tt,yy),L(pp,ww,zz)]
const goal2=M(3,zz,mul(xx,yy))
const full=every([pp,aa,AA,bb,BB,rr,tt,ww,xx,yy,zz],impl(...mulHs2,goal2))
const zeroFull=every([pp,aa,xx],impl(L(pp,aa,xx),iff(eq(xx,0),dvd(pp,aa))))
const modFull=every([pp,aa,bb,xx,yy],impl(M(pp,aa,bb),L(pp,aa,xx),L(pp,bb,yy),eq(xx,yy)))
const signedMul=have(full,left(and(zeroFull,modFull),'hyp'),invoke([pp,aa,AA,bb,BB,rr,tt,ww,xx,yy,zz],mulHs2,goal2,[p,a,A,b,B,r,t,w,x,y,z]))
const rowMul=openS(p,a,A,x,r,openS(p,b,B,y,t,openS(p,posPart,negPart,z,w,signedMul)))
lemma('scope_signed_jacobi_row_mul',[p,a,A,b,B,x,y,z],[Signed,Pr(p),S(p,a,A,x),S(p,b,B,y),S(p,posPart,negPart,z)],rowGoal,
 have(neg(eq(p,0)),intro(conflict(0,p,apply('nat_prime_pos',[p]),fromEq(p,0,'hyp'))),rowMul))
const Row=(a,A,c,d)=>(i,z)=>{const pp=v('factor');return ex(pp,and(Cell(c,d,i,pp),S(pp,a,A,z)))}
const J=(a,A,c,d,n,z)=>product(Row(a,A,c,d),n,z)
const Good=(c,d,n)=>{const [i,p]=vars('i factor');return every([i,p],impl(lt(i,n),Cell(c,d,i,p),Pr(p)))}
const openRow=(a,A,c,d,i,x,p,body)=>obtain(p,and(Cell(c,d,i,p),S(p,a,A,x)),'hyp',unpack([Cell(c,d,i,p),S(p,a,A,x)],'hyp',body))
const totalAt=i=>obtain(p,Cell(c,d,i,p),readEntry(c,d,i),obtain(z,S(p,a,A,z),use('scope_signed_jacobi_row_total',p,a,A),witness(z,witness(p,both('hyp','hyp')))))
const uniqueAt=(i,x,y)=>openRow(a,A,c,d,i,x,p,openRow(a,A,c,d,i,y,q,have(S(p,a,A,y),change(t=>S(t,a,A,y),q,p,sameEntry(c,d,i,q,p),'hyp'),apply('scope_signed_jacobi_row_unique',[p,a,A,x,y]))))
multiply('scope_signed_jacobi_product',[a,A,c,d],Row(a,A,c,d),totalAt,uniqueAt)
const goodAt=(c,d,n,i,p,p1='hyp',p2='hyp',h='hyp')=>invoke([h0,h1],[lt(h0,n),Cell(c,d,h0,h1)],Pr(h1),[i,p],[p1,p2],h)
lemma('scope_signed_jacobi_good_prefix',[c,d,n],[Good(c,d,s(n))],Good(c,d,n),gens([i,p],intros(2,goodAt(c,d,s(n),i,p,ltLe(i,n,s(n),'hyp',use('le_succ',n))))))
const lastGood=goodAt(c,d,s(n),n,p,refl(s(n)))
const peelJ=(a,A,c,d,n,z,x,y,body)=>peelProduct('scope_signed_jacobi_product',[a,A,c,d],Row(a,A,c,d),n,z,x,y,body)
const jmHs=(n,x,y,z)=>[Good(c,d,n),J(a,A,c,d,n,x),J(b,B,c,d,n,y),J(posPart,negPart,c,d,n,z)]
const jmGoal=(x,y,z)=>M(3,z,mul(x,y))
const jProp=n=>every([x,y,z],impl(...jmHs(n,x,y,z),jmGoal(x,y,z)))
const jmBase=gens([x,y,z],intros(4,rw(x,1,apply('scope_signed_jacobi_product_zero',[a,A,c,d,x]),rw(y,1,apply('scope_signed_jacobi_product_zero',[b,B,c,d,y]),rw(z,1,apply('scope_signed_jacobi_product_zero',[posPart,negPart,c,d,z]),witnesses([0,0],'ring'))))))
const jmIH=invoke([h0,h1,h2],jmHs(n,h0,h1,h2),jmGoal(h0,h1,h2),[x0,y0,z0],[apply('scope_signed_jacobi_good_prefix',[c,d,n]),'hyp','hyp','hyp'])
const rowProof=apply('scope_signed_jacobi_row_mul',[p,a,A,b,B,x1,y1,z1])
const jmFinal=changeM(3,z,mul(x,y),mul(z0,z1),mul(mul(x0,y0),mul(x1,y1)),apply('nat_mod_eq_mul',[3,z0,mul(x0,y0),z1,mul(x1,y1)],[jmIH,rowProof]),sym(),rw(x,mul(x0,x1),'hyp',rw(y,mul(y0,y1),'hyp','ring')))
const jmRows=openRow(a,A,c,d,n,x1,p,have(Pr(p),lastGood,openRow(b,B,c,d,n,y1,q,openRow(posPart,negPart,c,d,n,z1,r,have(S(p,b,B,y1),change(t=>S(t,b,B,y1),q,p,sameEntry(c,d,n,q,p),'hyp'),have(S(p,posPart,negPart,z1),change(t=>S(t,posPart,negPart,z1),r,p,sameEntry(c,d,n,r,p),'hyp'),jmFinal))))))
const jmStep=gens([x,y,z],intros(4,peelJ(a,A,c,d,n,x,x0,x1,peelJ(b,B,c,d,n,y,y0,y1,peelJ(posPart,negPart,c,d,n,z,z0,z1,jmRows)))))
lemma('scope_signed_jacobi_product_mul',[a,A,b,B,c,d],[Signed],all(n,jProp(n)),induct(n,jmBase,jmStep))
export {S,Row,J,Good,Signed}
if(!process.env.SIGNED_JACOBI_LIB)await finish(process.argv[2]??'scope_signed_jacobi_product_mul','.work/quadratic-reciprocity')
