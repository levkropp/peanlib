import '../../tools/proofs.mjs'
import fs from 'node:fs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,request,mp,both,left,right,cases,absurd,congr,witness,witnesses,pack,entries} from '../../tools/calculus.mjs'
import {entry as Cell,cells,prime as Pr,divides as dvd,either} from '../../tools/sequence.mjs'
import {modEq as M,remainder as R,quotient as Q,power as Pow,even as Ev} from '../../tools/graphs.mjs'
import {refl,zero,fromEq,trans,plus,times,timesLt,cancel,convert,change,ltLe,weaken,posSucc,notLt,notLe,strict,unsucc,eqLE,conflict,leLt,succLe,ne,posMul,posPred,plusLt} from '../../tools/order.mjs'
import {forward,reverse,iff,addRightCan,dvdLE,pos} from '../../tools/divisibility.mjs'
import {factorLeft,factorRight} from '../../tools/scaling.mjs'
import {msym,mtrans,changeM,sameMod} from '../../tools/modular.mjs'
import {oneMod,toMod,fromMod} from '../../tools/parity.mjs'
import {readQ,readR,identity,remBound,sameRemainder} from '../../tools/mod-order.mjs'
import {readPower} from '../../tools/recursion.mjs'
import {evenDvd} from '../../tools/even.mjs'
import {mulCancel} from '../../tools/mod-cancel.mjs'
import {product,multiply,peelProduct} from '../../tools/product.mjs'
import {readEntry,sameEntry} from '../../tools/entry.mjs'
process.env.EULER_SIGMA_LIB='1';process.env.QR_TERMINAL_LIB='1';process.env.JACOBI_SIGN_LIB='1';process.env.LEGENDRE_RESIDUE_LIB='1';process.env.SIGNED_JACOBI_LIB='1';process.env.JACOBI_LIST_LIB='1'
const {finish}=await import('../euclid-euler/sigma-traces.mjs')
const {L,Sq}=await import('./jacobi-sign.mjs')
const {S,Row,J}=await import('./jacobi-signed-mul.mjs')
const {Good}=await import('./jacobi-list-products.mjs') // odd-prime domain
await import('./reciprocity-terminal.mjs')
const [a,b,c,d,n,i,p,q,r,t,w,x,y,z,u,v0,w0,x0,x1,y0,y1,h0,h1,h2,h3,h4,e,l,k]=vars('a b c d n i p q r t w x y z u v w0 x0 x1 y0 y1 h0 h1 h2 h3 h4 e l k')
function lift(f,ctx=[]){if(!Array.isArray(f))return f;const [op,...a]=f;if(op==='v')return ctx[a[0]];if(op==='all'||op==='ex'){const x=v('bound_'+ctx.length);return (op==='all'?all:ex)(x,lift(a[0],[x,...ctx]))}return [op,...a.map(x=>lift(x,ctx))]}
const raw=path=>JSON.parse(fs.readFileSync(new URL(path,import.meta.url),'utf8'))
const Euler=lift(raw('euler-prior-formula.json')),Beta=lift(raw('euler-prior-formula.json')[1]),Crit=lift(raw('euler-prior-formula.json')[2][1]),Dichotomy=lift(raw('euler-prior-formula.json')[2][2])
const Two=lift(raw('qr-two-release/survey/quadratic-reciprocity-two-exact/evidence/full-target.json'))
const NegTwo=lift(raw('qr-neg-two-release/survey/quadratic-reciprocity-neg-two-exact/evidence/full-target.json'))
const modes=[['negone',0,1,[1,5]],['two',2,0,[1,7]],['negtwo',0,2,[1,3]]]
const fav=(mode,n)=>either(R(n,8,mode[3][0]),R(n,8,mode[3][1]))
const C=(mode,n,z)=>and(imp(fav(mode,n),eq(z,1)),imp(neg(fav(mode,n)),eq(z,2)))
const val=(mode,j)=>mode[3].includes(j)?1:2
const numNe=(i,j)=>i<j?ne(i,j,witness(j-i-1)):intro(mp(eq(j,i),ne(j,i,witness(i-j-1)),sym()))
const noRem=(n,j,k)=>intro(mp(eq(k,j),numNe(k,j),apply('remainder_unique',[n,8,k,j])))
const favProof=(mode,n,j)=>j===mode[3][0]?intro(absurd(mp(R(n,8,j),'hyp'))):intro('hyp')
const favDeny=(mode,n,j)=>intro(mp(R(n,8,mode[3][1]),noRem(n,j,mode[3][1]),mp(neg(R(n,8,mode[3][0])),'hyp',noRem(n,j,mode[3][0]))))
const charValue=(mode,n,j,z)=>val(mode,j)===1?mp(fav(mode,n),left(imp(neg(fav(mode,n)),eq(z,2))),favProof(mode,n,j)):
 mp(neg(fav(mode,n)),right(imp(fav(mode,n),eq(z,1))),favDeny(mode,n,j))
const charTotal=(mode,n)=>cases(ex(z,C(mode,n,z)),fav(mode,n),
 witness(1,both(intro('rfl'),intro(absurd(mp(fav(mode,n),'hyp'))))),witness(2,both(intro(absurd(mp(fav(mode,n),'hyp'))),intro('rfl'))))
const remOdd= n=>either(R(n,8,1),either(R(n,8,3),either(R(n,8,5),R(n,8,7))))
const remLt=remBound(a,8,r,posSucc(7))
const rLe=unsucc(r,7,remLt)
const ge=j=>j===0?zero(r):notLt(r,j,intro(mp(eq(r,j-1),'hyp',eqLE(r,j-1,unsucc(r,j-1,'hyp'),ge(j-1)))))
const last=eqLE(r,7,rLe,ge(7))
const oddCase=j=>{
 const rem=change(v=>R(a,8,v),r,j,'hyp','hyp')
 if(j%2===1) {
   // explicit disjunction constructors in outer order
   if(j===1)return intro(absurd(mp(R(a,8,1),'hyp',rem)))
   if(j===3)return intro(intro(absurd(mp(R(a,8,3),'hyp',rem))))
   if(j===5)return intro(intro(intro(absurd(mp(R(a,8,5),'hyp',rem)))))
   return intros(3,rem)
 }
 const mod8=sameRemainder(a,8,j,rem)
 const evenMod=apply('nat_mod_eq_of_dvd',[2,8,j,a],[witness(4,'ring'),mod8])
 const mod01=mtrans(2,0,j,1,witnesses([j/2,0],'ring'),mtrans(2,j,a,1,evenMod,toMod(a,2,1)))
 const false01=mp(eq(0,1),ne(0,1,witness(0)),apply('nat_mod_eq_eq_of_lt_of_lt',[2,0,1],[mod01,witness(1),witness(0)]))
 return absurd(false01)
}
let chain=have(eq(r,7),last,oddCase(7))
for(let j=6;j>=0;j--)chain=cases(remOdd(a),eq(r,j),oddCase(j),chain)
lemma('scope_jacobi_odd8',[a],[oneMod(a)],remOdd(a),readR(a,8,r,chain))
function oddBranches(n,goal,fun) {
 const f=apply('scope_jacobi_odd8',[n])
 const r7=mp(neg(R(n,8,5)),mp(neg(R(n,8,3)),mp(neg(R(n,8,1)),f)))
 return cases(goal,R(n,8,1),fun(1),cases(goal,R(n,8,3),fun(3),cases(goal,R(n,8,5),fun(5),have(R(n,8,7),r7,fun(7)))))
}
const oddVals=[1,3,5,7]
for(const mode of modes) {
 const kind=mode[0];const prod=mul(a,b)
 const charGoal=M(3,w,mul(x,y))
 const twoRem=(i,j)=>{
  const k=i*j%8, xi=val(mode,i),yj=val(mode,j),zk=val(mode,k)
  const ma=msym(8,i,a,sameRemainder(a,8,i)),mb=msym(8,j,b,sameRemainder(b,8,j))
  const mm=mtrans(8,prod,i*j,k,changeM(8,prod,i*j,prod,mul(i,j),apply('nat_mod_eq_mul',[8,a,i,b,j],[ma,mb])),witnesses([0,(i*j-k)/8],'ring'))
  const rp=readR(prod,8,r,have(eq(r,k),apply('nat_mod_eq_eq_of_lt_of_lt',[8,r,k],[mtrans(8,r,prod,k,sameRemainder(prod,8,r),mm),remBound(prod,8,r,posSucc(7)),witness(7-k)]),
    change(t=>R(prod,8,t),r,k,'hyp','hyp')))
  return have(R(prod,8,k),rp,rw(x,xi,charValue(mode,a,i,x),rw(y,yj,charValue(mode,b,j,y),rw(w,zk,charValue(mode,prod,k,w),witnesses([Math.max(0,(xi*yj-zk)/3),0],'ring')))))
 }
 const branches=oddBranches(a,charGoal,i=>oddBranches(b,charGoal,j=>twoRem(i,j)))
 lemma('scope_jacobi_chi_'+kind+'_mul',[a,b,x,y,w],[oneMod(a),oneMod(b),C(mode,a,x),C(mode,b,y),C(mode,prod,w)],charGoal,branches)
 lemma('scope_jacobi_chi_'+kind+'_total',[a],[],ex(z,C(mode,a,z)),charTotal(mode,a))
}
const existSigned=(p,a,A,z)=>{const r=v('residue');return ex(r,and(M(p,a,add(A,r)),L(p,r,z)))}
function transportRow(p,a,A,b,z,modProof,body) {
 const [rr,xx]=vars('residue liftedCode')
 const bal=M(p,a,add(A,rr))
 const rL=L(p,rr,z),bL=L(p,b,xx)
 const haveNZ=apply('nat_prime_ne_zero',[p])
 const row=mp(neg(eq(p,0)),right(imp(eq(p,0),eq(z,0))),haveNZ)
 return obtain(rr,and(bal,rL),row,unpack([bal,rL],'hyp',obtain(xx,bL,use('scope_jacobi_l_total',p,b),
 have(eq(z,xx),apply('scope_legendre_sign_congr',[p,rr,b,z,xx],[modProof(rr),'hyp','hyp']),
 have(L(p,b,z),change(t=>L(p,b,t),xx,z,sym(),'hyp'),body)))))
}
const signOf=(mode,p,b,z,nodvd,sqIff)=>{
 const posPart=mp(neg(dvd(p,b)),right(imp(dvd(p,b),eq(z,0))),nodvd)
 const leftS=left(imp(neg(Sq(p,b)),eq(z,2)),posPart)
 const rightS=right(imp(Sq(p,b),eq(z,1)),posPart)
 const pos=mp(Sq(p,b),leftS,reverse(Sq(p,b),fav(mode,p),sqIff))
 const negSide=mp(neg(Sq(p,b)),rightS,intro(mp(fav(mode,p),'hyp',forward(Sq(p,b),fav(mode,p),sqIff))))
 return both(intro(pos),intro(negSide))
}
const modeTwo=modes[1], modeNegTwo=modes[2], modeNegOne=modes[0]
const twoIff=invoke([h0],[Pr(h0),neg(eq(h0,2))],iff(Sq(h0,2),fav(modeTwo,h0)),[p])
const twoNoDvd=intro(mp(eq(p,2),'hyp',forward(dvd(p,2),eq(p,2),apply('nat_prime_dvd_prime_iff_eq',[p,2],['hyp',use('nat_prime_two')]))))
lemma('scope_jacobi_prime_two_code',[p,z],[Two,Pr(p),neg(eq(p,2)),S(p,2,0,z)],C(modeTwo,p,z),
 transportRow(p,2,0,2,z,rr=>msym(p,2,rr,changeM(p,2,rr,2,add(0,rr),'hyp')),signOf(modeTwo,p,2,z,twoNoDvd,twoIff)))

const qPos=pos(q,intro(mp(eq(p,1),apply('nat_prime_ne_one',[p]),via(s(q),'hyp',rw(q,0,'hyp','ring')))))
const bPos=pos(b,intro(mp(eq(p,2),'hyp',via(s(s(b)),'hyp',rw(b,0,'hyp','ring')))))
const bLt=convert(s(b),p,s(b),s(s(b)),use('le_succ',s(b)),'ring',sym())
const bNodvd=intro(conflict(b,p,bLt,dvdLE(p,b,'hyp',intro(mp(eq(p,2),'hyp',via(s(s(b)),'hyp',rw(b,0,'hyp','ring')))))))
const negTwoIff=invoke([h0,h1],[Pr(h0),neg(eq(h0,2)),eq(h0,s(s(h1)))],iff(Sq(h0,h1),fav(modeNegTwo,h0)),[p,b])
const balanceTwo=changeM(p,add(2,b),0,p,0,use('nat_modulus_mod_eq_zero',p),rw(p,s(s(b)),'hyp','ring'))
const negMod=(n,b,rr,Bal)=>apply('nat_mod_eq_add_left_cancel_prime',[p,rr,b,n],[
 mtrans(p,add(n,rr),0,add(n,b),msym(p,0,add(n,rr)),msym(p,add(n,b),0,Bal))])
const negTwoBody=transportRow(p,0,2,b,z,rr=>negMod(2,b,rr,balanceTwo),signOf(modeNegTwo,p,b,z,bNodvd,negTwoIff))
const getB=obtain(q,eq(p,s(q)),posPred(p,apply('nat_prime_pos',[p])),obtain(b,eq(q,s(b)),posPred(q,qPos),
 have(eq(p,s(s(b))),via(s(q),'hyp',congr(t,s(t),q,s(b))),negTwoBody)))
lemma('scope_jacobi_prime_negtwo_code',[p,z],[NegTwo,Pr(p),neg(eq(p,2)),S(p,0,2,z)],C(modeNegTwo,p,z),getB)

const predNoDvd=intro(conflict(q,p,change(t=>lt(q,t),s(q),p,sym(),refl(s(q))),dvdLE(p,q,'hyp',intro(mp(eq(p,1),apply('nat_prime_ne_one',[p]),via(s(q),'hyp',rw(q,0,'hyp','ring')))))))
const predBalance=changeM(p,add(1,q),0,p,0,use('nat_modulus_mod_eq_zero',p),rw(p,s(q),'hyp','ring'))
const critHs=(a,p,l,w)=>[Pr(p),neg(M(p,a,0)),Q(p,2,l),Pow(a,l,w)]
const critProof=left(Dichotomy,right(Beta))
const crit=invoke([h0,h1,h2,h3],critHs(h0,h1,h2,h3),iff(Sq(h1,h0),M(h1,h3,1)),[q,p,l,w],['hyp',intro(mp(dvd(p,q),predNoDvd,apply('mod_eq_zero_dvd',[p,q]))),'hyp','hyp'],critProof)
const predSign=apply('scope_qr_sign_square_iff',[p,q,q,l,w,w],['hyp','hyp','hyp','hyp',use('nat_mod_eq_refl',p,w),crit])
const halfHs=[Pr(p),neg(eq(p,2)),Q(p,2,l)]
const half=apply('scope_qr_odd_prime_half',[p,l])
const halfParity=iff(Ev(l),fav(modeNegOne,p))
const nonzero2=intro(mp(eq(0,2),ne(0,2,witness(1)),sym()))
for(const j of oddVals) {
 const B=add(mul(8,u),j-1),target=add(mul(4,u),(j-1)/2)
 const bal=addRightCan(add(l,l),B,1,via(s(add(l,l)),'ring',p,sym(half),add(mul(8,u),j),sym(identity(p,8,u,j)),'ring'))
 const lEq=mulCancel(l,target,2,via(add(l,l),'ring',B,bal,'ring'),nonzero2)
 const evenTarget=(j===1||j===5)?witness(add(mul(2,u),j===5?1:0),'ring'):
 intro(mp(dvd(2,target),change(v=>neg(dvd(2,v)),add(mul(2,add(mul(2,u),j===7?1:0)),1),target,'ring',use('nat_two_not_dvd_two_mul_add_one',add(mul(2,u),j===7?1:0))),evenDvd(target)))
 const evenProof=val(modeNegOne,j)===1?change(t=>Ev(t),target,l,sym(lEq),evenTarget):
 change(t=>neg(Ev(t)),target,l,sym(lEq),evenTarget)
 const favPr=val(modeNegOne,j)===1?favProof(modeNegOne,p,j):favDeny(modeNegOne,p,j)
 const br=val(modeNegOne,j)===1?both(intro(favPr),intro(evenProof)):both(intro(absurd(mp(Ev(l),evenProof))),intro(absurd(mp(fav(modeNegOne,p),favPr))))
 lemma('scope_jacobi_negone_half_case_'+j,[p,l],[...halfHs,R(p,8,j)],halfParity,readQ(p,8,u,br))
}
const oddP=reverse(oneMod(p),neg(eq(p,2)),apply('nat_prime_mod_two_eq_one_iff_ne_two',[p]))
const halfFav=have(oneMod(p),oddP,oddBranches(p,halfParity,j=>apply('scope_jacobi_negone_half_case_'+j,[p,l])))
lemma('scope_jacobi_negone_half',[p,l],halfHs,halfParity,halfFav)
const sqFav=both(intro(forward(Ev(l),fav(modeNegOne,p),apply('scope_jacobi_negone_half',[p,l]),forward(Sq(p,q),Ev(l),predSign))),
 intro(reverse(Sq(p,q),Ev(l),predSign,reverse(Ev(l),fav(modeNegOne,p),apply('scope_jacobi_negone_half',[p,l])))))
const negOneBody=transportRow(p,0,1,q,z,rr=>negMod(1,q,rr,predBalance),signOf(modeNegOne,p,q,z,predNoDvd,sqFav))
const negOneProof=obtain(q,eq(p,s(q)),posPred(p,apply('nat_prime_pos',[p])),readQ(p,2,l,readPower(q,l,w,negOneBody)))
lemma('scope_jacobi_prime_negone_code',[p,z],[Euler,Pr(p),neg(eq(p,2)),S(p,0,1,z)],C(modeNegOne,p,z),negOneProof)
const F=(c,d,n,z)=>product(cells(c,d),n,z)
const goodAt=(c,d,n,i,p,p1='hyp',p2='hyp',h='hyp')=>invoke([h0,h1],[lt(h0,n),Cell(c,d,h0,h1)],and(Pr(h1),neg(eq(h1,2))),[i,p],[p1,p2],h)
const lastGood=goodAt(c,d,s(n),n,p,refl(s(n)))
const remOne=apply('division_remainder',[1,8,0,1],[both(witness(6),'ring')])
const productOdd=invoke([h0],[Good(c,d,n),F(c,d,n,h0)],oneMod(h0),[u],[apply('scope_jacobi_good_prefix',[c,d,n]),'hyp'],spec(h1,all(h0,impl(Good(c,d,h1),F(c,d,h1,h0),oneMod(h0))),n,use('scope_jacobi_product_odd',c,d)))
const modeAntecedent=mode=>mode[0]==='negone'?Euler:mode[0]==='two'?Two:NegTwo
const primeRow=(mode,p,z)=>[Pr(p),neg(eq(p,2)),S(p,mode[1],mode[2],z)]
const foldHs=(mode,n,v0,z,w)=>[Good(c,d,n),F(c,d,n,v0),J(mode[1],mode[2],c,d,n,z),C(mode,v0,w)]
const prop=(mode,n)=>{const [v0,z,w]=vars('denom symbol character');return every([v0,z,w],impl(...foldHs(mode,n,v0,z,w),M(3,z,w)))}
for(const mode of modes) {
 const kind=mode[0],a=mode[1],A=mode[2]
 const base=gens([v0,z,w],intros(4,have(eq(v0,1),apply('array_product_zero',[c,d,v0]),
  have(C(mode,1,w),change(t=>C(mode,t,w),v0,1,'hyp','hyp'),
  rw(z,1,apply('scope_signed_jacobi_product_zero',[a,A,c,d,z]),rw(w,1,charValue(mode,1,1,w),witnesses([0,0],'ring')))))))
 // The explicit remainder 1 is the positive character in every table.
 const base1=gens([v0,z,w],intros(4,have(eq(v0,1),apply('array_product_zero',[c,d,v0]),
  have(C(mode,1,w),change(t=>C(mode,t,w),v0,1,'hyp','hyp'),
  have(R(1,8,1),remOne,rw(z,1,apply('scope_signed_jacobi_product_zero',[a,A,c,d,z]),rw(w,1,charValue(mode,1,1,w),witnesses([0,0],'ring'))))))))
 const ih=invoke([h0,h1,h2],foldHs(mode,n,h0,h1,h2),M(3,h1,h2),[u,x0,y0],[apply('scope_jacobi_good_prefix',[c,d,n]),'hyp','hyp','hyp'])
 const pOdd=reverse(oneMod(p),neg(eq(p,2)),apply('nat_prime_mod_two_eq_one_iff_ne_two',[p]))
 const chMul=apply('scope_jacobi_chi_'+kind+'_mul',[u,p,y0,x1,w],[productOdd,pOdd,'hyp','hyp',change(t=>C(mode,t,w),v0,mul(u,p),'hyp','hyp')])
 const row=apply('scope_jacobi_prime_'+kind+'_code',[p,x1])
 const eqResult=changeM(3,z,w,mul(x0,x1),w,
 mtrans(3,mul(x0,x1),mul(y0,x1),w,apply('nat_mod_eq_mul_right',[3,x0,y0,x1],[ih]),msym(3,w,mul(y0,x1),chMul)),sym(),'rfl')
 const lift=obtain(y0,C(mode,u,y0),use('scope_jacobi_chi_'+kind+'_total',u),eqResult)
 const signedRow=obtain(q,and(Cell(c,d,n,q),S(q,a,A,x1)),'hyp',unpack([Cell(c,d,n,q),S(q,a,A,x1)],'hyp',
 have(S(p,a,A,x1),change(t=>S(t,a,A,x1),q,p,sameEntry(c,d,n,q,p),'hyp'),have(C(mode,p,x1),row,lift))))
 const step=gens([v0,z,w],intros(4,peelProduct('array_product',[c,d],cells(c,d),n,v0,u,p,
 unpack([Pr(p),neg(eq(p,2))],lastGood,peelProduct('scope_signed_jacobi_product',[a,A,c,d],Row(a,A,c,d),n,z,x0,x1,signedRow)))))
 lemma('scope_jacobi_'+kind+'_fold',[c,d],[modeAntecedent(mode)],all(n,prop(mode,n)),induct(n,base1,step))
}
const primeFull=modes.map(mode=>every([p,z],impl(...primeRow(mode,p,z),C(mode,p,z))))
const foldFull=modes.map(mode=>every([c,d],all(n,prop(mode,n))))
const full=conj(Beta,...primeFull,...foldFull)
lemma('scope_jacobi_supplements_bundle',[],[Two,NegTwo,Euler],full,pack(left(conj(Crit,Dichotomy)), ...modes.map(mode=>gens([p,z],intros(3,apply('scope_jacobi_prime_'+mode[0]+'_code',[p,z])))), ...modes.map(mode=>gens([c,d],apply('scope_jacobi_'+mode[0]+'_fold',[c,d])))))
export {C,fav,modeNegOne,prop,primeRow,foldHs,full}
if(!process.env.JACOBI_SUPP_LIB&&process.env.DEBUG_TRIAL){const {prover}=await import('../../tools/prover.mjs');const req=request(process.argv[2]??'scope_jacobi_supplements_bundle');console.log('proof bytes',JSON.stringify(req).length);const w=prover([]);try{const out=await w.trials([req[0],req[1],'?'],[req[2]]);console.log(JSON.stringify(out.results.map(r=>({ok:r.ok,error:r.error,issues:r.issues?.slice(0,2).map(i=>({reason:i.reason,path:i.path,claim:i.claim,goal:i.goal}))}))));}finally{await w.close()}}
else if(!process.env.JACOBI_SUPP_LIB)await finish(process.argv[2]??'scope_jacobi_supplements_bundle','.work/quadratic-reciprocity')
