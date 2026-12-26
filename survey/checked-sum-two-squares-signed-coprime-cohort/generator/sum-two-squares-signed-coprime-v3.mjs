import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,ap,pack,both,left,right,unpack,obtain,obtainAll,gap,witness,witnesses,via,sym,rw,lemma,apply,use,have,spec,invoke,induct,absurd,cases,congr,request,entries} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,prev,succLe,opposite,conflict,strict,ne,ltLe,leLt,weaken,eqLE,convert,change,notLe,notLt,unsucc,plusLt,timesLt,cancelLt,cancelMulLt,posSucc,posPred,posMul} from '../tools/order.mjs'
import {divides as dvd,prime as Pr} from '../tools/sequence.mjs'
import {coprime as C,gcd as G,modEq as M} from '../tools/graphs.mjs'
import {mtrans,msym,changeM} from '../tools/modular.mjs'
import {pos,factor} from '../tools/divisibility.mjs'
import {primeNu,primeSplit} from '../tools/prime.mjs'
import {mulDivides,scaleDvd} from '../tools/scaling.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {commonOne,ga,gb,intoG,useG,dvdZero} from '../tools/euclid.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [n,x,y,p,u,t,a,b,g,d,k,z]=vars('n x y prime inverse t a b gcd d k z')
const sq=x=>mul(x,x),sum=(x,y)=>add(sq(x),sq(y)),S=eq(n,sum(x,y)),Root=n=>{const a=v('root');return ex(a,M(n,add(sq(a),1),0))}
const zeroA=(a,b)=>eqLE(a,0,trans(a,sq(a),0,use('self_le_square',a),trans(sq(a),sum(a,b),0,witness(sq(b),'ring'),fromEq(sum(a,b),0,via(sum(x,y),'ring',sym())))),zero(a))
lemma('s2s_cop_zero',[x,y],[eq(0,sum(x,y))],and(eq(x,0),eq(y,0)),both(zeroA(x,y),zeroA(y,x)))
const bothZero=apply('s2s_cop_zero',[x,y],[via(n,sym(),'hyp')])
lemma('s2s_cop_positive',[n,x,y],[S,C(x,y)],lt(0,n),pos(n,intro(
unpack([eq(x,0),eq(y,0)],bothZero,
mp(C(0,0),use('nat_not_coprime_zero_zero'),change(z=>C(z,0),x,0,'hyp',change(z=>C(x,z),y,0,'hyp','hyp')))))))
const pDvdSq=mulDivides(p,x,x,'hyp')
const pDvdSum=change(z=>dvd(p,z),n,sum(x,y),'hyp','hyp')
const pDvdY=cases(dvd(p,y),dvd(p,y),'hyp',primeSplit(p,y,y,'hyp',apply('dvd_remove_left',[p,sq(x),sq(y)],[pDvdSq,pDvdSum])))
lemma('s2s_cop_norm_coprime',[n,x,y],[S,C(x,y)],C(x,n),
apply('coprime_of_no_common_prime',[x,n],[gen(p,intros(3,mp(eq(p,1),primeNu(p),commonOne(x,y,p,'hyp',pDvdY))))]))
const iv=M(n,mul(x,u),1),Z=mul(y,u)
const ivSq=changeM(n,sq(mul(x,u)),1,sq(mul(x,u)),mul(1,1),apply('nat_mod_eq_mul',[n,mul(x,u),1,mul(x,u),1]))
const zeroScaled=apply('dvd_mod_eq_zero_nat',[n,add(sq(mul(x,u)),sq(Z))],
[witness(sq(u),via(mul(sum(x,y),sq(u)),rw(n,sum(x,y),'hyp'),'ring'))])
const rootMod=mtrans(n,add(sq(Z),1),add(sq(mul(x,u)),sq(Z)),0,
msym(n,add(sq(mul(x,u)),sq(Z)),add(sq(Z),1),
changeM(n,add(sq(mul(x,u)),sq(Z)),add(sq(Z),1),add(sq(mul(x,u)),sq(Z)),add(1,sq(Z)),apply('nat_mod_eq_add_right',[n,sq(mul(x,u)),1,sq(Z)],[ivSq]))),zeroScaled)
lemma('s2s_nat_coprime_root',[n,x,y],[S,C(x,y)],Root(n),
have(C(x,n),apply('s2s_cop_norm_coprime',[n,x,y]),
obtain(u,and(lt(u,n),iv),apply('solve_linear_congruence',[x,n,1,1],[apply('gcd_one_of_coprime',[x,n]),use('one_divides',1),apply('s2s_cop_positive',[n,x,y])]),
unpack([lt(u,n),iv],'hyp',witness(Z,rootMod)))))
const G0=neg(eq(g,0)),gx=eq(mul(g,a),x),gy=eq(mul(g,b),y)
const gd=mul(g,d)
const gdDvd=(x,a)=>change(v=>dvd(gd,v),mul(g,a),x,'hyp',scaleDvd(g,d,a,'hyp'))
const gdInG=intoG(x,y,g,gd,gdDvd(x,a),gdDvd(y,b))
const dOne=factor(gd,g,k,apply('dvd_one',[d],[witness(k,mulCancel(mul(d,k),1,g,via(mul(gd,k),'ring',g,'hyp','ring'),'hyp'))]),gdInG)
lemma('s2s_gcd_quotient_coprime',[x,y,g,a,b],[G(x,y,g),G0,gx,gy],C(a,b),gen(d,intros(2,dOne)))
const nZero=eq(n,0)
const sumGoal=n=>{const [a,b]=vars('x y');return exists([a,b],eq(n,sum(a,b)))}
const decomp=n=>{const [a,b]=vars('a b');return exists([a,b],and(eq(n,mul(sq(a),b)),Root(b)))}
const zeroDecomp=witnesses([0,1],both(via(0,'hyp','ring'),witness(0,use('nat_mod_eq_one',add(sq(0),1),0))))
const scaledIdentity=via(sum(x,y),'hyp',sum(mul(g,a),mul(g,b)),rw(x,mul(g,a),sym(),rw(y,mul(g,b),sym())),'ring')
const gNonzero=intro(mp(eq(n,0),'hyp',via(sum(x,y),'hyp',sum(0,0),rw(x,0,apply('dvd_zero_left',[x],[change(z=>dvd(z,x),g,0,'hyp',ga(x,y,g))]),rw(y,0,apply('dvd_zero_left',[y],[change(z=>dvd(z,y),g,0,'hyp',gb(x,y,g))]))),'ring')))
lemma('s2s_decompose_forward',[n,x,y],[S],decomp(n),
cases(decomp(n),nZero,zeroDecomp,
useG(x,y,g,have(G0,gNonzero,
factor(g,x,a,factor(g,y,b,
have(C(a,b),apply('s2s_gcd_quotient_coprime',[x,y,g,a,b]),
witnesses([g,sum(a,b)],both(scaledIdentity,apply('s2s_nat_coprime_root',[sum(a,b),a,b],['ring','hyp'])))),gb(x,y,g)),ga(x,y,g))))))
// Signed Bezout is reduced to the canonical pair arithmetic cross-sum.
const [xp,xn,yp,yn,up,un,vp,vn]=vars('xp xn yp yn up un vp vn')
const pairDvd=and(dvd(d,xp),dvd(d,xn)),D=dvd(d,add(xp,xn)),Zeq=eq(mul(xp,xn),0)
const zeroDvd=dvdZero(d)
const dZero=(a)=>change(t=>dvd(d,t),0,a,sym(),zeroDvd)
const choosePos=both(dZero(xp),change(z=>dvd(d,z),add(xp,xn),xn,rw(xp,0,'hyp'),'hyp'))
const chooseNeg=both(change(z=>dvd(d,z),add(xp,xn),xp,rw(xn,0,'hyp'),'hyp'),dZero(xn))
lemma('s2s_signed_pair_dvd',[d,xp,xn],[Zeq,D],pairDvd,
cases(pairDvd,eq(xp,0),choosePos,
have(eq(xn,0),['dne',intro(mp(eq(mul(xp,xn),0),apply('product_nonzero',[xp,xn]),'hyp'))],chooseNeg)))
const L=add(add(mul(up,xp),mul(un,xn)),add(mul(vp,yp),mul(vn,yn)))
const R=add(add(mul(un,xp),mul(up,xn)),add(mul(vn,yp),mul(vp,yn)))
const xy=[eq(mul(xp,xn),0),eq(mul(yp,yn),0),eq(L,add(R,1))]
const dOfSum=(a,b)=>apply('dvd_add',[d,a,b])
const dProduct=(a,b)=>change(z=>dvd(d,z),mul(b,a),mul(a,b),'ring',mulDivides(d,b,a,'hyp'))
const dPair=(a,b,c,e)=>apply('dvd_add',[d,mul(a,b),mul(c,e)],[dProduct(a,b),dProduct(c,e)])
const dL=apply('dvd_add',[d,add(mul(up,xp),mul(un,xn)),add(mul(vp,yp),mul(vn,yn))],[dPair(up,xp,un,xn),dPair(vp,yp,vn,yn)])
const dR=apply('dvd_add',[d,add(mul(un,xp),mul(up,xn)),add(mul(vn,yp),mul(vp,yn))],[dPair(un,xp,up,xn),dPair(vn,yp,vp,yn)])
lemma('s2s_signed_bezout_coprime',[xp,xn,yp,yn,up,un,vp,vn],xy,C(add(xp,xn),add(yp,yn)),
gen(d,intros(2,unpack([dvd(d,xp),dvd(d,xn)],apply('s2s_signed_pair_dvd',[d,xp,xn]),
unpack([dvd(d,yp),dvd(d,yn)],apply('s2s_signed_pair_dvd',[d,yp,yn]),
apply('dvd_one',[d],[apply('dvd_remove_left',[d,R,1],[dR,change(z=>dvd(d,z),L,add(R,1),'hyp',dL)])]))))))
lemma('s2s_signed_coprime_root',[n,xp,xn,yp,yn,up,un,vp,vn],[eq(n,sum(add(xp,xn),add(yp,yn))),...xy],Root(n),
apply('s2s_nat_coprime_root',[n,add(xp,xn),add(yp,yn)],['hyp',apply('s2s_signed_bezout_coprime',[xp,xn,yp,yn,up,un,vp,vn])]))
const proof=request('s2s_signed_coprime_root'),task=['pa',proof[1],'?'];console.log('bytes',JSON.stringify(proof).length)
const worker=prover([]);try{const now=Date.now(),r=await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify(r.trial.issues??r.trial));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('checked',Date.now()-now,'ms',r.evidence.verification.producerCommand)}}finally{await worker.close()}
