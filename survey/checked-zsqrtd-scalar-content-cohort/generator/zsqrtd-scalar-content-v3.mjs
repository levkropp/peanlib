import '../tools/proofs.mjs'
import {request,vars,v,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,pack,both,left,right,unpack,obtain,obtainAll,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,witnesses} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,weaken,posMul,convert,change} from '../tools/order.mjs'
import {divides as dvd,either} from '../tools/sequence.mjs'
import {gcd as G,coprime as C} from '../tools/graphs.mjs'
import {pos,forward,reverse,factor} from '../tools/divisibility.mjs'
import {mulDivides,dividesMul,scaleDvd,unscaleDvd} from '../tools/scaling.mjs'
import {ga,gb,intoG,sameG,commonOne} from '../tools/euclid.mjs'
import {mulCancel} from '../tools/mod-cancel.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const code=()=>vars('positive negative'),Z=code(),A=code(),B=code(),U=code(),V=code(),T=code(),P=code(),Q=code()
const [zp,zn]=Z,[ap,an]=A,[bp,bn]=B
const flat=(...xs)=>xs.flat(),zadd=([p,n],[q,m])=>[add(p,q),add(n,m)],zmul=([p,n],[q,m])=>[add(mul(p,q),mul(n,m)),add(mul(n,q),mul(p,m))]
const zeq=([p,n],[q,m])=>eq(add(p,m),add(n,q))
const znorm=([p,n])=>eq(mul(p,n),0),mag=([p,n])=>add(p,n)
const nul=[0,0],gprod=(T,A,B,U,V)=>[zadd(zmul(A,U),zmul(zmul(T,B),V)),zadd(zmul(A,V),zmul(B,U))]
const sDiv=(Z,A)=>{const U=code();return exists(U,and(znorm(U),zeq(zmul(Z,U),A)))}
const qDiv=(Z,A,B)=>{const U=code(),V=code();return exists(flat(U,V),conj(znorm(U),znorm(V),zeq(zmul(Z,U),A),zeq(zmul(Z,V),B)))}
const sToPair=[znorm(U),zeq(zmul(Z,U),A)],sToPairB=[znorm(V),zeq(zmul(Z,V),B)]
const qParts=[znorm(U),znorm(V),zeq(zmul(Z,U),A),zeq(zmul(Z,V),B)]
const fromQ=obtainAll(flat(U,V),conj(...qParts),'hyp',unpack(qParts,'hyp',both(witnesses(U,both('hyp','hyp')),witnesses(V,both('hyp','hyp')))))
const toQ=unpack([sDiv(Z,A),sDiv(Z,B)],'hyp',obtainAll(U,and(...sToPair),'hyp',unpack(sToPair,'hyp',obtainAll(V,and(...sToPairB),'hyp',unpack(sToPairB,'hyp',witnesses(flat(U,V),pack('hyp','hyp','hyp','hyp')))))))
lemma('quad_scalar_div_iff',flat(Z,A,B),[],['iff',qDiv(Z,A,B),and(sDiv(Z,A),sDiv(Z,B))],both(intro(fromQ),intro(toQ)))
const divZero= witnesses(nul,both('ring','ring'))
lemma('quad_cast_dvd_iff',flat(Z,A),[],['iff',qDiv(Z,A,nul),sDiv(Z,A)],both(intro(left(sDiv(Z,nul),forward(qDiv(Z,A,nul),and(sDiv(Z,A),sDiv(Z,nul)),use('quad_scalar_div_iff',...flat(Z,A,nul))))),intro(reverse(qDiv(Z,A,nul),and(sDiv(Z,A),sDiv(Z,nul)),use('quad_scalar_div_iff',...flat(Z,A,nul)),both('hyp',divZero)))))
lemma('quad_normal_split',Z,[znorm(Z)],either(eq(zp,0),eq(zn,0)),intro(cases(eq(zn,0),eq(zp,0),absurd(mp(eq(zp,0),'hyp')),['dne',intro(mp(eq(0,mul(zp,zn)),ne(0,mul(zp,zn),posMul(zp,zn,pos(zp),pos(zn))),sym()))])))
const zPrem=[znorm(Z),neg(eq(mag(Z),0)),zeq(zmul(Z,A),zmul(Z,B))]
const zx=add(ap,bn),zy=add(an,bp)
const px=mul(zx,zp),py=mul(zy,zp),nx=mul(zx,zn),ny=mul(zy,zn)
const [za,zb]=zmul(Z,A),[zc,zd]=zmul(Z,B),el=add(za,zd),er=add(zb,zc)
const zNonzero=(v,other)=>intro(mp(eq(mag(Z),0),'hyp',rw(v,0,'hyp',rw(other,0,'hyp','ring'))))
const zpos=mulCancel(zx,zy,zp,via(el,rw(zn,0,'hyp','ring'),er,'hyp',rw(zn,0,'hyp','ring')),zNonzero(zp,zn))
const zneg=mulCancel(zx,zy,zn,via(er,rw(zp,0,'hyp','ring'),el,sym(),rw(zp,0,'hyp','ring')),zNonzero(zn,zp))
lemma('quad_scalar_cancel',flat(Z,A,B),zPrem,zeq(A,B),have(either(eq(zp,0),eq(zn,0)),apply('quad_normal_split',Z),cases(zeq(A,B),eq(zp,0),zneg,have(eq(zn,0),mp(neg(eq(zp,0)),'hyp','hyp'),zpos))))
lemma('quad_scalar_pair_cancel',flat(Z,A,B,U,V),[znorm(Z),neg(eq(mag(Z),0)),zeq(zmul(Z,A),zmul(Z,U)),zeq(zmul(Z,B),zmul(Z,V))],and(zeq(A,U),zeq(B,V)),both(apply('quad_scalar_cancel',flat(Z,A,U)),apply('quad_scalar_cancel',flat(Z,B,V))))
const [a,b,g,k,r,s]=vars('magA magB gcd commonDivisor quotientA quotientB'),both0=and(eq(a,0),eq(b,0)),g0=eq(g,0)
const zeroFrom=both(apply('dvd_zero_left',[a],[change(t=>dvd(t,a),g,0,'hyp',ga(a,b,g))]),apply('dvd_zero_left',[b],[change(t=>dvd(t,b),g,0,'hyp',gb(a,b,g))]))
const zeroTo=unpack([eq(a,0),eq(b,0)],'hyp',sameG(0,0,g,0,change(t=>G(0,t,g),b,0,'hyp',change(t=>G(t,b,g),a,0,'hyp','hyp')),use('gcd_zero_left',0)))
lemma('quad_content_zero',[a,b,g],[G(a,b,g)],['iff',g0,both0],both(intro(zeroFrom),intro(zeroTo)))
const gIff=apply('quad_content_zero',[a,b,g])
const posFrom=intros(2,mp(eq(0,g),ne(0,g),sym(reverse(g0,both0,gIff))))
const posTo=intro(pos(g,intro(mp(both0,'hyp',forward(g0,both0,gIff)))))
lemma('quad_content_pos',[a,b,g],[G(a,b,g)],['iff',lt(0,g),neg(both0)],both(posFrom,posTo))
const factorCommon=(r,a)=>change(t=>dvd(mul(g,k),t),mul(g,r),a,'hyp',scaleDvd(g,k,r))
const unitD=apply('dvd_one',[k],[unscaleDvd(g,k,1,change(t=>dvd(mul(g,k),t),g,mul(g,1),'ring',intoG(a,b,g,mul(g,k),factorCommon(r,a),factorCommon(s,b))),intro(mp(eq(0,g),ne(0,g),sym())))])
lemma('quad_content_scaled_coprime',[a,b,g,r,s],[G(a,b,g),lt(0,g),eq(mul(g,r),a),eq(mul(g,s),b)],C(r,s),gen(k,intros(2,unitD)))
const contentResult=exists([r,s],conj(eq(mul(g,r),a),eq(mul(g,s),b),C(r,s)))
lemma('quad_content_exists',[a,b,g],[G(a,b,g),lt(0,g)],contentResult,factor(g,a,r,factor(g,b,s,witnesses([r,s],pack('hyp','hyp',apply('quad_content_scaled_coprime',[a,b,g,r,s]))),gb(a,b,g)),ga(a,b,g)))
// Content divides actual quadratic product coordinates, with normal signed output.
const Dv=(k,A)=>and(dvd(k,A[0]),dvd(k,A[1]))
const splitD=(k,A)=>{const [p,n]=A;return have(either(eq(p,0),eq(n,0)),apply('quad_normal_split',A),cases(Dv(k,A),eq(p,0),
 both(rw(p,0,'hyp',use('divides_zero',k)),rw(n,mag(A),rw(p,0,'hyp','ring'),'hyp')),
 have(eq(n,0),mp(neg(eq(p,0)),'hyp','hyp'),both(rw(p,mag(A),rw(n,0,'hyp','ring'),'hyp'),rw(n,0,'hyp',use('divides_zero',k))))))}
lemma('quad_dvd_normal_parts',[k,...A],[znorm(A),dvd(k,mag(A))],Dv(k,A),splitD(k,A))
lemma('quad_dvd_pair_add',[k,...A,...B],[Dv(k,A),Dv(k,B)],Dv(k,zadd(A,B)),unpack([dvd(k,ap),dvd(k,an)],'hyp',unpack([dvd(k,bp),dvd(k,bn)],'hyp',both(apply('dvd_add',[k,ap,bp]),apply('dvd_add',[k,an,bn])))))
lemma('quad_dvd_pair_mul_left',[k,...A,...B],[Dv(k,A)],Dv(k,zmul(A,B)),unpack([dvd(k,ap),dvd(k,an)],'hyp',both(apply('dvd_add',[k,mul(ap,bp),mul(an,bn)],[mulDivides(k,ap,bp),mulDivides(k,an,bn)]),apply('dvd_add',[k,mul(an,bp),mul(ap,bn)],[mulDivides(k,an,bp),mulDivides(k,ap,bn)]))))
lemma('quad_dvd_pair_mul_right',[k,...A,...B],[Dv(k,B)],Dv(k,zmul(A,B)),unpack([dvd(k,bp),dvd(k,bn)],'hyp',both(apply('dvd_add',[k,mul(ap,bp),mul(an,bn)],[dividesMul(k,ap,bp),dividesMul(k,an,bn)]),apply('dvd_add',[k,mul(an,bp),mul(ap,bn)],[dividesMul(k,an,bp),dividesMul(k,ap,bn)]))))
const [up,un]=U
const dOut=(k,A,U)=>{const [p,n]=A,[u,v]=U;return unpack([dvd(k,p),dvd(k,n)],'hyp',
 have(either(eq(u,0),eq(v,0)),apply('quad_normal_split',U),cases(dvd(k,mag(U)),eq(u,0),
 rw(u,0,'hyp',rw(add(0,v),v,'ring',apply('dvd_remove_left',[k,p,v],['hyp',change(t=>dvd(k,t),n,add(p,v),via(add(n,u),sym(rw(u,0,'hyp','ring')),sym()),'hyp')]))),
 have(eq(v,0),mp(neg(eq(u,0)),'hyp','hyp'),rw(v,0,'hyp',rw(add(u,0),u,'ring',apply('dvd_remove_left',[k,n,u],['hyp',change(t=>dvd(k,t),p,add(n,u),via(add(p,v),sym(rw(v,0,'hyp','ring')),'hyp'),'hyp')])))))))}
lemma('quad_dvd_normal_result',[k,...A,...U],[Dv(k,A),znorm(U),zeq(A,U)],dvd(k,mag(U)),dOut(k,A,U))
const prod=gprod(T,A,B,U,V)
const dA=apply('quad_dvd_normal_parts',[k,...A]),dB=apply('quad_dvd_normal_parts',[k,...B])
const mL=(A,B,h)=>apply('quad_dvd_pair_mul_left',[k,...A,...B],[h]),mR=(A,B,h)=>apply('quad_dvd_pair_mul_right',[k,...A,...B],[h])
const dAdd=(A,B,h,j)=>apply('quad_dvd_pair_add',[k,...A,...B],[h,j])
const dProdRe=dAdd(zmul(A,U),zmul(zmul(T,B),V),mL(A,U,dA),mL(zmul(T,B),V,mR(T,B,dB)))
const dProdIm=dAdd(zmul(A,V),zmul(B,U),mL(A,V,dA),mL(B,U,dB))
const dRe=apply('quad_dvd_normal_result',[k,...prod[0],...P],[dProdRe,'hyp','hyp'])
const dIm=apply('quad_dvd_normal_result',[k,...prod[1],...Q],[dProdIm,'hyp','hyp'])
const cprem=[znorm(A),znorm(B),znorm(P),znorm(Q),zeq(prod[0],P),zeq(prod[1],Q),C(mag(P),mag(Q))]
lemma('quad_primitive_divisor',flat(T,A,B,U,V,P,Q),cprem,C(mag(A),mag(B)),gen(k,intros(2,commonOne(mag(P),mag(Q),k,dRe,dIm))))
const names=['quad_scalar_div_iff','quad_cast_dvd_iff','quad_scalar_pair_cancel','quad_content_zero','quad_content_pos','quad_content_scaled_coprime','quad_content_exists','quad_primitive_divisor']
import {entries} from '../tools/calculus.mjs'
lemma('scope_zsqrtd_scalar_content',[],[],conj(...names.map(n=>{const e=entries.get(n);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(n=>use(n))))
const proof=request('scope_zsqrtd_scalar_content'),task=['pa',proof[1],'?']
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
