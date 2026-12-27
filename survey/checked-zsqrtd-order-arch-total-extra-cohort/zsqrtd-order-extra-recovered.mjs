import './zsqrtd-nonnegg-helpers.mjs'
import {entries,request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,gen,gens,intro,intros,mp,pack,both,left,right,unpack,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,congr} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,ltLe,leLt,weaken,posMul,convert,change,plusLt} from '../tools/order.mjs'
import {pos} from '../tools/divisibility.mjs'
import {either} from '../tools/sequence.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [d,a,b,c,ap,an,bp,bn,cp,cn,ep,en,rP,rN,iP,iN,t]=vars('d a b c ap an bp bn cp cn ep en rp rn ip in t')
const A=[ap,an],B=[bp,bn],C=[cp,cn],D=[ep,en],R=[rP,rN],I=[iP,iN]
const sq=(c,a)=>mul(mul(c,a),a)
const NN=(c,d,[p,n],[q,m])=>conj(either(eq(n,0),eq(m,0)),imp(neg(eq(n,0)),le(sq(d,n),sq(c,q))),imp(neg(eq(m,0)),le(sq(c,m),sq(d,p))))
const archX=add(a,mul(d,b))
const archGoal=le(sq(d,b),sq(1,archX))
const bigger=convert(mul(d,b),archX,add(0,mul(d,b)),archX,plus(0,a,mul(d,b),mul(d,b),zero(a),refl(mul(d,b))))
const pLe=convert(b,mul(d,b),mul(1,b),mul(d,b),times(1,d,b,b,pos(d),refl(b)))
const grow=convert(mul(mul(d,b),mul(d,b)),sq(1,archX),mul(mul(d,b),mul(d,b)),mul(archX,archX),times(mul(d,b),archX,mul(d,b),archX,bigger,bigger))
const zeroArchX=add(a,mul(0,b)),zeroArchSq=sq(1,zeroArchX)
const archZero=change(t=>le(sq(t,b),sq(1,add(a,mul(t,b)))),0,d,sym(),convert(sq(0,b),zeroArchSq,0,zeroArchSq,zero(zeroArchSq)))
const archNonzero=trans(sq(d,b),mul(mul(d,b),mul(d,b)),sq(1,archX),times(mul(d,b),mul(d,b),b,mul(d,b),refl(mul(d,b)),pLe),grow)
const archBound=cases(archGoal,eq(d,0),archZero,archNonzero)
lemma('quad_extra_arch_bound',[d,a,b],[],archGoal,archBound)
lemma('quad_extra_arch',[d,a,b,c],[],NN(d,1,[archX,0],[c,b]),pack(intro(absurd(mp(eq(0,0),'hyp','ring'))),intro(absurd(mp(eq(0,0),'hyp','ring'))),intro(use('quad_extra_arch_bound',d,a,b))))
const normal=([p,n])=>eq(mul(p,n),0)
const sl=([p,n],[q,m])=>le(add(p,m),add(n,q))
const diff=([p,n],[q,m])=>[add(p,m),add(n,q)]
const bal=([p,n],[q,m])=>eq(add(p,m),add(n,q))
const [dp,dn]=diff(C,A)
const rnPos=pos(rN)
const zeroPos= ['dne',intro(mp(eq(0,mul(rP,rN)),ne(0,mul(rP,rN),posMul(rP,rN,pos(rP),pos(rN))),sym()))]
const big=convert(s(dp),add(dp,rN),s(add(0,dp)),add(rN,dp),plusLt(0,rN,dp,dp,rnPos,refl(dp)))
const same=via(add(dn,rP),'hyp',rw(rP,0,'hyp','ring'))
const dpGe=convert(dn,dp,add(ap,cn),add(an,cp),'hyp')
const contra=conflict(dp,dn,change(t=>lt(dp,t),add(dp,rN),dn,same,big),dpGe)
lemma('quad_extra_diff_positive',[...A,...C,...R],[sl(A,C),normal(R),bal(diff(C,A),R)],eq(rN,0),['dne',intro(have(eq(rP,0),zeroPos,absurd(contra)))])
const coordHyp=[sl(A,C),sl(B,D),normal(R),normal(I),bal(diff(C,A),R),bal(diff(D,B),I)]
const coord=NN(d,1,R,I)
const posBoth=apply('quad_nonnegg_positive',[d,1,rP,iP])
lemma('quad_extra_coordinate_order',[d,...A,...B,...C,...D,...R,...I],coordHyp,coord,change(x=>NN(d,1,[rP,x],I),0,rN,sym(apply('quad_extra_diff_positive',[...A,...C,...R])),change(x=>NN(d,1,[rP,0],[iP,x]),0,iN,sym(apply('quad_extra_diff_positive',[...B,...D,...I])),posBoth)))
const ids=['quad_extra_arch','quad_nonnegg_total','quad_extra_coordinate_order']
const full=k=>{const e=entries.get(k);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))}
lemma('scope_quad_order_extra_recovered',[],[],conj(...ids.map(full)),pack(...ids.map(k=>use(k))))
const proof=request('scope_quad_order_extra_recovered'),task=['pa',proof[1],'?']
const w=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const r=await w.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('actual checked',r.evidence.sha256)}}finally{await w.close()}
