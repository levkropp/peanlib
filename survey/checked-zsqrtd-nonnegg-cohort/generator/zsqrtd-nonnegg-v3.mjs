import '../tools/proofs.mjs'
import {request,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,gen,gens,intro,intros,mp,pack,both,left,right,unpack,via,sym,rw,lemma,apply,use,have,spec,invoke,absurd,cases,witness,congr,entries} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,strict,ne,succLe,ltLe,weaken,posMul,convert,change,opposite} from '../tools/order.mjs'
import {either} from '../tools/sequence.mjs'
import {pos} from '../tools/divisibility.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {resolve} from 'node:path'
const [c,d,a,b,ap,an,bp,bn]=vars('c d a b ap an bp bn')
const A=[ap,an],B=[bp,bn],flip=([p,n])=>[n,p],normal=([p,n])=>eq(mul(p,n),0)
const sq=(c,a)=>mul(mul(c,a),a)
const S=(a,c,b,d)=>le(sq(c,a),sq(d,b))
const parts=(c,d,[p,n],[q,m])=>[either(eq(n,0),eq(m,0)),imp(neg(eq(n,0)),S(n,d,q,c)),imp(neg(eq(m,0)),S(m,c,p,d))]
const NN=(c,d,A,B)=>conj(...parts(c,d,A,B))
const nn=NN(c,d,A,B), nnSwap=NN(d,c,B,A),nnNeg=NN(c,d,flip(A),flip(B))
const iff=(a,b)=>['iff',a,b]
const swapOr=(a,b)=>intro(['dne',intro(mp(b,'hyp',mp(neg(a),'hyp','hyp')))])
const swap=(c,d,A,B)=>{const [p,n]=A,[q,m]=B;return unpack(parts(c,d,A,B),'hyp',pack(swapOr(eq(n,0),eq(m,0)),'hyp','hyp'))}
lemma('quad_nonnegg_comm',[c,d,...A,...B],[],iff(nn,nnSwap),both(intro(swap(c,d,A,B)),intro(swap(d,c,B,A))))
const provePP=(c,d,p,q)=>pack(intro(absurd(mp(eq(0,0),'hyp','ring'))),intro(absurd(mp(eq(0,0),'hyp','ring'))),intro(absurd(mp(eq(0,0),'hyp','ring'))))
lemma('quad_nonnegg_positive',[c,d,a,b],[],NN(c,d,[a,0],[b,0]),provePP(c,d,a,b))
const negPos=NN(c,d,[0,a],[b,0]),negLe=S(a,d,b,c)
const negPosForward=unpack(parts(c,d,[0,a],[b,0]),'hyp',cases(negLe,eq(a,0),rw(a,0,'hyp',change(t=>le(t,sq(c,b)),0,sq(d,0),'ring',zero(sq(c,b)))) ,mp(neg(eq(a,0)),'hyp','hyp')))
const negPosReverse=pack(intro('ring'),intro('hyp'),intro(absurd(mp(eq(0,0),'hyp','ring'))))
lemma('quad_nonnegg_neg_pos',[c,d,a,b],[],iff(negPos,negLe),both(intro(negPosForward),intro(negPosReverse)))
const posNeg=NN(c,d,[a,0],[0,b]),posLe=S(b,c,a,d)
const fwd=(P,Q,h)=>left(imp(Q,P),h),rev=(P,Q,h)=>right(imp(P,Q),h)
const Q=NN(d,c,[0,b],[a,0]),leftIff=use('quad_nonnegg_comm',c,d,a,0,0,b),rightIff=use('quad_nonnegg_neg_pos',d,c,b,a)
const posF=mp(Q,fwd(Q,posLe,rightIff),mp(posNeg,fwd(posNeg,Q,leftIff)))
const posR=mp(Q,rev(posNeg,Q,leftIff),mp(posLe,rev(Q,posLe,rightIff)))
lemma('quad_nonnegg_pos_neg',[c,d,a,b],[],iff(posNeg,posLe),both(intro(posF),intro(posR)))
lemma('quad_normal_split',A,[normal(A)],either(eq(ap,0),eq(an,0)),intro(cases(eq(an,0),eq(ap,0),absurd(mp(eq(ap,0),'hyp')),['dne',intro(mp(eq(0,mul(ap,an)),ne(0,mul(ap,an),posMul(ap,an,pos(ap),pos(an))),sym()))])))
// Given graph, one of the three coordinate sign patterns holds. It is the substantive exclusion of both negative.
lemma('quad_nonnegg_cases',[c,d,...A,...B],[nn],either(eq(an,0),eq(bn,0)),left(conj(...parts(c,d,A,B).slice(1))))
// For mixed signs use totality of natural square comparisons.
const totalMixed=(c,d,a,b)=>{
 const L=S(a,d,b,c), R=S(b,c,a,d),N=NN(c,d,[0,a],[b,0]),M=NN(c,d,[a,0],[0,b])
 return intro(mp(R,rev(M,R,use('quad_nonnegg_pos_neg',c,d,a,b)),opposite(sq(d,a),sq(c,b),intro(mp(N,'hyp',mp(L,rev(N,L,use('quad_nonnegg_neg_pos',c,d,a,b))))))))
}
// Formula either(N,M) with both actual signed mixed branches represented.
lemma('quad_nonnegg_mixed_total',[c,d,a,b],[],either(NN(c,d,[0,a],[b,0]),NN(c,d,[a,0],[0,b])),totalMixed(c,d,a,b))
const total= either(nn,nnNeg)
const normalizeCase=(alpha,beta,prf)=>{
 const A1=alpha? [0,an]:[ap,0],B1=beta?[0,bn]:[bp,0]
 const az=alpha?ap:an,bz=beta?bp:bn
 const fA=t=>alpha?[t,an]:[ap,t],fB=t=>beta?[t,bn]:[bp,t]
 const N1=NN(c,d,A1,B1)
 return have(neg(N1),change(t=>neg(NN(c,d,A1,fB(t))),bz,0,'hyp',change(t=>neg(NN(c,d,fA(t),B)),az,0,'hyp','hyp')),
 change(t=>NN(c,d,flip(fA(t)),flip(B)),0,az,sym(),change(t=>NN(c,d,flip(A1),flip(fB(t))),0,bz,sym(),prf)))
}
const pp=normalizeCase(false,false,absurd(mp(NN(c,d,[ap,0],[bp,0]),'hyp',use('quad_nonnegg_positive',c,d,ap,bp))))
const nncase=normalizeCase(true,true,use('quad_nonnegg_positive',c,d,an,bn))
const mixed=(ap0,bp0)=>{
 if(ap0) return normalizeCase(true,false,mp(neg(NN(c,d,[0,an],[bp,0])),use('quad_nonnegg_mixed_total',c,d,an,bp)))
 const N=NN(c,d,[ap,0],[0,bn]),M=NN(c,d,[0,ap],[bn,0]),L=S(bn,c,ap,d),R=S(ap,d,bn,c)
 return normalizeCase(false,true,mp(R,rev(M,R,use('quad_nonnegg_neg_pos',c,d,ap,bn)),opposite(sq(c,bn),sq(d,ap),intro(mp(N,'hyp',mp(L,rev(N,L,use('quad_nonnegg_pos_neg',c,d,ap,bn))))))))
}
const nzB=apply('quad_normal_split',B)
const totalBody=intro(have(either(eq(ap,0),eq(an,0)),apply('quad_normal_split',A),cases(nnNeg,eq(ap,0),
 have(either(eq(bp,0),eq(bn,0)),nzB,cases(nnNeg,eq(bp,0),nncase,have(eq(bn,0),mp(neg(eq(bp,0)),'hyp','hyp'),mixed(true,false)))),
 have(eq(an,0),mp(neg(eq(ap,0)),'hyp','hyp'),have(either(eq(bp,0),eq(bn,0)),nzB,cases(nnNeg,eq(bp,0),mixed(false,true),have(eq(bn,0),mp(neg(eq(bp,0)),'hyp','hyp'),pp)))))))
lemma('quad_nonnegg_total',[c,d,...A,...B],[normal(A),normal(B)],total,totalBody)
const negSq=S(s(b),c,0,d)
lemma('quad_not_sqle_succ',[c,d,b],[lt(0,c)],neg(negSq),intro(conflict(0,sq(c,s(b)),posMul(mul(c,s(b)),s(b),posMul(c,s(b),'hyp',succLe(0,b,zero(b))),succLe(0,b,zero(b))),change(t=>le(sq(c,s(b)),t),sq(d,0),0,'ring','hyp'))))
const names=['quad_nonnegg_comm','quad_nonnegg_positive','quad_nonnegg_neg_pos','quad_nonnegg_pos_neg','quad_nonnegg_cases','quad_nonnegg_mixed_total','quad_nonnegg_total','quad_not_sqle_succ']
lemma('scope_zsqrtd_nonnegg',[],[],conj(...names.map(n=>{const e=entries.get(n);return every(e.xs,e.hs.reduceRight((r,h)=>imp(h,r),e.goal))})),pack(...names.map(n=>use(n))))
const proof=request('scope_zsqrtd_nonnegg'),task=['pa',proof[1],'?']
const worker=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const now=Date.now(),r=process.argv.includes('--trial')?await worker.attempt(task,proof[2]):await worker.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{if(r.kernel)saveResult(r,resolve(process.argv[2]));console.log('accepted',Date.now()-now,r.kernel)}}finally{await worker.close()}
