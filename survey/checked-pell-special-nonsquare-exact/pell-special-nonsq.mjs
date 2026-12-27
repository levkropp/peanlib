import '../tools/proofs.mjs'
import {vars,v,s,add,mul,eq,lt,le,neg,imp,all,gen,intro,mp,via,sym,congr,lemma,apply,use,have,absurd,witness,request} from '../tools/calculus.mjs'
import {refl,zero,fromEq,trans,plus,times,cancel,conflict,notLe,eqLE,convert,change} from '../tools/order.mjs'
import {sq,sqLE} from '../tools/sqrt.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
const [a,d,n,t]=vars('a d n t')
const hEq=via(add(d,1),'hyp',add(sq(n),1),congr(t,add(t,1),d,sq(n)),'ring') // a² = n²+1
const nLt=notLe(a,n,intro(conflict(sq(n),sq(a),fromEq(s(sq(n)),sq(a),sym()),sqLE(a,n))))
const nsqBound=trans(sq(s(n)),sq(a),s(sq(n)),sqLE(s(n),a),fromEq(sq(a),s(sq(n)),'hyp'))
const doubleZero=cancel(add(n,n),0,s(sq(n)),convert(add(add(n,n),s(sq(n))),add(0,s(sq(n))),sq(s(n)),s(sq(n)),nsqBound))
const nZ=eqLE(n,0,trans(n,add(n,n),0,convert(n,add(n,n),add(n,0),add(n,n),plus(n,n,0,n,refl(n),zero(n))),doubleZero),zero(n))
const aOne=via(s(sq(n)),'hyp',s(sq(0)),congr(t,s(sq(t)),n,0),'ring')
const impossible=conflict(1,sq(a),trans(2,4,sq(a),witness(2),convert(4,sq(a),mul(2,2),sq(a),times(2,a,2,a,'hyp','hyp'))),fromEq(sq(a),1,'hyp'))
lemma('scope_pell_special_nonsquare',[a,d],[lt(1,a),eq(sq(a),add(d,1))],all(n,neg(eq(d,sq(n)))),gen(n,intro(
 have(eq(sq(a),s(sq(n))),hEq,have(lt(n,a),nLt,have(le(add(n,n),0),doubleZero,have(eq(n,0),nZ,have(eq(sq(a),1),aOne,absurd(impossible)))))))))
const proof=request('scope_pell_special_nonsquare'),task=['pa',proof[1],'?']
const w=prover([]);try{console.log('bytes',JSON.stringify(proof).length);const r=await w.verify(task,proof,{receiptMode:'checked',checkerRevision:'0635186e36a48abecdb8b6631ecef31db10b353a'});if(!r.ok){console.log(JSON.stringify((r.trial.issues??[]).map(({goal,path,reason})=>({goal,path,reason}))));process.exitCode=1}else{saveResult(r,process.argv[2]);console.log('actual checked',r.evidence.sha256)}}finally{await w.close()}
