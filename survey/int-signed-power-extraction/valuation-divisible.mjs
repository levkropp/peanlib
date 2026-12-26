import {vars,v,add,mul,eq,neg,imp,lemma,request,witness,via,congr,cases,have,mp,sym} from '../../tools/calculus.mjs'
import {either,divides} from '../../tools/sequence.mjs'
import {json,here} from '../../tools/environment.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
const [u,vv,k,w,t]=vars('u vv k w t')
const goal=divides(k,u)
lemma('scope_valuation_multiple_disjoint',[u,vv,k,w],[eq(add(u,vv),mul(k,w)),either(eq(u,0),eq(vv,0))],goal,
  cases(goal,eq(u,0),
    witness(0,via(0,'ring',sym())),
    have(eq(vv,0),mp(neg(eq(u,0)), 'hyp','hyp'),
      witness(w,via(add(u,vv),sym(),via(add(u,0),congr(t,add(u,t),vv,0),'ring'))))))
const req=request('scope_valuation_multiple_disjoint')
const work=prover(json('pa.json')); const out=here('.work/int-prime-reuse/valuation-divisible-proof')
try{const r=await work.verify([req[0],req[1],'?'],req); console.log(r.ok,r.kernel,r.trial?.issues); if(!r.ok||!r.kernel)process.exitCode=1; else saveResult(r,out)}finally{await work.close()}
