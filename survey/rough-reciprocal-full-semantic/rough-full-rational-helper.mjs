import '../../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,and,conj,pack,lemma,request,use,apply,mp,intro,both,via,sym,congr,invoke} from '../../tools/calculus.mjs'
import {quotient as Q,power as P,sqrt as Root} from '../../tools/graphs.mjs'
import {refl,zero,trans,plus,times,change,notLe,timesLt,conflict,posSucc,posMul} from '../../tools/order.mjs'
import {stepPower} from '../../tools/power.mjs'
import {samePower} from '../../tools/recursion.mjs'
import {powPos} from '../../tools/fact.mjs'
import fs from 'node:fs'
const [N,p,q,S,D,W,B,A,R,c,m,r,j,x,y,z]=vars('recipN recipP recipQ recipS recipD recipW recipB recipA recipR recipC recipM recipRoot recipJ recipX recipY recipZ')
const first=times(mul(p,q),N,D,D,'hyp',refl(D))
const second=times(mul(S,D),mul(N,W),p,p,'hyp',refl(p))
const stepLeft=add(mul(mul(p,q),D),mul(mul(S,D),p))
const stepRight=add(mul(N,D),mul(mul(N,W),p))
const step=plus(mul(mul(p,q),D),mul(N,D),mul(mul(S,D),p),mul(mul(N,W),p),first,second)
lemma('scope_reciprocal_sum_step',[N,p,q,S,D,W],[le(mul(p,q),N),le(mul(S,D),mul(N,W))],
  le(mul(add(q,S),mul(p,D)),mul(N,add(D,mul(p,W)))),
  change(z=>le(z,mul(N,add(D,mul(p,W)))),stepLeft,mul(add(q,S),mul(p,D)),'ring',
    change(z=>le(stepLeft,z),stepRight,mul(N,add(D,mul(p,W))),'ring',step)))

