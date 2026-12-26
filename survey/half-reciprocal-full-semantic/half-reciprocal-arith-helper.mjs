import '../../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,and,conj,pack,lemma,request,use,apply,mp,intro,both,via,sym,congr,invoke} from '../../tools/calculus.mjs'
import {quotient as Q,power as P,sqrt as Root} from '../../tools/graphs.mjs'
import {refl,zero,trans,plus,times,change,notLe,timesLt,conflict,posSucc,posMul} from '../../tools/order.mjs'
import {stepPower} from '../../tools/power.mjs'
import {samePower} from '../../tools/recursion.mjs'
import {powPos} from '../../tools/fact.mjs'
import fs from 'node:fs'
const [N,p,q,S,D,W,B,A,R,c,m,r,j,x,y,z]=vars('recipN recipP recipQ recipS recipD recipW recipB recipA recipR recipC recipM recipRoot recipJ recipX recipY recipZ')
const lowR=notLe(B,R,'hyp')
const sumLess=change(z=>le(z,add(B,B)),add(A,s(R)),s(add(A,R)),'ring',plus(A,B,s(R),B,'hyp',lowR))
const impossible=change(z=>lt(z,N),add(A,R),N,'hyp',
  change(z=>lt(add(A,R),z),add(B,B),N,sym(),sumLess))
const halfLower=['dne',intro(mp(lt(N,N),use('lt_irrefl',N),impossible))]
const BS=trans(B,R,S,halfLower,'hyp')
const BD=trans(mul(B,D),mul(S,D),mul(N,W),times(B,S,D,D,BS,refl(D)),'hyp')
const finalBound=change(z=>le(mul(B,D),z),mul(N,W),mul(B,add(W,W)),
  via(mul(add(B,B),W),congr(z,mul(z,W),N,add(B,B)),'ring'),BD)
const tooHigh=timesLt(add(W,W),D,B,B,notLe(D,add(W,W),'hyp'),'hyp',refl(B))
const revLt=change(z=>lt(z,mul(B,D)),mul(add(W,W),B),mul(B,add(W,W)),'ring',
  change(z=>lt(mul(add(W,W),B),z),mul(D,B),mul(B,D),'ring',tooHigh))
lemma('scope_reciprocal_half_cancel',[B,N,A,R,S,D,W],[lt(0,B),eq(N,add(B,B)),eq(add(A,R),N),le(A,B),le(R,S),le(mul(S,D),mul(N,W))],le(D,add(W,W)),
  ['dne',intro(conflict(mul(B,add(W,W)),mul(B,D),revLt,finalBound))])
const binary=invoke([j,x,y],[P(2,j,x),P(2,j,y)],P(mul(2,2),j,mul(x,y)),[c,m,m],['hyp','hyp'],use('power_mul_bases',2,2))
const four=change(z=>P(z,c,mul(m,m)),mul(2,2),4,'ring',binary)
const nEq=samePower(4,s(c),N,mul(mul(m,m),4),'hyp',stepPower(4,c,mul(m,m),four))
const fourRoot=mul(2,m),square=mul(fourRoot,fourRoot),half=mul(fourRoot,m)
const nSquare=via(mul(mul(m,m),4),'ring',sym(nEq))
const knownRoot=change(z=>Root(z,fourRoot),square,N,nSquare,use('sqrt_square',fourRoot))
const rEq=apply('sqrt_unique',[N,r,fourRoot],['hyp',knownRoot])
const mPositive=powPos(2,c,m,posSucc(1),'hyp')
const hp=posMul(fourRoot,m,posMul(2,m,posSucc(1),mPositive),mPositive)
const nHalf=via(mul(mul(m,m),4),nEq,'ring')
const size=change(z=>le(A,z),mul(m,r),half,via(mul(m,fourRoot),congr(z,mul(m,z),r,fourRoot,rEq),'ring'),'hyp')
lemma('scope_reciprocal_smooth_half',[c,m,N,r,A],[P(2,c,m),P(4,s(c),N),Root(N,r),le(A,mul(m,r))],
  conj(lt(0,half),eq(N,add(half,half)),le(A,half)),pack(hp,nHalf,size))

