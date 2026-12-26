import '../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,exists,ex,gen,gens,intro,intros,mp,both,left,right,unpack,obtain,obtainAll,witness,via,sym,rw,lemma,apply,use,have,invoke,spec,induct,absurd,request} from '../tools/calculus.mjs'
import {refl,zero,trans,plus,weaken,change,convert,eqLE} from '../tools/order.mjs'
import {modEq as M,remainder as R,sub} from '../tools/graphs.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {readEntry,sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
import assert from 'node:assert/strict'
const [i,x,y,p,ii,xx]=vars('index x y p ii xx')
const [aa,bb,cc,dd,nn,hh,ss,tt,mm,rr,ssr,uu,vv,ww,yy,zz]=vars('aa bb cc dd length init out1 out2 modulus rem1 rem2 u v w y z')
// Both traces see the same next entry. Offset preservation is proved by PA
// induction, then specialized to equality, a lower bound, or subtraction.
const sameStep=every([i,x,y],impl(lt(i,nn),E(aa,bb,i,x),E(cc,dd,i,y),ex(p,and(E(aa,bb,s(i),add(x,p)),E(cc,dd,s(i),add(y,p))))))
const common=[E(aa,bb,0,hh),E(cc,dd,0,0),E(aa,bb,nn,ss),E(cc,dd,nn,tt),sameStep]
const offsetAt=i=>imp(le(i,nn),every([x,y],impl(E(aa,bb,i,x),E(cc,dd,i,y),eq(x,add(hh,y)))))
const baseOffset=intro(gens([x,y],intros(2,via(hh,sameEntry(aa,bb,0,x,hh),add(hh,0),'ring',change(t=>eq(add(hh,0),add(hh,t)),0,y,sym(sameEntry(cc,dd,0,y,0)),'rfl')))))
const ihOffset=invoke([xx,yy],[E(aa,bb,i,xx),E(cc,dd,i,yy)],eq(xx,add(hh,yy)),[uu,vv],[],mp(le(i,nn),'hyp',weaken(i,nn)))
const sameAt=invoke([ii,xx,yy],[lt(ii,nn),E(aa,bb,ii,xx),E(cc,dd,ii,yy)],ex(p,and(E(aa,bb,s(ii),add(xx,p)),E(cc,dd,s(ii),add(yy,p)))),[i,uu,vv])
const stepParts=[E(aa,bb,s(i),add(uu,p)),E(cc,dd,s(i),add(vv,p))]
const stepEq=via(add(uu,p),sameEntry(aa,bb,s(i),x,add(uu,p)),add(add(hh,vv),p),rw(uu,add(hh,vv),ihOffset),add(hh,add(vv,p)),'ring',rw(add(vv,p),y,sameEntry(cc,dd,s(i),add(vv,p),y)))
const offsetStep=intro(gens([x,y],intros(2,obtain(uu,E(aa,bb,i,uu),readEntry(aa,bb,i),obtain(vv,E(cc,dd,i,vv),readEntry(cc,dd,i),obtain(p,and(...stepParts),sameAt,unpack(stepParts,'hyp',stepEq)))))))
const offsetProof=have(all(i,offsetAt(i)),induct(i,baseOffset,offsetStep),invoke([xx,yy],[E(aa,bb,nn,xx),E(cc,dd,nn,yy)],eq(xx,add(hh,yy)),[ss,tt],[],mp(le(nn,nn),spec(ii,offsetAt(ii),nn),refl(nn))))
const offsetArgs=[aa,bb,cc,dd,nn,hh,ss,tt]
lemma('list_trace_offset',offsetArgs,common,eq(ss,add(hh,tt)),offsetProof)
