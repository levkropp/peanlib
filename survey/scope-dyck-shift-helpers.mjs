import '../tools/proofs.mjs'
import {entries,vars,s,eq,lt,impl,every,conj,lemma,invoke,both,use,request} from '../tools/calculus.mjs'
import {entry as E} from '../tools/sequence.mjs'
import {sameEntry} from '../tools/entry.mjs'
import {prover,saveResult} from '../tools/prover.mjs'
import {mkdirSync} from 'node:fs'
import {join,resolve} from 'node:path'
const [a,b,c,d,e,f,L,i,u,v,j,x]=vars('originalCode originalStride nestedCode nestedStride denestedCode denestedStride length index up down instIndex instValue')
const shiftA=every([j,x],impl(lt(j,L),E(a,b,j,x),E(c,d,s(j),x))),shiftB=every([j,x],impl(lt(j,L),E(e,f,j,x),E(c,d,s(j),x)))
const x1=invoke([j,x],[lt(j,L),E(a,b,j,x)],E(c,d,s(j),x),[i,u]),x2=invoke([j,x],[lt(j,L),E(e,f,j,x)],E(c,d,s(j),x),[i,v])
lemma('scope_dyck_shift_inverse',[a,b,c,d,e,f,L,i,u,v],[shiftA,shiftB,lt(i,L),E(a,b,i,u),E(e,f,i,v)],eq(u,v),sameEntry(c,d,s(i),u,v,x1,x2))
