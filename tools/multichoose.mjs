import {vars,s,add,eq,and,ex,both,unpack,obtain,witness,via,sym,lemma,apply,use} from './calculus.mjs'
import {fromEq,change} from './order.mjs'
import {sub,choose as B,multichoose as MC} from './graphs.mjs'
import {addCan} from './divisibility.mjs'
import {subEq} from './truncated.mjs'
import {readSub,inc} from './log-division.mjs'
import {chooseRow,outside,sameChoose,firstChoose,lastChoose} from './choose.mjs'
import {readChoose} from './pascal.mjs'

const [n,k,r,x,y,z,q]=vars('number size row first second value otherRow')
export const readMulti=(n,k,z,body)=>obtain(z,MC(n,k,z),use('multichoose_total',n,k),body)
export const sameMulti=(n,k,x,y,h,e)=>apply('multichoose_unique',[n,k,x,y],[h,e])
export function openMulti(n,k,z,r,body,h='hyp'){
  const fs=[sub(add(n,k),1,r),B(r,k,z)]
  return obtain(r,and(...fs),h,unpack(fs,'hyp',body))
}

// Eliminate a known difference without assuming an inverse for
// truncated subtraction outside its domain.
const recovered=addCan(x,r,k,via(n,subEq(n,k,x,witness(r,'hyp')),sym()))
lemma('sub_of_sum',[n,k,r],[eq(add(k,r),n)],sub(n,k,r),
  readSub(n,k,x,change(t=>sub(n,k,t),x,r,recovered,'hyp')))
export const exactSub=(n,k,r,e='ring')=>apply('sub_of_sum',[n,k,r],[e])

// A multiset of size k from n symbols is counted by choosing k
// positions in row n+k-1. The row is still defined for n=k=0.
const row=sub(add(n,k),1,r)
lemma('multichoose_total',[n,k],[],ex(z,MC(n,k,z)),
  readSub(add(n,k),1,r,readChoose(r,k,z,witness(z,witness(r,both('hyp','hyp'))))))
const chosen=chooseRow(q,r,k,x,apply('sub_unique',[add(n,k),1,q,r]))
lemma('multichoose_at_row',[n,k,x,r],[MC(n,k,x),row],B(r,k,x),openMulti(n,k,x,q,chosen))
export const multiAt=(n,k,x,r,p,e)=>apply('multichoose_at_row',[n,k,x,r],[p,e])
export const selectAt=(n,k,x,r,p,e='ring')=>multiAt(n,k,x,r,p,exactSub(add(n,k),1,r,e))
lemma('multichoose_unique',[n,k,x,y],[MC(n,k,x),MC(n,k,y)],eq(x,y),
  openMulti(n,k,x,r,sameChoose(r,k,x,y,'hyp',multiAt(n,k,y,r))))
lemma('nat_multichoose_eq',[n,k,x,r,y],[MC(n,k,x),row,B(r,k,y)],eq(x,y),
  sameChoose(r,k,x,y,multiAt(n,k,x,r)))
lemma('nat_multichoose_zero_right',[n,x],[MC(n,0,x)],eq(x,1),
  openMulti(n,0,x,r,firstChoose(r,x)))
lemma('nat_multichoose_zero_succ',[k,x],[MC(0,inc(k),x)],eq(x,0),
  outside(k,inc(k),x,fromEq(s(k),inc(k),'ring'),selectAt(0,inc(k),x,k)))
lemma('nat_multichoose_one',[k,x],[MC(1,k,x)],eq(x,1),lastChoose(k,x,selectAt(1,k,x,k)))
lemma('nat_multichoose_two',[k,x],[MC(2,k,x)],eq(x,inc(k)),
  apply('nat_choose_succ_self_right',[k,x],[selectAt(2,k,x,inc(k))]))
lemma('nat_multichoose_one_right',[n,x],[MC(n,1,x)],eq(x,n),
  apply('nat_choose_one_right',[n,x],[selectAt(n,1,x,n)]))

const sum=add(n,k)
const up=selectAt(inc(n),inc(k),z,inc(sum))
const leftPart=selectAt(n,inc(k),x,sum)
const rightPart=selectAt(inc(n),k,y,sum)
lemma('nat_multichoose_succ_succ',[n,k,z,x,y],[MC(inc(n),inc(k),z),MC(n,inc(k),x),MC(inc(n),k,y)],
  eq(z,add(x,y)),via(add(y,x),apply('nat_choose_succ_succ_prime',[sum,k,z,y,x],[up,rightPart,leftPart]),'ring'))
