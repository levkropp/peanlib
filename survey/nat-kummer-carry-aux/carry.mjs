import '../../tools/proofs.mjs'
import {vars,mul,add,eq,lt,le,imp,and,lemma,request,apply,both,intro,gap,congr,via,sym} from '../../tools/calculus.mjs'
import {plusLt,weaken,cancelLt,change} from '../../tools/order.mjs'
import {division as D} from '../../tools/graphs.mjs'
import {prover,saveResult} from '../../tools/prover.mjs'
import {here} from '../../tools/environment.mjs'
const [d,a,b,x,y,q,r,k,t]=vars('divisor firstQ secondQ firstR secondR totalQ totalR excess temp')
const total=add(add(mul(d,a),x),add(mul(d,b),y)),parts=add(x,y),floors=add(a,b),next=add(floors,1)
const eqn=eq(add(mul(d,q),r),total)
const known=apply('division_quotient',[total,d,q,r],[both('hyp','hyp')])
const firstD=both('hyp','ring')
const firstQ=apply('division_quotient',[total,d,floors,parts],[firstD])
const no=apply('quotient_unique',[total,d,q,floors],[known,firstQ])
const belowDouble=plusLt(x,d,y,d,'hyp',weaken(y,d,'hyp'))
const smallK=cancelLt(k,d,d,change(t=>lt(t,add(d,d)),parts,add(k,d),
  via(add(d,k),sym(),'ring'),belowDouble))
const secondSplit=via(add(mul(d,floors),add(d,k)),'ring',
 add(mul(d,floors),parts),congr(t,add(mul(d,floors),t),add(d,k),parts),'ring')
const secondD=both(smallK,secondSplit)
const secondQ=apply('division_quotient',[total,d,next,k],[secondD])
const yes=apply('quotient_unique',[total,d,q,next],[known,secondQ])
lemma('scope_choose_carry_quotient_cases',[d,a,b,x,y,q,r],[eqn,lt(r,d),lt(x,d),lt(y,d)],
 and(imp(lt(parts,d),eq(q,floors)),imp(le(d,parts),eq(q,next))),
 both(intro(no),intro(gap(k,d,parts,yes))))
const w=prover([])
try {
 const req=request('scope_choose_carry_quotient_cases'),task=[req[0],req[1],'?']
 const r=await w.verify(task,req)
 console.log(r.ok,r.kernel,JSON.stringify(r.trial?.issues?.slice(0,3).map(e=>({reason:e.reason,path:e.path,goal:e.goal}))))
 if(r.ok&&r.kernel)saveResult(r,here('.work/choose-carry-count/certificate'))
} finally{await w.close()}
