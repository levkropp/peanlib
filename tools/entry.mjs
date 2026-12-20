// Convert the orientation and multiplication order of the remainder graph
// used by the earlier Landau ports to those of the released Mertens goal.
import {vars,v,s,add,mul,eq,lt,le,ex,all,imp,lemma,apply,use,
  witness,obtain,pack,left,right,via,sym,congr,gen,intro} from './calculus.mjs'
import {at,readAt,sameAt} from './beta.mjs'
import {entry,modulus,decomposition} from './sequence.mjs'
const [a,b,i,x,y,q,h]=vars('code stride i x y quotient product')
const m=modulus(b,i)
const qq=decomposition(a,m,x,q)
const back=eq(add(mul(m,q),x),a)
lemma('rp_entry_cell',[a,b,i,x],[entry(a,b,i,x)],at(a,b,i,x),
  pack(left(ex(q,qq)),obtain(q,qq,right(lt(x,m)),witness(q,via(add(mul(q,m),x),
    congr(h,add(h,x),mul(m,q),mul(q,m),use('mul_comm',m,q)),sym())))))
lemma('rp_cell_entry',[a,b,i,x],[at(a,b,i,x)],entry(a,b,i,x),
  pack(left(ex(q,back)),obtain(q,back,right(lt(x,m)),witness(q,via(add(mul(m,q),x),sym(),
    congr(h,add(h,x),mul(m,q),mul(q,m),use('mul_comm',m,q)))))))
export const cellOf=(a,b,i,x,d)=>apply('rp_entry_cell',[a,b,i,x],[d])
export const entryOf=(a,b,i,x,d)=>apply('rp_cell_entry',[a,b,i,x],[d])
lemma('rp_entry_read',[a,b,i],[],ex(x,entry(a,b,i,x)),
  obtain(x,at(a,b,i,x),readAt(a,b,i),witness(x,entryOf(a,b,i,x))))
lemma('rp_entry_single',[a,b,i,x,y],[entry(a,b,i,x),entry(a,b,i,y)],eq(x,y),
  sameAt(a,b,i,x,y,cellOf(a,b,i,x),cellOf(a,b,i,y)))
export const readEntry=(a,b,i)=>use('rp_entry_read',a,b,i)
export const sameEntry=(a,b,i,x,y,p,q)=>apply('rp_entry_single',[a,b,i,x,y],[p,q])
lemma('rp_entry_bound',[a,b,i,x],[entry(a,b,i,x)],le(x,a),
  obtain(q,qq,right(lt(x,m)),witness(mul(q,m),via(add(mul(q,m),x),use('add_comm',x,mul(q,m)),sym()))))
