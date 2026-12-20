import {vars,le,lt,add,mul,every,impl,lower,lemma} from './calculus.mjs'
import {linearScript} from './linear-search.mjs'

// The statements are checked against separate translations pinned from
// the declarations. No solver output is added as a new Peanis rule.
function linear(name,xs,hs,goal){
  const result=linearScript(lower(every(xs,impl(...hs,goal))))
  if(!result.proof)throw Error(name+': '+result.reason)
  let d=result.proof
  for(let i=0;i<xs.length+hs.length;i++)d=d[1]
  lemma(name,xs,hs,goal,d)
}
const [a,b,c,d]=vars('a b c d')
linear('sum_pos_left',[a,b],[lt(0,a)],lt(0,add(a,b)))
linear('sum_pos_right',[a,b],[lt(0,a)],lt(0,add(b,a)))

const three=x=>mul(3,x),twice=x=>mul(2,x),node=(x,y)=>add(add(x,y),1)
const abc=[a,b,c],abcd=[...abc,d],ab=node(a,b),bc=node(b,c),sz=add(bc,d)
const upper=le(three(sz),add(mul(16,a),9)),left=le(bc,three(d)),mid=le(b,three(c))
linear('ordnode_merge',abc,[lt(three(a),node(b,c)),mid],le(twice(add(a,b)),add(mul(9,c),5)))
linear('ordnode_node4l_1',abcd,[upper,left,mid],lt(b,add(three(a),1)))
linear('ordnode_node4l_2',abc,[le(ab,three(c))],mid)
linear('ordnode_node4l_3',abc,[le(twice(c),ab),le(a,three(b))],le(c,three(b)))
linear('ordnode_node4l_4',abcd,[le(three(a),sz),left,mid],le(ab,three(node(c,d))))
linear('ordnode_node4l_5',abcd,[upper,le(twice(d),bc),le(c,three(b))],le(node(c,d),three(ab)))
const lowerBound=le(three(a),add(b,c)),high=add(mul(9,a),3)
linear('ordnode_rotate_l_1',abc,[lowerBound,le(c,three(b))],le(a,three(b)))
linear('ordnode_rotate_l_2',abc,[le(twice(add(b,c)),high),lt(b,twice(c))],lt(b,add(three(a),1)))
linear('ordnode_rotate_l_3',abc,[lowerBound,lt(b,twice(c))],lt(add(a,b),three(c)))
linear('ordnode_rotate_l_4',[a,b],[le(twice(b),high)],le(three(b),add(mul(16,a),9)))
