import './faulhaber-bernoulli-spec.mjs'
import {vars,add,eq,conj,exists,lemma,apply,invoke,witnesses,pack} from '../tools/calculus.mjs'
import {choose as C} from '../tools/graphs.mjs'
import {readChoose} from '../tools/pascal.mjs'
const [n,a,b,z,q,x,y]=vars('n a b z q x y')
const e=invoke([x,y],[C(n,a,x),C(n,b,y)],eq(x,y),[z,q],['hyp','hyp'],apply('nat_choose_symm_of_eq_add',[n,a,b]))
lemma('faulhaber_choose_symm_full',[n,a,b],[eq(n,add(a,b))],exists([z,q],conj(C(n,a,z),C(n,b,q),eq(z,q))),readChoose(n,a,z,readChoose(n,b,q,witnesses([z,q],pack('hyp','hyp',e)))))
