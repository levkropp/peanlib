import {helpers as minRows,minFac} from './minfac-helpers.mjs'
import {helpers as scalar,factorization as F} from '../../survey/nat-factorization-range-product-exact/factorization-helpers.mjs'
import {entries,vars,eq,le,lt,neg,imp,impl,and,all,every,gens,gen,intro,intros,mp,invoke,lemma,apply,use,sym} from '../../tools/calculus.mjs'
import {divides as dvd,prime as Pr} from '../../tools/sequence.mjs'
import {zero,leLt,ne} from '../../tools/order.mjs'
const [n,m,e,j]=vars('mfN mfM mfE mfJ')
const nNeOne=intro(mp(lt(1,1),use('lt_irrefl',1),['subst',lt(1,['v',0]),n,1,'hyp','hyp']))
import {change} from '../../tools/order.mjs'
const neOne=ne(1,n,'hyp')
const neNOne=intro(mp(eq(1,n),neOne,sym()))
const primeM=invoke([j],[minFac(n,j)],Pr(j),[m],['hyp'],apply('scope_minfac_prime',[n],[neNOne]))
const dM=invoke([j],[minFac(n,j)],dvd(j,n),[m],['hyp'],use('scope_minfac_dvd',n))
const nNe0=intro(mp(eq(0,n),ne(0,n,leLt(0,1,n,zero(1),'hyp')),sym()))
const posE=invoke([j],[F(n,m,j)],lt(0,j),[e],['hyp'],apply('scope_factorization_pos_of_dvd',[n,m],[primeM,nNe0,dM]))
const neE=intro(mp(eq(0,e),ne(0,e,posE),sym()))
lemma('scope_minfac_factorization_nonzero',[n],[lt(1,n)],every([m,e],impl(minFac(n,m),F(n,m,e),neg(eq(e,0)))),gens([m,e],intros(2,neE)))
export const helpers=[...scalar,...minRows,...[...entries].filter(([id])=>id==='scope_minfac_factorization_nonzero').map(([id,r])=>[id,r.formula,r.script])]
