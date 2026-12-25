import {helpers as minRows,minFac} from './minfac-helpers.mjs'
import {helpers as scalar,factorization as F} from '../nat-factorization11/factorization-helpers.mjs'
import {entries,vars,eq,le,lt,neg,imp,impl,and,all,every,gens,gen,intro,intros,mp,invoke,lemma,apply,use,sym} from '../../tools/calculus.mjs'
import {divides as dvd,prime as Pr} from '../../tools/sequence.mjs'
import {zero,leLt,ne} from '../../tools/order.mjs'
const [n,m,e,j]=vars('mfN mfM mfE mfJ')
import {change} from '../../tools/order.mjs'
const neOne=ne(1,n,'hyp')
const neNOne=intro(mp(eq(1,n),neOne,sym()))
const primeM=invoke([j],[minFac(n,j)],Pr(j),[m],['hyp'],apply('scope_minfac_prime',[n],[neNOne]))
const dM=invoke([j],[minFac(n,j)],dvd(j,n),[m],['hyp'],use('scope_minfac_dvd',n))
const nNe0=intro(mp(eq(0,n),ne(0,n,leLt(0,1,n,zero(1),'hyp')),sym()))
const posE=invoke([j],[F(n,m,j)],lt(0,j),[e],['hyp'],apply('scope_factorization_pos_of_dvd',[n,m],[primeM,nNe0,dM]))
const neE=intro(mp(eq(0,e),ne(0,e,posE),sym()))
lemma('scope_minfac_factorization_nonzero',[n],[lt(1,n)],every([m,e],impl(minFac(n,m),F(n,m,e),neg(eq(e,0)))),gens([m,e],intros(2,neE)))
import {obtain} from '../../tools/calculus.mjs'
const zeroPrem=every([m,e],impl(minFac(n,m),F(n,m,e),eq(e,0)))
const k=vars('factorValue')[0]
const zeroE=invoke([j,k],[minFac(n,j),F(n,j,k)],eq(k,0),[m,e])
const neEAt=invoke([j,k],[minFac(n,j),F(n,j,k)],neg(eq(k,0)),[m,e],['hyp','hyp'],apply('scope_minfac_factorization_nonzero',[n]))
lemma('scope_minfac_factorization_false',[n],[lt(1,n),zeroPrem],'bot',obtain(m,minFac(n,m),use('scope_minfac_total',n),obtain(e,F(n,m,e),use('scope_factorization_total',n,m),mp(eq(e,0),neEAt,zeroE))))
export const helpers=[...scalar,...minRows,...[...entries].filter(([id])=>/^scope_minfac_factorization_(nonzero|false)$/.test(id)).map(([id,r])=>[id,r.formula,r.script])]
