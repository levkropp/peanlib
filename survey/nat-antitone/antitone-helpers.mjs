import '../../tools/proofs.mjs'
import {entries,vars,s,le,lt,impl,every,gens,intros,lemma,apply} from '../../tools/calculus.mjs'
import {log as L,clog as C} from '../../tools/graphs.mjs'
const [n,a,b,x,y]=vars('logN logA logB logX logY')
lemma('scope_log_antitone_domain',[n,a,b],[le(2,a),le(2,b),le(a,b)],every([x,y],impl(L(b,n,x),L(a,n,y),le(x,y))),gens([x,y],intros(2,apply('log_decreasing_base',[b,a,n,x,y]))))
lemma('scope_clog_antitone_domain',[n,a,b],[le(2,a),le(2,b),le(a,b)],every([x,y],impl(C(b,n,x),C(a,n,y),le(x,y))),gens([x,y],intros(2,apply('clog_decreasing_base',[b,a,n,x,y]))))
export const helpers=[...entries].filter(([id])=>/^scope_(?:c)?log_antitone_domain$/.test(id)).map(([id,r])=>[id,r.formula,r.script])
