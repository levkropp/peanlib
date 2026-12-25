import '../../tools/proofs.mjs'
import {entries,vars,v,s,add,mul,eq,lt,le,neg,imp,impl,and,conj,all,every,ex,gens,gen,intro,intros,mp,both,left,right,unpack,obtain,witness,gap,via,sym,rw,lemma,apply,use,have,invoke,spec,cases,absurd,induct,congr} from '../../tools/calculus.mjs'
import {fib as F,sub as S,gcd as G} from '../../tools/graphs.mjs'
import {readFib,sameFib,setFib,fibValue} from '../../tools/fibonacci.mjs'
const [n,x,y,r,z]=vars('ffN ffX ffY ffR ffZ')
const twice=mul(2,n),odd=add(mul(y,y),mul(x,x)),even=mul(x,r),next=mul(y,add(mul(2,x),y))
const double=apply('fib_double_pair',[n,x,y])
const evenFib=readFib(twice,z,fibValue(twice,z,even,apply('nat_fib_two_mul',[n,z,x,y,x,r],['hyp','hyp',setFib(s(n),add(n,1),y,'ring','hyp'),'hyp','hyp']),'hyp'))
lemma('scope_fastfib_step',[n,x,y,r],[F(n,x),F(s(n),y),S(mul(2,y),x,r)],conj(F(twice,even),F(s(twice),odd),F(s(s(twice)),next)),both(evenFib,both(fibValue(s(twice),add(mul(x,x),mul(y,y)),odd,'ring',left(F(s(s(twice)),add(mul(x,y),mul(y,add(x,y)))),double)),fibValue(s(s(twice)),add(mul(x,y),mul(y,add(x,y))),next,'ring',right(F(s(twice),add(mul(x,x),mul(y,y))),double)))))
const [m,a,b,g,h]=vars('ffM ffA ffB ffG ffH')
lemma('scope_fastfib_strong_dvd',[m,n,a,b,g,z,h],[F(m,a),F(n,b),G(m,n,g),F(g,z),G(a,b,h)],eq(h,z),sym(apply('nat_fib_gcd',[m,n,g,z,a,b,h],['hyp','hyp','hyp','hyp','hyp'])))
export const helpers=[...entries].filter(([id])=>id.startsWith('scope_fastfib_')).map(([id,r])=>[id,r.formula,r.script])
