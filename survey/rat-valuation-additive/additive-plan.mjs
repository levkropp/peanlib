import {helpers,valuation, valAt} from '../../../survey/nat-valuation-more/valuation-helpers-next.mjs'
import {translation} from '../../../survey/nat-valuation-more/translate-next.mjs'
import {vars,v,all,every,eq,add,le,lt,neg,imp,impl,and,gen,intro,pack,both,apply,invoke,lemma,request,sym,have} from '../../../tools/calculus.mjs'
import {power as P} from '../../../tools/graphs.mjs'
import {prime as Pr,divides as dvd} from '../../../tools/sequence.mjs'
import {forward,reverse} from '../../../tools/divisibility.mjs'
import {change} from '../../../tools/order.mjs'
import {writeFileSync} from 'node:fs'
import {read,here} from '../../../tools/environment.mjs'
const [p,a,b,c,k,x,j]=vars('p a b c k x j')
const valLow=n=>valAt(p,n,e=>le(k,e)); const pd=n=>{const z=v("witnessPow");return all(z,imp(P(p,k,z),dvd(z,n)))}
const hIff=n=>apply('scope_valuation_pow_dvd_iff_prime',[p,n,k])
const hPow=n=>reverse(pd(n),valLow(n),hIff(n),'hyp')
const powDvd=n=>invoke([j],[P(p,k,j)],dvd(j,n),[x],['hyp'],hPow(n))
const plus=change(t=>dvd(x,t),add(a,b),c,'hyp',apply('dvd_add',[x,a,b],[powDvd(a),powDvd(b)]))
const diffA=apply('dvd_remove_left',[x,a,c],[powDvd(a),change(t=>dvd(x,t),b,add(a,c),sym(),powDvd(b))])
const diffB=apply('dvd_remove_left',[x,b,c],[powDvd(b),change(t=>dvd(x,t),a,add(b,c),sym(),powDvd(a))])
const caseProof=proof=>intro(forward(pd(c),valLow(c),hIff(c),gen(x,intro(proof))))
const prop=and(imp(eq(add(a,b),c),valLow(c)),and(imp(eq(add(a,c),b),valLow(c)),imp(eq(add(b,c),a),valLow(c))))
lemma('scope_rat_val_signed_add',[p,a,b,c,k],[Pr(p),neg(eq(a,0)),neg(eq(b,0)),neg(eq(c,0)),valLow(a),valLow(b)],prop,pack(caseProof(plus),caseProof(diffA),caseProof(diffB)))
const num=n=>['num',String(n)],vx=i=>['v',i],eqx=(a,b)=>['=',a,b],ltx=(a,b)=>['lt',a,b],lex=(a,b)=>['le',a,b],val=(p,a)=>['valuation',p,a],sum=(a,b)=>['+',a,b],andx=(a,b)=>['and',a,b],impx=(a,b)=>['imp',a,b],allx=x=>['all',x],notx=x=>['not',x]
const [pv,av,bv,cv,kv]=[4,3,2,1,0].map(vx),h=n=>lex(kv,val(pv,n));let ast=andx(impx(eqx(sum(av,bv),cv),h(cv)),andx(impx(eqx(sum(av,cv),bv),h(cv)),impx(eqx(sum(bv,cv),av),h(cv))))
for(const premise of [['prime',pv],notx(eqx(av,num(0))),notx(eqx(bv,num(0))),notx(eqx(cv,num(0))),h(av),h(bv)].reverse())ast=impx(premise,ast)
for(let i=0;i<5;i++)ast=allx(ast)
const task=translation(ast).task,draft=request('scope_rat_val_signed_add')
if(JSON.stringify(task[1])!==JSON.stringify(draft[1]))throw Error('translated graph mismatch')
const row={id:'rat_val_signed_add',ast,task,proof:draft[2]};writeFileSync(here('.work/rat-valuation/new-graph/additive-plans.json'),JSON.stringify([row],null,2)+'\n');console.log('exact PA graph draft prepared',JSON.stringify(task).length,JSON.stringify(draft[2]).length)
