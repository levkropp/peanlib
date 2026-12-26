import '../../tools/mod-order.mjs'
import {vars,add,le,lt,eq,lemma,apply,request} from '../../tools/calculus.mjs';
import {modEq as M} from '../../tools/graphs.mjs';
import {msym} from '../../tools/modular.mjs';
import {ltLe,plus,refl,eqLE} from '../../tools/order.mjs';
import {json,save,pretty,sha,line} from '../../tools/environment.mjs';
const [m,n,x,y]=vars('modulus low x y');
const one=(a,b,mod)=>apply('nat_mod_eq_le_of_lt_add',[m,a,b],[mod,ltLe(a,add(n,m),add(b,m),'hyp',plus(n,b,m,m,'hyp',refl(m)))]);
lemma('nat_interval_mod_unique',[m,n,x,y],[le(n,x),lt(x,add(n,m)),le(n,y),lt(y,add(n,m)),M(m,x,y)],eq(x,y),eqLE(x,y,one(x,y,'hyp'),one(y,x,msym(m,x,y,'hyp'))));
const r=request('nat_interval_mod_unique'),known=new Set(json('pa.json').map(e=>e[0])),task=['pa',r[1],'?'],proof=['library',r[2][1].filter(e=>!known.has(e[0])),r[2][2]];
save('.work/fin-functions/plans-nat-interval-mod.json',pretty([{name:'Nat.mod_injOn_Ico',task,proof,ast:r[1],id:'natintervalmod_'+sha(line(task)).slice(0,16),binders:['n','m'],normalizedType:"∀ n m:Nat,∀ ⦃x:Nat⦄,x∈List.range' n (n+m-n)→∀ ⦃y:Nat⦄,y∈List.range' n (n+m-n)→x%m=y%m→x=y",host:'Peanlib.NatIntervalMod.injOn certificate n m',normalizedOnly:true,natIntervalModSupport:true,listModSupport:true}]));