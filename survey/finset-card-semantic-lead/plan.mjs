import {vars,v,lt,le,eq,and,every,gens,intros,lemma,apply,use,ap,obtainAll,left,right,request} from '../../tools/calculus.mjs'
import {entry} from '../../tools/sequence.mjs'
import {sameEntry} from '../../tools/entry.mjs'
import {valid,readValid,tabulate,tabulated} from '../../tools/tabulate.mjs'
import {mapsInto,injective,surjective} from '../../tools/finite.mjs'
import {json,save,sha,line,here} from '../../tools/environment.mjs'
import {mkdirSync} from 'node:fs'
const [a,b,c,d,n,m,i,j,x]=vars('oldTable stride newTable newStride domain codomain i j x')
const pre=(i,x)=>and(lt(x,n),entry(a,b,x,i))
tabulate('fin_preimage_table',[a,b,n],pre)
const mp=gens([i,x],intros(2,left(entry(a,b,x,i),readValid(pre,c,d,m,i,x))))
const ip=gens([i,j,x],intros(4,sameEntry(a,b,x,i,j,right(lt(x,n),readValid(pre,c,d,m,i,x)),right(lt(x,n),readValid(pre,c,d,m,j,x)))))
lemma('finite_surjection_size',[a,b,n,m],[surjective(a,b,n,m)],le(m,n),
  obtainAll([c,d],valid(pre,c,d,m),tabulated('fin_preimage_table',[a,b,n],pre,m,'hyp'),
    ap(use('finite_injection_size',n,m,c,d),[mapsInto(c,d,m,n),mp],[injective(c,d,m),ip])))
const req=request('finite_surjection_size'),library=json('pa.json'),known=new Set(library.map(x=>x[0])),full=req[2],custom=full[1].filter(x=>!known.has(x[0])),f=name=>library.find(x=>x[0]===name)[1],task=['pa',['and',f('beta_append'),['and',f('finite_injection_size'),['and',f('finite_missing'),req[1]]]],'?'],proof=['library',custom,['both',['use','beta_append'],['both',['use','finite_injection_size'],['both',['use','finite_missing'],full[2]]]]]
const ns='Peanlib.FinTable.',rows=[]
function add(name,b,ty,host){rows.push({name,task,proof,ast:task[1],id:'finfunctions_'+sha(line(task)).slice(0,16),binders:b,normalizedType:ty,host})}
const map='(f : Fin m → Fin n)',inj='(∀ {i j : Fin m}, f i=f j → i=j)',surj='(∀ y : Fin n, ∃ x : Fin m, f x=y)'
add('Fin.le_of_injective',['m','n','f','h'],'∀ {m n : Nat} '+map+', '+inj+' → m≤n',ns+'leOfInjective certificate f h')
add('Fin.le_of_embedding',['m','n','f'],'∀ {m n : Nat} (f : Function.Embedding (Fin m) (Fin n)), m≤n',ns+'leOfEmbedding certificate f')
add('Fin.lt_of_injective_of_notMem',['m','n','f','h','b','hb'],'∀ {m n : Nat} '+map+', '+inj+' → ∀ {b : Fin n}, (¬ ∃ i : Fin m, f i=b) → m<n',ns+'ltOfInjectiveMissing certificate f h b hb')
add('Fin.le_of_surjective',['m','n','f','h'],'∀ {m n : Nat} '+map+', '+surj+' → n≤m',ns+'leOfSurjective certificate f h')
add('Fin.nonempty_embedding_iff',['n','m'],'∀ {n m : Nat}, Nonempty (Function.Embedding (Fin n) (Fin m)) ↔ n≤m',ns+'nonemptyEmbeddingIff certificate')
mkdirSync(here('.work/fin-functions'),{recursive:true});save('.work/fin-functions/plans.json',JSON.stringify(rows));console.log('planned',rows.length,'new PA helper closure',custom.map(x=>x[0]))
