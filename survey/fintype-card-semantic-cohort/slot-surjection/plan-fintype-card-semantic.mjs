import {vars,v,lt,le,eq,and,every,gens,intros,lemma,apply,use,ap,obtainAll,left,right,request} from '../../tools/calculus.mjs'
import {entry} from '../../tools/sequence.mjs'
import {sameEntry} from '../../tools/entry.mjs'
import {valid,readValid,tabulate,tabulated} from '../../tools/tabulate.mjs'
import {mapsInto,injective,surjective} from '../../tools/finite.mjs'
import {eqLE} from '../../tools/order.mjs'
import {json,save,sha,line,here} from '../../tools/environment.mjs'
const [a,b,c,d,n,m,i,j,x]=vars('oldTable stride newTable newStride domain codomain i j x')
const pre=(i,x)=>and(lt(x,n),entry(a,b,x,i))
tabulate('fin_preimage_table',[a,b,n],pre)
const mp=gens([i,x],intros(2,left(entry(a,b,x,i),readValid(pre,c,d,m,i,x))))
const ip=gens([i,j,x],intros(4,sameEntry(a,b,x,i,j,right(lt(x,n),readValid(pre,c,d,m,i,x)),right(lt(x,n),readValid(pre,c,d,m,j,x)))))
lemma('finite_surjection_size',[a,b,n,m],[surjective(a,b,n,m)],le(m,n),
  obtainAll([c,d],valid(pre,c,d,m),tabulated('fin_preimage_table',[a,b,n],pre,m,'hyp'),
    ap(use('finite_injection_size',n,m,c,d),[mapsInto(c,d,m,n),mp],[injective(c,d,m),ip])))
const mpSurj=ap(use('finite_surjection_size',a,b,n,m),[surjective(a,b,n,m),'hyp'])
lemma('finite_bijection_size',[m,n,a,b],[mapsInto(a,b,n,m),injective(a,b,n),surjective(a,b,n,m)],eq(n,m),
  eqLE(n,m,ap(use('finite_injection_size',m,n,a,b),[mapsInto(a,b,n,m),'hyp'],[injective(a,b,n),'hyp']),mpSurj))
const req=request('finite_bijection_size'),base=json('.work/fin-functions/plans.json')[0],library=json('pa.json'),known=new Set(library.map(x=>x[0])),full=req[2],custom=full[1].filter(x=>!known.has(x[0]))
const old=base.proof,defs=[...new Map([...old[1],...custom].map(x=>[x[0],x])).values()],task=['pa',['and',base.ast,req[1]],'?'],proof=['library',defs,['both',old[2],full[2]]]
save('.work/fintype-card-semantic-task.json',JSON.stringify({task,proof,ast:task[1],id:'fintypecard_'+sha(line(task)).slice(0,16)}))

