import {read,here,json,sha,line} from '../../../tools/environment.mjs'
import {translation} from '../../../survey/nat-valuation-more/translate-next.mjs'
import {helpers} from '../../../survey/nat-valuation-more/valuation-helpers-next.mjs'
import {writeFileSync} from 'node:fs'
const num=n=>['num',String(n)],v=i=>['v',i],eq=(a,b)=>['=',a,b],lt=(a,b)=>['lt',a,b],val=(p,n)=>['valuation',p,n]
const both=(a,b)=>['and',a,b],all=x=>['all',x],imp=(a,b)=>['imp',a,b]
const specs=[
 {id:'rat_zero',ast:all(both(eq(val(v(0),num(0)),num(0)),eq(val(v(0),num(1)),num(0)))),proof:['gen',['both',['use','scope_valuation_val_zero_right',v(0)],['use','scope_valuation_val_one_right',v(0)]]]},
 {id:'rat_self',ast:all(imp(lt(num(1),v(0)),both(eq(val(v(0),v(0)),num(1)),eq(val(v(0),num(1)),num(0))))),proof:['gen',['intro',['both',['mp',['lt',1,v(0)],['use','scope_valuation_val_base',v(0)],'hyp'],['use','scope_valuation_val_one_right',v(0)]]]]},
 {id:'valuation_identity',ast:all(all(eq(val(v(1),v(0)), val(v(1),v(0))))),proof:null}
]
for(const row of specs){
 row.task=translation(row.ast).task
 if(!row.proof){
  const helper=helpers.find(([,f])=>JSON.stringify(f)===JSON.stringify(row.task[1]))
  if(!helper)throw Error('no exact functionality helper')
  row.proof=helper[2];row.helper=helper[0]
 }
 row.tasksha=sha(line(row.task))
 console.log(row.id,row.tasksha,row.helper??'direct composition',JSON.stringify(row.proof).slice(0,250))
}
writeFileSync(here('.work/rat-valuation/new-graph/plans.json'),JSON.stringify(specs,null,2)+'\n')
