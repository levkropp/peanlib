import './rough-full-pa-graph.mjs'
import {entries,and,both,lemma,use,request} from '../../tools/calculus.mjs'
import fs from 'node:fs'
lemma('scope_rough_reciprocal_complete_bundle',[],[],and(entries.get('beta_append').formula,entries.get('scope_rough_reciprocal_complete_graph').formula),both(use('beta_append'),use('scope_rough_reciprocal_complete_graph')))
const req=request('scope_rough_reciprocal_complete_bundle')
fs.mkdirSync('.work/rough-full-pa-build',{recursive:true});fs.writeFileSync('.work/rough-full-pa-build/plan.json',JSON.stringify(req))
console.log('proof bytes',JSON.stringify(req).length)
