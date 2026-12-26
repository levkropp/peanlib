import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeSeqFindBase','ScopeSeqFindClean','ScopeSeqFindPA','ScopeComputationLength','ScopeComputationMapFinite']
const host=('import Mathlib.Data.Seq.Computation\nimport Replay\n'+inc.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+"\nuniverse u\nopen Computation Peanlib.ComputationLength Peanlib.ComputationMapFinite\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Computation."+name;return ['comp_map_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('mem_map',null,`intro α β f a s h
exact memMapPA ${R} f h`),
c('exists_of_mem_map',null,`intro α β f b s h
exact memOfMapPA ${R} h`),
c('terminates_map_iff',null,`intro α β f s
exact mapTermIffPA ${R} f s`),
c('map_congr',null,`intro α β s t f h
exact mapCongrPA ${R} h`),
c('liftRel_map',null,`intro α β γ δ R S s t f g h r
exact liftMapPA ${R} R S h r`)
]
await groupedCohort({stage:process.argv[2],taskId:'seqfind_3e9b2d69b14735b5',cohort:'computation-map-finite',sharedReceipt:'seq-length',host,cases,description:'Actual native computation mapping preserves successful output witnesses through checked pure PA least finite marker and unique result observation. Relational images on actual finite runs and no stream extensional equality.'})
