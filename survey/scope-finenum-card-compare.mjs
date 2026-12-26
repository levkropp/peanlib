import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeFinEnumFinTableBase','ScopeFinEnumFinTableSupport','ScopeFinEnum']
const host=('import Mathlib.Data.FinEnum\nimport Mathlib.Data.Fin.Embedding\nimport Mathlib.Data.Fin.Pigeonhole\nimport Replay\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\nset_option linter.unusedVariables false\nset_option linter.deprecated false\n'+inc.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v\nopen FinEnum Peanlib.FinEnumExact\n').replaceAll('→',' → ')
const c=(name,type,proof)=>{const source='FinEnum.'+name;return ['finenum_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('card_unique',null,`intro α e1 e2
exact cardUniquePA ${R} e1 e2`),
c('card_fin',null,`intro n e
exact cardFinPA ${R} n e`),
c('card_ulift',null,`intro α e1 e2
exact cardULiftPA ${R}`),
c('card_eq_zero_iff',null,`intro α e
exact cardZeroIffPA ${R}`),
c('card_eq_zero',null,`intro α e he
exact (cardZeroIffPA ${R}).mpr he`),
c('card_pos_iff',null,`intro α e
exact cardPosIffPA ${R}`),
c('card_pos',null,`intro α e he
exact (cardPosIffPA ${R}).mpr he`),
c('card_ne_zero',null,`intro α e he
exact Nat.ne_of_gt ((cardPosIffPA ${R}).mpr he)`),
c('card_eq_one',null,`intro α e uq
exact cardOnePA ${R} α`)
]
await groupedCohort({stage:process.argv[2],taskId:process.env.FINENUM_TASK_ID,cohort:'finenum-card',host,cases,description:'Full native FinEnum explicit finite enumerations: PA finite injection/surjection table cardinality law gives enumeration cardinal uniqueness and finite carrier zero/one/positive and lift size, without arbitrary quotient set cardinality or choice.'})
