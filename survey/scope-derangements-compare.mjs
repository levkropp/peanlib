import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Combinatorics.Derangements.Finite\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeDerangements.lean.inc')+'\nopen Peanlib.ScopeDerangements\n'
const c=(source,type,proof)=>['derange_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const cases=[
c('numDerangements_zero','numDerangements 0=1','exact baseZeroPA Replay.exportedNegative'),
c('numDerangements_one','numDerangements 1=0','exact baseOnePA Replay.exportedNegative'),
c('numDerangements_add_two','∀ n:Nat,numDerangements (n+2)=(n+1)*(numDerangements n+numDerangements (n+1))','intro n\nexact stepPA Replay.exportedNegative n')
]
await groupedCohort({stage:process.argv[2],taskId:'derange_0ff9151e1f2bd6e4',cohort:'derangements',host,cases,description:'Actual Nat derangement recursion, via independently checked complete PA beta table totality, functionality, initialization and adjacent recurrence, with choice-free native graph interpretation and fresh full original theorem types.'})
