import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Combinatorics.Derangements.Finite\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopeListFoldMore.lean.inc')+'\n'+read('survey/ScopeDerangements.lean.inc').split('theorem baseZeroPA')[0]+'\nend Peanlib.ScopeDerangements\n'+read('survey/ScopeDerangementsParity.lean.inc')+'\nopen Peanlib.ScopeDerangements\n'
const c=(source,type,proof)=>['derange_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const cases=[
c('numDerangements_succ','∀ n:Nat,Int.ofNat (numDerangements (n+1))=Int.sub (Int.mul (Int.ofNat (n+1)) (Int.ofNat (numDerangements n))) (Int.pow (-1) n)','intro n\nexact signedSuccPA Replay.exportedNegative n')
]
await groupedCohort({stage:process.argv[2],taskId:'derange_parity_bbabc10883c87c8c',cohort:'derangements-parity',host,cases,description:'Complete PA adjacent derangement parity recurrence via even/odd nested induction and total beta-table graph; clean stock signed Int evaluation realizes both parity clauses and exact native full source formula.'})
