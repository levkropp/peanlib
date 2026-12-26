import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const graph=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0]+'end Peanlib.FunctionIterate\n'
const core=read('survey/ScopeComputationBindCore.lean.inc').split('def bindCF')[0].replace('open Computation Peanlib.ComputationLength','open Computation')+'end Peanlib.ComputationBindCore\n'
const host=('import Mathlib.Data.WSeq.Basic\nimport Replay\nset_option linter.unnecessarySeqFocus false\n'+graph+'\n'+core+'\n'+read('survey/ScopeWSeqClean.lean.inc')+'\n'+read('survey/ScopeWSeqDrop.lean.inc')+"\nuniverse u\nopen Stream' Stream'.WSeq Peanlib.WSeqClean Peanlib.WSeqDrop\n").replaceAll('→',' → ')
const c=(name,type,proof)=>{const source="Stream'.WSeq."+name;return ['wseq_drop_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('dropn_add',`∀ {α:Type u} (s:WSeq α) (m n:Nat),dropCF s (m+n)=dropCF (dropCF s m) n`,`intro α s m n
exact dropAddPA ${R} s m n`),
c('dropn_tail',`∀ {α:Type u} (s:WSeq α) (n:Nat),dropCF (tailCF s) n=dropCF s (n+1)`,`intro α s n
exact dropTailPA ${R} s n`),
c('get?_add',`∀ {α:Type u} (s:WSeq α) (m n:Nat),getCF s (m+n)=getCF (dropCF s m) n`,`intro α s m n
exact getAddPA ${R} s m n`),
c('get?_tail',`∀ {α:Type u} (s:WSeq α) (n:Nat),getCF (tailCF s) n=getCF s (n+1)`,`intro α s n
exact getTailPA ${R} s n`)
]
await groupedCohort({stage:process.argv[2],taskId:'funiter_0a2929b959e9b4b4',cohort:'wseq-drop',sharedReceipt:'function-iterate-arithmetic',host,cases,description:'Actual native weak sequence finite skip and computation observation index composition via audited clean corecursor and PA addition/successor recurrence, no arbitrary stream extensionality.'})
