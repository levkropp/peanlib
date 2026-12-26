import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const graph=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0]+'end Peanlib.FunctionIterate\n'
const host=('import Mathlib.Data.Seq.Basic\nimport Replay\n'+graph+'\n'+read('survey/ScopeSeqDrop.lean.inc')+"\nuniverse u\nopen Stream' Stream'.Seq Peanlib.SeqDrop\n").replaceAll('→',' → ')
const c=(name,type,proof)=>{const source="Stream'.Seq."+name;return ['seq_drop_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('drop_get?',null,`intro α n m s
exact dropReadPA ${R} s n m`),
c('dropn_add',null,`intro α s m n
exact dropAddPA ${R} s m n`),
c('dropn_tail',null,`intro α s n
exact dropTailPA ${R} s n`),
c('head_dropn',null,`intro α s n
exact headDropPA ${R} s n`),
c('drop_succ_cons',null,`intro α x s n
exact dropSuccConsPA ${R} x s n`),
c('drop_nil',null,`intro α n
exact dropNilPA ${R} α n`)
]
await groupedCohort({stage:process.argv[2],taskId:'funiter_0a2929b959e9b4b4',cohort:'seq-drop',sharedReceipt:'function-iterate-arithmetic',host,cases,description:'Actual native Seq finite delay and bounded index shift recursion through certified pure PA addition/successor laws, no arbitrary stream extensional equality.'})
