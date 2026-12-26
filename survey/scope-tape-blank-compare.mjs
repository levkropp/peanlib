import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeSeqPrefix']
const br=read('survey/finite-data/list-sort-insert-core/receipt/Replay.lean')
const ar=read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean')
const prevType=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const graph=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',prevType(ar))+'end Peanlib.FunctionIterate\n'
const host=('import Mathlib.Computability.TuringMachine.Tape\nimport Mathlib.Data.Stream.Init\nimport Mathlib.Data.Seq.Basic\nimport Replay\n'+inc.map(f=>{let x=read('survey/'+f+'.lean.inc');return f==='ScopeSeqPrefix'?x.replace('type_of% Replay.exportedNegative',prevType(br)):x}).join('\n')+'\n'+graph+'\n'+read('survey/ScopeStreamTake.lean.inc')+'\n'+read('survey/ScopeStreamTakeFurther.lean.inc')+'\n'+read('survey/ScopeTapeBlank.lean.inc')+"\nuniverse u v\nopen Turing Peanlib.TapeBlank\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Turing."+name;return ['tape_blank_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('BlankExtends.trans',null,`intro α inst l r t h1 h2
exact blankTransPA ${R} h1 h2`),
c('BlankExtends.below_of_le',null,`intro α inst l r t h1 h2 h
exact blankBelowPA ${R} h1 h2 h`),
c('BlankExtends.above_of_le',null,`intro α inst l r t h1 h2 h
exact blankAbovePA ${R} h1 h2 h`),
c('BlankRel.trans',null,`intro α inst l r t h1 h2
exact blankRelTransPA ${R} h1 h2`),
c('BlankRel.equivalence',null,`intro α inst
exact blankEquivPA ${R} α`)
]
await groupedCohort({stage:process.argv[2],taskId:'streamtake_6c86dbabaa3efc95',cohort:'tape-blank',sharedReceipt:'stream-take',host,cases,description:'Actual native finite Turing tape blank-extension relation and equivalence via checked PA list-length arithmetic and finite indexed suffix cancellation. No quotient setoid equality or choice.'})
