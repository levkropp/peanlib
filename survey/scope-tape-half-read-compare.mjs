import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const inc=['ScopeListNodupIndexBase','ScopeListBasicIndexes','ScopeListBasicReverseBase','ScopeListBasicMembership','ScopeSeqPrefix']
const br=read('survey/finite-data/list-sort-insert-core/receipt/Replay.lean')
const ar=read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean')
const prevType=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const graph=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',prevType(ar))+'end Peanlib.FunctionIterate\n'
const host=('import Mathlib.Computability.TuringMachine.Tape\nimport Mathlib.Data.Stream.Init\nimport Mathlib.Data.Seq.Basic\nimport Replay\n'+inc.map(f=>{let x=read('survey/'+f+'.lean.inc');return f==='ScopeSeqPrefix'?x.replace('type_of% Replay.exportedNegative',prevType(br)):x}).join('\n')+'\n'+graph+'\n'+read('survey/ScopeStreamTake.lean.inc')+'\n'+read('survey/ScopeStreamTakeFurther.lean.inc')+'\n'+read('survey/ScopeTapeBlank.lean.inc')+'\n'+(read('survey/ScopeListGetD.lean.inc').split('theorem getDReadPA')[0]+'theorem getDNonePA'+read('survey/ScopeListGetD.lean.inc').split('theorem getDNonePA')[1].split('theorem ')[0]+'end Peanlib.ScopeListSum\n')+read('survey/ScopeTapeHalfRead.lean.inc')+"\nuniverse u v\nopen Turing Peanlib.TapeHalfRead\n").replaceAll('→',' → ').replaceAll('rw [if_neg h];exact Nat.le_refl _','rw [if_neg h]').replaceAll('rw [if_pos h];exact Nat.le_refl _','rw [if_pos h]')
const c=(name,type,proof)=>{const source="Turing."+name;return ['tape_read_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'
const cases=[
c('ListBlank.nth_zero',`∀ {α:Type u} [Inhabited α] (q:BlankCF ${R} α),nthCF ${R} q 0=headCF ${R} q`,`intro α inst q
exact nthZeroPA ${R} q`)
]
await groupedCohort({stage:process.argv[2],taskId:'streamtake_6c86dbabaa3efc95',cohort:'tape-half-read',sharedReceipt:'stream-take',host,cases,description:'Native ListBlank scalar observation on blank-padded finite half tape, clean quotient setoid and getter well-definedness proved via PA index and length arithmetic, no quotient sound assumption.'})
