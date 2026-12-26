import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const p=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const a=p(read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean'))
const s=p(read('survey/finite-data/function-iterate-sub/receipt/Replay.lean'))
const wc=p(read('survey/finite-data/walk-index/receipt/Replay.lean'))
const pc=p(read('survey/finite-data/list-sort-insert-core/receipt/Replay.lean'))
const arith=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',a)+'end Peanlib.FunctionIterate\n'
const sub=read('survey/ScopeFunctionIterateSub.lean.inc').split('theorem itPredCompPA')[0].replace('type_of% Replay.exportedNegative',s)+'end Peanlib.FunctionIterate\n'
const host=('import Mathlib.Combinatorics.SimpleGraph.Paths\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeWalkConstruct.lean.inc')+'\n'+read('survey/ScopeWalkConstructIndex.lean.inc')+'\n'+read('survey/ScopeWalkConstructInverse.lean.inc')+'\n'+read('survey/ScopeWalkBasicFinite.lean.inc')+'\n'+read('survey/ScopeWalkReverseDarts.lean.inc')+'\n'+read('survey/ScopeWalkOpsFinite.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkBasicFinite Peanlib.WalkConstructInverse Peanlib.WalkDecompose Peanlib.WalkOpsFinite Peanlib.WalkSubwalkBase\n').replaceAll('→',' → ')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'



const cases=[
c('append_nil',null,`intro V G a b p
exact walkAppendNilPA ${R} p`),
c('append_assoc',null,`intro V G a b d e p q r
exact appendAssocPA ${R} p q r`),
c('append_concat',null,`intro V G a b d e p q h
exact appendConcatPA ${R} p q h`),
c('concat_append',null,`intro V G a b d e p h q
exact concatAppendPA ${R} p h q`),
c('append_reverseAux',null,`intro V G a b d e p q r
exact appendReverseAuxPA ${R} p q r`),
c('reverseAux_append',null,`intro V G a b d e p q r
exact reverseAuxAppendPA ${R} p q r`),
c('reverseAux_eq_reverse_append',null,`intro V G a b d p q
exact reverseAuxEqPA ${R} p q`),
c('concat_ne_nil',null,`intro V G a b p h eq
exact Nat.ne_of_gt (concatPositivePA ${R} p h) (congrArg Walk.length eq)`),
c('concat_inj',null,`intros
apply concatInjPA ${R}
assumption`),
c('nil_append_iff',null,`intro V G a b d p q
exact appendNilIffPA ${R}`),
c('Nil.append',null,`intro V G a b d p q hp hq
exact (appendNilIffPA ${R}).mpr ⟨hp,hq⟩`),
c('nil_reverse',null,`intro V G a b p
exact nilReversePA ${R}`),
c('support_eq_concat',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b),p.support=p.support.dropLast.concat b`,`intro V G a b p
exact supportConcatEndPA ${R} p`),
c('cons_tail_eq',`∀ {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (h:¬p.Nil),Walk.cons (adjStartSndPA ${R} p h) p.tail=p`,`intro V G a b p h
exact consTailPA ${R} p h`),
c('concat_dropLast',null,`intro V G a b p h
exact concatDropLastPA ${R} p h`),
c('exists_cons_eq_concat',null,`intro V G a b d h p
exact consExistsConcatPA ${R} h p`),
c('exists_concat_eq_cons',null,`intro V G a b d p h
exact concatExistsConsPA ${R} p h`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-ops-finite',sharedReceipt:'walk-index',host,cases,description:'Actual native finite walk algebra over append/concat/reverseAux and complete native dart/support index reconstruction. PA length, bounded endpoint reads, sum-zero and finite dependent equality, with constructive endpoint/last-edge witnesses.'})
