import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const p=r=>r.slice(r.lastIndexOf('theorem exportedNegative')).split(':=')[0].slice('theorem exportedNegative :'.length).trim()
const a=p(read('survey/finite-data/function-iterate-arithmetic/receipt/Replay.lean'))
const s=p(read('survey/finite-data/function-iterate-sub/receipt/Replay.lean'))
const wc=p(read('survey/finite-data/walk-index/receipt/Replay.lean'))
const pc=p(read('survey/finite-data/list-sort-insert-core/receipt/Replay.lean'))
const fc=p(read('survey/finite-data/walk-find/receipt/Replay.lean'))
const rc=p(read('survey/finite-data/list-rotate-compose/receipt/Replay.lean'))
const arith=read('survey/ScopeFunctionIterateGraph.lean.inc').split('theorem itAdd ')[0].replace('type_of% Replay.exportedNegative',a)+'end Peanlib.FunctionIterate\n'
const sub=read('survey/ScopeFunctionIterateSub.lean.inc').split('theorem itPredCompPA')[0].replace('type_of% Replay.exportedNegative',s)+'end Peanlib.FunctionIterate\n'
const host=('import Mathlib.Combinatorics.SimpleGraph.Paths\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc').replace('type_of% Replay.exportedNegative',wc)+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeListBasicFirstIndex.lean.inc').split('theorem basicIdxAtEqCF')[0]+'end Peanlib.ScopeListSum\n'+'def PrefixCert := '+pc+'\n'+read('survey/ScopeWalkFind.lean.inc').replace('type_of% Replay.exportedNegative',fc)+'\n'+read('survey/ScopeWalkFindConsequences.lean.inc')+'\n'+read('survey/ScopeListSortCountPairwise.lean.inc').split('theorem sortTallyPerm')[0]+'end Peanlib.ScopeListSum\n'+read('survey/ScopeWalkFindLists.lean.inc')+'\n'+'namespace Peanlib.ScopeListSum\nuniverse u\n'+read('survey/ScopeListRotate.lean.inc').split('theorem rotGoTake')[1].split('theorem rotAppendLen')[0].replace(/^/,'theorem rotGoTake')+'end Peanlib.ScopeListSum\n'+'def RotateCert := '+rc+'\n'+read('survey/ScopeWalkRotateFinite.lean.inc')+'\n'+read('survey/ScopeWalkPathFinite.lean.inc')+'\n'+read('survey/ScopeWalkPathRotate.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkIndex Peanlib.WalkDartTake Peanlib.WalkDropLists Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkReverse Peanlib.WalkSubwalkBase Peanlib.WalkSubwalkInfix Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkFindLists Peanlib.WalkRotateFinite Peanlib.WalkPathRotate\n').replaceAll('→',' → ')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'

const cases=[]
for(const [kind,func] of [['Trail','trailRotatePA'],['Circuit','circuitRotatePA'],['Cycle','cycleRotatePA']]){
const t=`∀ {V:Type u} {G:SimpleGraph V} {x a:V} [DecidableEq V] {p:G.Walk a a} (h:x∈p.support),`
const lhs=`(rotateCF p x h).Is${kind}`,rhs=`p.Is${kind}`
cases.push(c('is'+kind+'_rotate',t+lhs+'↔'+rhs,`intro V G x a inst p h
exact ${func} ${R} p x h`))
cases.push(c('Is'+kind+'.of_rotate',t+lhs+'→'+rhs,`intro V G x a inst p h hp
exact (${func} ${R} p x h).mp hp`))
cases.push(c('Is'+kind+'.rotate',t+rhs+'→'+lhs,`intro V G x a inst p h hp
exact (${func} ${R} p x h).mpr hp`))
}
await groupedCohort({stage:process.argv[2],taskId:'walk_rotate_9c725b63fdc5f3ff',cohort:'walk-path-rotate',sharedReceipt:'walk-rotate',host,cases,description:'Actual finite trail/circuit/cycle invariance under native first-hit rotation, including six actual source aliases. PA finite split/length and exact list append reconstruction transport nodup and nonemptiness without quotient equality inference.'})
