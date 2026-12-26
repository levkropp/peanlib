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
const baseHost=('import Mathlib.Combinatorics.SimpleGraph.Paths\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc')+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeListNodupIndexBase.lean.inc').split('theorem sortPairIndexPA')[0]+'end Peanlib.ScopeListSum\n'+'\n'+read('survey/ScopeListBasicReverseBase.lean.inc')+'\n'+read('survey/ScopeWalkReverse.lean.inc')+'\n'+read('survey/ScopeWalkNilIndex.lean.inc')+'\n'+read('survey/ScopeWalkEndDarts.lean.inc')+'\n'+read('survey/ScopeWalkSupportRelations.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkBase.lean.inc')+'\n'+read('survey/ScopeWalkSubwalkInfix.lean.inc')+'\n'+read('survey/ScopeWalkConstruct.lean.inc')+'\n'+read('survey/ScopeWalkConstructIndex.lean.inc')+'\n'+read('survey/ScopeWalkConstructInverse.lean.inc')+'\n'+read('survey/ScopeWalkBasicFinite.lean.inc')+'\n'+read('survey/ScopeWalkMapFinite.lean.inc')+'\n'+read('survey/ScopeWalkMapFurther.lean.inc')+'\nuniverse u v\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkMapFurther Peanlib.WalkMapFinite\n\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkBasicFinite Peanlib.WalkConstructInverse Peanlib.WalkDecompose\n').replaceAll('→',' → ').replaceAll('→ g','→g')
const host=baseHost+'\nset_option linter.deprecated false\n'+read('survey/ScopeWalkPathFinite.lean.inc').replace('universe u\n','')+'\n'+read('survey/ScopeWalkPredicates.lean.inc')+'\nopen Peanlib.WalkPredicates\n'
const c=(name,proof)=>{const source='SimpleGraph.Walk.'+name;return ['walk_pred_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const cases=[]
for(const [p,closed,alias] of [['Trail',false,true],['Path',false,true],['Circuit',true,false],['Cycle',true,true]]){
 const low=p.toLowerCase()
 const f=low+'MapLePA'
 const intro='intro V G H h a '+(closed?'p':'b p')
 cases.push(c('is'+p+'_mapLe',intro+'\nexact '+f+' Replay.exportedNegative h'))
 if(alias)cases.push(c('mapLe_is'+p,intro+'\nexact '+f+' Replay.exportedNegative h'))
 cases.push(c('Is'+p+'.of_mapLe',intro+' hp\nexact ('+f+' Replay.exportedNegative h).mp hp'))
 cases.push(c('Is'+p+'.mapLe',intro+' hp\nexact ('+f+' Replay.exportedNegative h).mpr hp'))
}
cases.push(c('isTrail_cons','intro V G a b d h p\nexact trailConsPA Replay.exportedNegative h p'))
cases.push(c('IsTrail.of_cons','intro V G a b d h p hp\nexact ((trailConsPA Replay.exportedNegative h p).mp hp).1'))
cases.push(c('IsTrail.cons','intro V G a b d p hp h hn\nexact (trailConsPA Replay.exportedNegative h p).mpr ⟨hp,hn⟩'))
cases.push(c('IsPath.of_cons','intro V G a b d h p hp\nexact pathConsTailPA Replay.exportedNegative hp'))
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-predicates-mapon',sharedReceipt:'walk-index',host,cases,description:'Actual finite walk graph inclusion preserves each indexed support vertex and unordered edge value exactly by PA length/read bounds; whole IsTrail/IsPath/IsCircuit/IsCycle predicates transport via these complete finite tables, with no quotient equality proof assumptions. Single-edge prefix and native path tail decomposition use verified PA append geometry.'})