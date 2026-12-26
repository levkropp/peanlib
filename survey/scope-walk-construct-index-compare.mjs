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
const host=('import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeBinaryEncodingDivBase.lean.inc')+'\n'+arith+'\n'+sub+'\n'+read('survey/ScopeWalkLength.lean.inc').replace('type_of% Replay.exportedNegative',a)+'\n'+read('survey/ScopeWalkIndex.lean.inc').replace('type_of% Replay.exportedNegative',wc)+'\n'+read('survey/ScopeWalkSupport.lean.inc')+'\n'+read('survey/ScopeWalkSupportTake.lean.inc')+'\n'+read('survey/ScopeWalkDartIndex.lean.inc')+'\n'+read('survey/ScopeWalkDartTake.lean.inc')+'\n'+read('survey/ScopeWalkDropLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendLists.lean.inc')+'\n'+read('survey/ScopeWalkAppendDarts.lean.inc')+'\n'+read('survey/ScopeWalkDecompose.lean.inc')+'\n'+read('survey/ScopeWalkConstruct.lean.inc')+'\n'+read('survey/ScopeWalkConstructIndex.lean.inc')+'\nuniverse u\nopen SimpleGraph SimpleGraph.Walk Peanlib.WalkConstruct Peanlib.WalkConstructIndex\n').replaceAll('→',' → ')
const c=(name,type,proof)=>{const source="SimpleGraph.Walk."+name;return ['walk_index_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type||'type_of% @'+source,'\n  '+proof.replaceAll('\n','\n  ')]}
const R='Replay.exportedNegative'


const cases=[
c('support_ofSupport',`∀ {V:Type u} {G:SimpleGraph V} {l:List V} (hne:l≠[]) (hc:List.IsChain G.Adj l),(ofSupportCF l hne hc).support=l`,`intro V G l hne hc
exact supportConstructExactPA ${R} l hne hc`),
c('darts_ofDarts',`∀ {V:Type u} {G:SimpleGraph V} {l:List G.Dart} (hne:l≠[]) (hc:List.IsChain G.DartAdj l),(ofDartsCF l hne hc).darts=l`,`intro V G l hne hc
exact dartsConstructExactPA ${R} l hne hc`),
c('edges_ofDarts',`∀ {V:Type u} {G:SimpleGraph V} {l:List G.Dart} (hne:l≠[]) (hc:List.IsChain G.DartAdj l),(ofDartsCF l hne hc).edges=l.map Dart.edge`,`intro V G l hne hc
exact edgesConstructExactPA ${R} l hne hc`)
]
await groupedCohort({stage:process.argv[2],taskId:'walk_index_8f8cc12d81537381',cohort:'walk-construct-index',sharedReceipt:'walk-index',host,cases,description:'Complete native finite list reconstruction by separately certified PA walk length tally and dependent per-index read, then finite list extensional equality. Edge map observes exactly the reconstructed oriented darts.'})
