
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeListSparseMatcherBase','ScopeProdCompareGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Prod.Lex\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdCompare\n'
const c=(source,type,intro,proof)=>['prod_compare_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const cases=[
c('Prod.Lex.instOrientedOrdLex','∀ {α:Type u} {β:Type v} [Ord α] [Ord β] [Std.OrientedOrd α] [Std.OrientedOrd β],Std.OrientedCmp (prodLexCmp (@compare α _) (@compare β _))','α β inst1 inst2 ord1 ord2','exact cmpLexOrientedPA certificate (@compare α _) (@compare β _)'),
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'prod-compare-graph',sharedReceipt:'sumtag-core',host,cases,description:'Actual native lex comparator three-outcome tagged graph (two nested PA bits), order reversal/swap and transitive isLE propagation with strict-left/right comparison laws, full raw source type kernel comparison.'})
