
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeProdLexGraph','ScopeProdLexOrder']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Prod.Lex\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeProdLex Peanlib.ScopeProdLexOrder\n'
const c=(source,type,intro,proof)=>['prod_lex_order_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]



const cases=[]
for(const n of ['Prod.Lex.toLex_le_toLex','Prod.Lex.le_iff'])cases.push(c(n,'∀ {α:Type u} {β:Type v} [LT α] [LE β] {p q:α×β},Prod.Lex (·<·) (·≤·) p q↔p.1<q.1∨p.1=q.1∧p.2≤q.2','α β inst1 inst2 p q','exact lexIffPA certificate _ _ p q'))
for(const n of ['Prod.Lex.toLex_ge_toLex','Prod.Lex.le_iff._to_dual_1'])cases.push(c(n,'∀ {α:Type u} {β:Type v} [LT α] [LE β] {p q:α×β},Prod.Lex (·<·) (·≤·) q p↔q.1<p.1∨p.1=q.1∧q.2≤p.2','α β inst1 inst2 p q','exact lexSwapCasePA certificate _ _ p q'))
for(const n of ['Prod.Lex.toLex_lt_toLex','Prod.Lex.lt_iff'])cases.push(c(n,'∀ {α:Type u} {β:Type v} [LT α] [LT β] {p q:α×β},Prod.Lex (·<·) (·<·) p q↔p.1<q.1∨p.1=q.1∧p.2<q.2','α β inst1 inst2 p q','exact lexIffPA certificate _ _ p q'))
for(const n of ['Prod.Lex.toLex_gt_toLex','Prod.Lex.lt_iff._to_dual_1'])cases.push(c(n,'∀ {α:Type u} {β:Type v} [LT α] [LT β] {p q:α×β},Prod.Lex (·<·) (·<·) q p↔q.1<p.1∨p.1=q.1∧q.2<p.2','α β inst1 inst2 p q','exact lexSwapCasePA certificate _ _ p q'))
cases.push(
c('Prod.Lex.monotone_fst','∀ {α:Type u} {β:Type v} [Preorder α] [LE β] (p q:α×β),Prod.Lex (·<·) (·≤·) p q→p.1≤q.1','α β inst1 inst2 p q h','exact lexFstMonoPA certificate p q h'),
c('Prod.Lex.monotone_fst_ofLex','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {p q:α×β},Prod.Lex (·<·) (·≤·) p q→p.1≤q.1','α β inst1 inst2 p q h','exact lexFstMonoPA certificate p q h'),
c('WCovBy.fst_ofLex','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {p q:α×β},(Prod.Lex (·<·) (·≤·) p q∧∀ {z:α×β},Prod.Lex (·<·) (·<·) p z→¬Prod.Lex (·<·) (·<·) z q)→p.1≤q.1∧∀ {c:α},p.1<c→¬c<q.1','α β inst1 inst2 p q h','exact lexWCovFstPA certificate p q h'),
c('Prod.Lex.instDenselyOrderedLex','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] [DenselyOrdered α] [DenselyOrdered β],DenselyOrdered (Lex (α×β))','α β inst1 inst2 den1 den2','exact lexDensePA certificate'),
c('Prod.Lex.instDenselyOrderedLexOfNoMinOrder','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMinOrder β] [DenselyOrdered β],DenselyOrdered (Lex (α×β))','α β inst1 inst2 mn den','exact lexDenseMinPA certificate'),
c('Prod.Lex.instDenselyOrderedLexOfNoMaxOrder','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMaxOrder β] [DenselyOrdered β],DenselyOrdered (Lex (α×β))','α β inst1 inst2 mx den','exact lexDenseMaxPA certificate'),
c('Prod.Lex.noMinOrder_of_left','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMinOrder α],NoMinOrder (Lex (α×β))','α β inst1 inst2 mn','exact lexNoMinLeftPA certificate'),
c('Prod.Lex.noMaxOrder_of_left','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMaxOrder α],NoMaxOrder (Lex (α×β))','α β inst1 inst2 mx','exact lexNoMaxLeftPA certificate'),
c('Prod.Lex.noMinOrder_of_right','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMinOrder β],NoMinOrder (Lex (α×β))','α β inst1 inst2 mn','exact lexNoMinRightPA certificate'),
c('Prod.Lex.noMaxOrder_of_right','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMaxOrder β],NoMaxOrder (Lex (α×β))','α β inst1 inst2 mx','exact lexNoMaxRightPA certificate')
)
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'prod-lex-order',sharedReceipt:'sumtag-core',host,cases,description:'Actual native lexicographic product order views and generated duals, monotonic first coordinate and weak-cover transport, dense and no-extremum witnesses through the PA two-case lex relation graph.'})
