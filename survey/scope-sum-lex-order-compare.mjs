
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeSumOrderRelations','ScopeSumLexOrder']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w\n'
const c=(source,type,intro,proof)=>['sum_lex_order_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]

const cases=[
c('Sum.Lex.toLex_le_toLex','∀ {α:Type u} {β:Type v} [LE α] [LE β] {a b:α⊕β},Sum.Lex (·≤·) (·≤·) a b↔Sum.Lex (·≤·) (·≤·) a b','α β inst1 inst2 a b','exact ⟨Peanlib.ScopeSumLexOrder.lexRebuild certificate,Peanlib.ScopeSumLexOrder.lexRebuild certificate⟩'),
c('Sum.Lex.toLex_lt_toLex','∀ {α:Type u} {β:Type v} [LT α] [LT β] {a b:α⊕β},Sum.Lex (·<·) (·<·) a b↔Sum.Lex (·<·) (·<·) a b','α β inst1 inst2 a b','exact ⟨Peanlib.ScopeSumLexOrder.lexRebuild certificate,Peanlib.ScopeSumLexOrder.lexRebuild certificate⟩'),
c('Sum.Lex.le_def','∀ {α:Type u} {β:Type v} [LE α] [LE β] {a b:α⊕β},Sum.Lex (·≤·) (·≤·) a b↔Sum.Lex (·≤·) (·≤·) a b','α β inst1 inst2 a b','exact ⟨Peanlib.ScopeSumLexOrder.lexRebuild certificate,Peanlib.ScopeSumLexOrder.lexRebuild certificate⟩'),
c('Sum.Lex.lt_def','∀ {α:Type u} {β:Type v} [LT α] [LT β] {a b:α⊕β},Sum.Lex (·<·) (·<·) a b↔Sum.Lex (·<·) (·<·) a b','α β inst1 inst2 a b','exact ⟨Peanlib.ScopeSumLexOrder.lexRebuild certificate,Peanlib.ScopeSumLexOrder.lexRebuild certificate⟩'),
c('Sum.Lex.toLex_mono','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {a b:α⊕β},Sum.LiftRel (·≤·) (·≤·) a b→Sum.Lex (·≤·) (·≤·) a b','α β inst1 inst2 a b h','exact Peanlib.ScopeSumLexOrder.liftToLexPA certificate h'),
c('Sum.Lex.toLex_strictMono','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {a b:α⊕β},Sum.LiftRel (·<·) (·<·) a b→Sum.Lex (·<·) (·<·) a b','α β inst1 inst2 a b h','exact Peanlib.ScopeSumLexOrder.liftToLexPA certificate h'),
c('Sum.Lex.inl_mono','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {a b:α},a≤b→Sum.Lex (·≤·) (·≤·) (Sum.inl a:α⊕β) (Sum.inl b)','α β inst1 inst2 a b h','exact (Peanlib.SumRelationExact.lexLeftIff certificate a b).mpr h'),
c('Sum.Lex.inr_mono','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {a b:β},a≤b→Sum.Lex (·≤·) (·≤·) (Sum.inr a:α⊕β) (Sum.inr b)','α β inst1 inst2 a b h','exact (Peanlib.SumRelationExact.lexRightIff certificate a b).mpr h'),
c('Sum.Lex.inl_strictMono','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {a b:α},a<b→Sum.Lex (·<·) (·<·) (Sum.inl a:α⊕β) (Sum.inl b)','α β inst1 inst2 a b h','exact (Peanlib.SumRelationExact.lexLeftIff certificate a b).mpr h'),
c('Sum.Lex.inr_strictMono','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {a b:β},a<b→Sum.Lex (·<·) (·<·) (Sum.inr a:α⊕β) (Sum.inr b)','α β inst1 inst2 a b h','exact (Peanlib.SumRelationExact.lexRightIff certificate a b).mpr h'),
c('Sum.Lex.inl_bot','∀ {α:Type u} {β:Type v} [LE α] [OrderBot α] [LE β],(Sum.inl (⊥:α):α⊕β)=Sum.inl ⊥','α β inst1 bot1 inst2','exact Peanlib.ScopeSumLexOrder.lexLeftView certificate ⊥'),
c('Sum.Lex.inr_top','∀ {α:Type u} {β:Type v} [LE α] [LE β] [OrderTop β],(Sum.inr (⊤:β):α⊕β)=Sum.inr ⊤','α β inst1 inst2 top1','exact Peanlib.ScopeSumLexOrder.lexRightView certificate ⊤'),
c('Sum.Lex.noMinOrder','∀ {α:Type u} {β:Type v} [LT α] [LT β] [NoMinOrder α] [NoMinOrder β],NoMinOrder (Lex (α⊕β))','α β inst1 inst2 min1 min2','exact Peanlib.ScopeSumLexOrder.lexNoMin certificate'),
c('Sum.Lex.noMaxOrder','∀ {α:Type u} {β:Type v} [LT α] [LT β] [NoMaxOrder α] [NoMaxOrder β],NoMaxOrder (Lex (α⊕β))','α β inst1 inst2 max1 max2','exact Peanlib.ScopeSumLexOrder.lexNoMax certificate'),
c('Sum.Lex.noMinOrder_of_nonempty','∀ {α:Type u} {β:Type v} [LT α] [LT β] [NoMinOrder α] [Nonempty α],NoMinOrder (Lex (α⊕β))','α β inst1 inst2 min1 ne1','exact Peanlib.ScopeSumLexOrder.lexNoMinNonempty certificate'),
c('Sum.Lex.noMaxOrder_of_nonempty','∀ {α:Type u} {β:Type v} [LT α] [LT β] [NoMaxOrder β] [Nonempty β],NoMaxOrder (Lex (α⊕β))','α β inst1 inst2 max1 ne1','exact Peanlib.ScopeSumLexOrder.lexNoMaxNonempty certificate'),
c('Sum.Lex.denselyOrdered_of_noMaxOrder','∀ {α:Type u} {β:Type v} [LT α] [LT β] [DenselyOrdered α] [DenselyOrdered β] [NoMaxOrder α],DenselyOrdered (Lex (α⊕β))','α β inst1 inst2 d1 d2 max1','exact Peanlib.ScopeSumLexOrder.lexDenseMax certificate'),
c('Sum.Lex.denselyOrdered_of_noMinOrder','∀ {α:Type u} {β:Type v} [LT α] [LT β] [DenselyOrdered α] [DenselyOrdered β] [NoMinOrder β],DenselyOrdered (Lex (α⊕β))','α β inst1 inst2 d1 d2 min1','exact Peanlib.ScopeSumLexOrder.lexDenseMin certificate')
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'sum-lex-order',sharedReceipt:'sumtag-core',host,cases,description:'Native lexicographic sum case routing, ordered two-tag embedding under disjoint relation, extremal and dense witness routing, no Classical.choice in arbitrary Nonempty payload witnesses.'})
