
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeSumOrderRelations']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w\n'
const c=(source,type,intro,proof)=>['sum_order_rel_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]
const rel=(n,k,b)=>c('Sum.'+n,'∀ {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) '+k+' '+b,'α β r s inst1 inst2','exact Peanlib.ScopeSumOrder.order'+({instReflLiftRel_mathlib:'LiftRefl',instIrreflLiftRel_mathlib:'LiftIrrefl',instIsTransLiftRel:'LiftTrans',instAntisymmLiftRel_mathlib:'LiftAnti',instReflLex_mathlib:'LexRefl',instIrreflLex_mathlib:'LexIrrefl',instIsTransLex:'LexTrans',instAntisymmLex_mathlib:'LexAnti',instTotalLex_mathlib:'LexTotal',instTrichotomousLex_mathlib:'LexTrichot'}[n])+' certificate r s')
const cases=[
rel('instReflLiftRel_mathlib','[Std.Refl r] [Std.Refl s],','Std.Refl (Sum.LiftRel r s)'),
rel('instIrreflLiftRel_mathlib','[Std.Irrefl r] [Std.Irrefl s],','Std.Irrefl (Sum.LiftRel r s)'),
rel('instIsTransLiftRel','[IsTrans α r] [IsTrans β s],','IsTrans (α⊕β) (Sum.LiftRel r s)'),
rel('instAntisymmLiftRel_mathlib','[Std.Antisymm r] [Std.Antisymm s],','Std.Antisymm (Sum.LiftRel r s)'),
rel('instReflLex_mathlib','[Std.Refl r] [Std.Refl s],','Std.Refl (Sum.Lex r s)'),
rel('instIrreflLex_mathlib','[Std.Irrefl r] [Std.Irrefl s],','Std.Irrefl (Sum.Lex r s)'),
rel('instIsTransLex','[IsTrans α r] [IsTrans β s],','IsTrans (α⊕β) (Sum.Lex r s)'),
rel('instAntisymmLex_mathlib','[Std.Antisymm r] [Std.Antisymm s],','Std.Antisymm (Sum.Lex r s)'),
rel('instTotalLex_mathlib','[Std.Total r] [Std.Total s],','Std.Total (Sum.Lex r s)'),
rel('instTrichotomousLex_mathlib','[Std.Trichotomous r] [Std.Trichotomous s],','Std.Trichotomous (Sum.Lex r s)'),
c('Sum.le_def','∀ {α:Type u} {β:Type v} [LE α] [LE β] {a b:α⊕β},a≤b↔Sum.LiftRel (·≤·) (·≤·) a b','α β inst1 inst2 a b','exact ⟨Peanlib.ScopeSumOrder.liftRebuild certificate,Peanlib.ScopeSumOrder.liftRebuild certificate⟩'),
c('Sum.lt_def','∀ {α:Type u} {β:Type v} [LT α] [LT β] {a b:α⊕β},a<b↔Sum.LiftRel (·<·) (·<·) a b','α β inst1 inst2 a b','exact ⟨Peanlib.ScopeSumOrder.liftRebuild certificate,Peanlib.ScopeSumOrder.liftRebuild certificate⟩'),
c('Sum.inl_mono','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {a b:α},a≤b→Sum.LiftRel (·≤·) (·≤·) (Sum.inl a:α⊕β) (Sum.inl b)','α β inst1 inst2 a b h','exact (Peanlib.SumRelationExact.liftLeftIff certificate a b).mpr h'),
c('Sum.inr_mono','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {a b:β},a≤b→Sum.LiftRel (·≤·) (·≤·) (Sum.inr a:α⊕β) (Sum.inr b)','α β inst1 inst2 a b h','exact (Peanlib.SumRelationExact.liftRightIff certificate a b).mpr h'),
c('Sum.inl_strictMono','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {a b:α},a<b→Sum.LiftRel (·<·) (·<·) (Sum.inl a:α⊕β) (Sum.inl b)','α β inst1 inst2 a b h','exact (Peanlib.SumRelationExact.liftLeftIff certificate a b).mpr h'),
c('Sum.inr_strictMono','∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {a b:β},a<b→Sum.LiftRel (·<·) (·<·) (Sum.inr a:α⊕β) (Sum.inr b)','α β inst1 inst2 a b h','exact (Peanlib.SumRelationExact.liftRightIff certificate a b).mpr h'),
c('Sum.noMinOrder','∀ {α:Type u} {β:Type v} [LT α] [LT β] [NoMinOrder α] [NoMinOrder β],NoMinOrder (α⊕β)','α β inst1 inst2 min1 min2','exact Peanlib.ScopeSumOrder.orderNoMin certificate'),
c('Sum.noMaxOrder','∀ {α:Type u} {β:Type v} [LT α] [LT β] [NoMaxOrder α] [NoMaxOrder β],NoMaxOrder (α⊕β)','α β inst1 inst2 max1 max2','exact Peanlib.ScopeSumOrder.orderNoMax certificate'),
c('Sum.noMinOrder_iff','∀ {α:Type u} {β:Type v} [LT α] [LT β],NoMinOrder (α⊕β)↔NoMinOrder α∧NoMinOrder β','α β inst1 inst2','exact Peanlib.ScopeSumOrder.orderNoMinIff certificate'),
c('Sum.noMaxOrder_iff','∀ {α:Type u} {β:Type v} [LT α] [LT β],NoMaxOrder (α⊕β)↔NoMaxOrder α∧NoMaxOrder β','α β inst1 inst2','exact Peanlib.ScopeSumOrder.orderNoMaxIff certificate'),
c('Sum.denselyOrdered','∀ {α:Type u} {β:Type v} [LT α] [LT β] [DenselyOrdered α] [DenselyOrdered β],DenselyOrdered (α⊕β)','α β inst1 inst2 den1 den2','exact Peanlib.ScopeSumOrder.orderDense certificate'),
c('Sum.denselyOrdered_iff','∀ {α:Type u} {β:Type v} [LT α] [LT β],DenselyOrdered (α⊕β)↔DenselyOrdered α∧DenselyOrdered β','α β inst1 inst2','exact Peanlib.ScopeSumOrder.orderDenseIff certificate')
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'sum-order-relations',sharedReceipt:'sumtag-core',host,cases,description:'Complete native two-tag relation routing and lexicographic composition: stock PA tags bounded and distinct, ordered cross-tag direction; actual unbundled relation class closure, disjoint payload order and witness routing.'})
