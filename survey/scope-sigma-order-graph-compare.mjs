
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeSigmaPairGraph','ScopeSigmaLexGraph','ScopeSigmaOrderGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Sigma.Basic\nimport Mathlib.Data.Sigma.Lex\nimport Mathlib.Data.Sigma.Order\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair Peanlib.ScopeSigmaLex Peanlib.ScopeSigmaOrder\n'
const c=(source,type,intro,proof)=>['sigma_order_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const cases=[
c0('Sigma.mk_le_mk_iff','α β inst i a b',`constructor
· intro h
  obtain ⟨e,k⟩:=(fiberLePA certificate (Sigma.mk i a) (Sigma.mk i b)).mp h
  change a≤b at k
  exact k
· intro h
  exact (fiberLePA certificate (Sigma.mk i a) (Sigma.mk i b)).mpr ⟨rfl,h⟩`),
c0('Sigma.mk_lt_mk_iff','α β inst i a b',`constructor
· intro h
  obtain ⟨e,k⟩:=(fiberLtPA certificate (Sigma.mk i a) (Sigma.mk i b)).mp h
  change a<b at k
  exact k
· intro h
  exact (fiberLtPA certificate (Sigma.mk i a) (Sigma.mk i b)).mpr ⟨rfl,h⟩`),
c0('Sigma.le_def','α β inst p q','exact fiberLePA certificate p q'),
c0('Sigma.lt_def','α β inst p q','exact fiberLtPA certificate p q'),
c0('Sigma.instDenselyOrdered','α β inst1 inst2',`constructor
intro p q h
obtain ⟨e,k⟩:=(fiberLtPA certificate p q).mp h
cases p with
| mk i a=>
  cases q with
  | mk j b=>
    change i=j at e
    subst j
    obtain ⟨d,h1,h2⟩:=DenselyOrdered.dense _ _ k
    exact ⟨Sigma.mk i d,(fiberLtPA certificate _ _).mpr ⟨rfl,h1⟩,(fiberLtPA certificate _ _).mpr ⟨rfl,h2⟩⟩`),
c('Sigma.Lex.le_def','∀ {α:Type u} {β:α→Type v} [LT α] [∀ i, LE (β i)] {p q:Sigma β}, Sigma.Lex (·<·) (fun _=>(·≤·)) p q ↔ p.1<q.1 ∨ ∃ e:p.1=q.1,e.rec p.2≤q.2','α β inst1 inst2 p q','exact lexIffPA certificate _ _ p q'),
c('Sigma.Lex.lt_def','∀ {α:Type u} {β:α→Type v} [LT α] [∀ i, LT (β i)] {p q:Sigma β}, Sigma.Lex (·<·) (fun _=>(·<·)) p q ↔ p.1<q.1 ∨ ∃ e:p.1=q.1,e.rec p.2<q.2','α β inst1 inst2 p q','exact lexIffPA certificate _ _ p q'),
c0('Sigma.Lex.denselyOrdered','α β inst1 inst2 inst3 inst4 inst5',`constructor
intro p q h
change ∃ z:Sigma β,Sigma.Lex (·<·) (fun _=>(·<·)) p z ∧ Sigma.Lex (·<·) (fun _=>(·<·)) z q
have h:=rebuilt certificate (show Sigma.Lex (·<·) (fun _=>(·<·)) p q from h)
cases h with
| left a b k=>
  obtain ⟨j,h1,h2⟩:=DenselyOrdered.dense _ _ k
  obtain ⟨d⟩:Nonempty (β j):=inferInstance
  exact ⟨Sigma.mk j d,(lexIffPA certificate _ _ _ _).mpr (Or.inl h1),(lexIffPA certificate _ _ _ _).mpr (Or.inl h2)⟩
| right a b k=>
  obtain ⟨d,h1,h2⟩:=DenselyOrdered.dense _ _ k
  exact ⟨Sigma.mk _ d,(lexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h1⟩),(lexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h2⟩)⟩`),
c0('Sigma.Lex.denselyOrdered_of_noMaxOrder','α β inst1 inst2 inst3 inst4',`constructor
intro p q h
change ∃ z:Sigma β,Sigma.Lex (·<·) (fun _=>(·<·)) p z ∧ Sigma.Lex (·<·) (fun _=>(·<·)) z q
have h:=rebuilt certificate (show Sigma.Lex (·<·) (fun _=>(·<·)) p q from h)
cases h with
| left a b k=>
  obtain ⟨d,h1⟩:=NoMaxOrder.exists_gt a
  exact ⟨Sigma.mk _ d,(lexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h1⟩),(lexIffPA certificate _ _ _ _).mpr (Or.inl k)⟩
| right a b k=>
  obtain ⟨d,h1,h2⟩:=DenselyOrdered.dense _ _ k
  exact ⟨Sigma.mk _ d,(lexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h1⟩),(lexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h2⟩)⟩`),
c0('Sigma.Lex.denselyOrdered_of_noMinOrder','α β inst1 inst2 inst3 inst4',`constructor
intro p q h
change ∃ z:Sigma β,Sigma.Lex (·<·) (fun _=>(·<·)) p z ∧ Sigma.Lex (·<·) (fun _=>(·<·)) z q
have h:=rebuilt certificate (show Sigma.Lex (·<·) (fun _=>(·<·)) p q from h)
cases h with
| left a b k=>
  obtain ⟨d,h2⟩:=NoMinOrder.exists_lt b
  exact ⟨Sigma.mk _ d,(lexIffPA certificate _ _ _ _).mpr (Or.inl k),(lexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h2⟩)⟩
| right a b k=>
  obtain ⟨d,h1,h2⟩:=DenselyOrdered.dense _ _ k
  exact ⟨Sigma.mk _ d,(lexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h1⟩),(lexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h2⟩)⟩`),
c0('Sigma.Lex.noMaxOrder_of_nonempty','α β inst1 inst2 inst3 inst4',`constructor
intro p
change ∃ z:Sigma β,Sigma.Lex (·<·) (fun _=>(·<·)) p z
obtain ⟨j,h⟩:=NoMaxOrder.exists_gt p.1
obtain ⟨d⟩:Nonempty (β j):=inferInstance
exact ⟨Sigma.mk j d,(lexIffPA certificate _ _ _ _).mpr (Or.inl h)⟩`),
c0('Sigma.Lex.noMinOrder_of_nonempty','α β inst1 inst2 inst3 inst4',`constructor
intro p
change ∃ z:Sigma β,Sigma.Lex (·<·) (fun _=>(·<·)) z p
obtain ⟨j,h⟩:=NoMinOrder.exists_lt p.1
obtain ⟨d⟩:Nonempty (β j):=inferInstance
exact ⟨Sigma.mk j d,(lexIffPA certificate _ _ _ _).mpr (Or.inl h)⟩`),
c0('Sigma.Lex.noMaxOrder','α β inst1 inst2 inst3',`constructor
intro p
change ∃ z:Sigma β,Sigma.Lex (·<·) (fun _=>(·<·)) p z
obtain ⟨d,h⟩:=NoMaxOrder.exists_gt p.2
exact ⟨Sigma.mk _ d,(lexIffPA certificate _ _ p _).mpr (Or.inr ⟨rfl,h⟩)⟩`),
c0('Sigma.Lex.noMinOrder','α β inst1 inst2 inst3',`constructor
intro p
change ∃ z:Sigma β,Sigma.Lex (·<·) (fun _=>(·<·)) z p
obtain ⟨d,h⟩:=NoMinOrder.exists_lt p.2
exact ⟨Sigma.mk _ d,(lexIffPA certificate _ _ _ p).mpr (Or.inr ⟨rfl,h⟩)⟩`)
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'sigma-order-graph',sharedReceipt:'sumtag-core',host,cases,description:'Actual native disjoint and lexicographic dependent order through PA two-case code; constructive dense interval and no-bound witnesses using decoded first/second slot.'})
