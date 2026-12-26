
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeSigmaPairGraph','ScopeSigmaLexGraph','ScopeSigmaOrderGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Sigma.Basic\nimport Mathlib.Data.Sigma.Lex\nimport Mathlib.Data.Sigma.Order\nimport Mathlib.Data.PSigma.Order\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair Peanlib.ScopeSigmaLex Peanlib.ScopeSigmaOrder\n'
const c=(source,type,intro,proof)=>['psigma_order_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const cases=[
c0('PSigma.Lex.denselyOrdered','α β inst1 inst2 inst3 inst4 inst5',`constructor
intro p q h
change ∃ z:PSigma β,PSigma.Lex (·<·) (fun _=>(·<·)) p z ∧ PSigma.Lex (·<·) (fun _=>(·<·)) z q
have h:=pRebuilt certificate (show PSigma.Lex (·<·) (fun _=>(·<·)) p q from h)
cases h with
| left a b k=>
  obtain ⟨j,h1,h2⟩:=DenselyOrdered.dense _ _ k
  obtain ⟨d⟩:Nonempty (β j):=inferInstance
  exact ⟨PSigma.mk j d,(pLexIffPA certificate _ _ _ _).mpr (Or.inl h1),(pLexIffPA certificate _ _ _ _).mpr (Or.inl h2)⟩
| right i k=>
  obtain ⟨d,h1,h2⟩:=DenselyOrdered.dense _ _ k
  exact ⟨PSigma.mk _ d,(pLexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h1⟩),(pLexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h2⟩)⟩`),
c0('PSigma.Lex.denselyOrdered_of_noMaxOrder','α β inst1 inst2 inst3 inst4',`constructor
intro p q h
change ∃ z:PSigma β,PSigma.Lex (·<·) (fun _=>(·<·)) p z ∧ PSigma.Lex (·<·) (fun _=>(·<·)) z q
have h:=pRebuilt certificate (show PSigma.Lex (·<·) (fun _=>(·<·)) p q from h)
cases h with
| left a b k=>
  obtain ⟨d,h1⟩:=NoMaxOrder.exists_gt a
  exact ⟨PSigma.mk _ d,(pLexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h1⟩),(pLexIffPA certificate _ _ _ _).mpr (Or.inl k)⟩
| right i k=>
  obtain ⟨d,h1,h2⟩:=DenselyOrdered.dense _ _ k
  exact ⟨PSigma.mk _ d,(pLexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h1⟩),(pLexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h2⟩)⟩`),
c0('PSigma.Lex.denselyOrdered_of_noMinOrder','α β inst1 inst2 inst3 inst4',`constructor
intro p q h
change ∃ z:PSigma β,PSigma.Lex (·<·) (fun _=>(·<·)) p z ∧ PSigma.Lex (·<·) (fun _=>(·<·)) z q
have h:=pRebuilt certificate (show PSigma.Lex (·<·) (fun _=>(·<·)) p q from h)
cases h with
| left a b k=>
  obtain ⟨d,h2⟩:=NoMinOrder.exists_lt b
  exact ⟨PSigma.mk _ d,(pLexIffPA certificate _ _ _ _).mpr (Or.inl k),(pLexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h2⟩)⟩
| right i k=>
  obtain ⟨d,h1,h2⟩:=DenselyOrdered.dense _ _ k
  exact ⟨PSigma.mk _ d,(pLexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h1⟩),(pLexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h2⟩)⟩`),
c0('PSigma.Lex.noMaxOrder_of_nonempty','α β inst1 inst2 inst3 inst4',`constructor
intro p
change ∃ z:PSigma β,PSigma.Lex (·<·) (fun _=>(·<·)) p z
obtain ⟨j,h⟩:=NoMaxOrder.exists_gt p.1
obtain ⟨d⟩:Nonempty (β j):=inferInstance
exact ⟨PSigma.mk j d,(pLexIffPA certificate _ _ _ _).mpr (Or.inl h)⟩`),
c0('PSigma.Lex.noMinOrder_of_nonempty','α β inst1 inst2 inst3 inst4',`constructor
intro p
change ∃ z:PSigma β,PSigma.Lex (·<·) (fun _=>(·<·)) z p
obtain ⟨j,h⟩:=NoMinOrder.exists_lt p.1
obtain ⟨d⟩:Nonempty (β j):=inferInstance
exact ⟨PSigma.mk j d,(pLexIffPA certificate _ _ _ _).mpr (Or.inl h)⟩`),
c0('PSigma.Lex.noMaxOrder','α β inst1 inst2 inst3',`constructor
intro p
change ∃ z:PSigma β,PSigma.Lex (·<·) (fun _=>(·<·)) p z
obtain ⟨d,h⟩:=NoMaxOrder.exists_gt p.2
exact ⟨PSigma.mk _ d,(pLexIffPA certificate _ _ p _).mpr (Or.inr ⟨rfl,h⟩)⟩`),
c0('PSigma.Lex.noMinOrder','α β inst1 inst2 inst3',`constructor
intro p
change ∃ z:PSigma β,PSigma.Lex (·<·) (fun _=>(·<·)) z p
obtain ⟨d,h⟩:=NoMinOrder.exists_lt p.2
exact ⟨PSigma.mk _ d,(pLexIffPA certificate _ _ _ p).mpr (Or.inr ⟨rfl,h⟩)⟩`)
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'psigma-order-graph',sharedReceipt:'sumtag-core',host,cases,description:'Actual native PSigma lexicographic dependent order through PA two-case code; constructive dense interval and no-bound witnesses using decoded first/second slot.'})
