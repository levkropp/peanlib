
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeSigmaPairGraph','ScopeOptionResidualGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Sigma.Basic\nimport Mathlib.Data.Option.Basic\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair Peanlib.ScopeOptionResidual\n'
const c=(source,type,intro,proof)=>['option_residual_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const cases=[
c0('Option.eq_of_mem_of_mem','α a o1 o2 h g','exact (oSomeMem certificate h).trans (oSomeMem certificate g).symm'),
c0('Option.Mem.leftUnique','α a b o h g','exact oSomeInj certificate ((oSomeMem certificate h).symm.trans (oSomeMem certificate g))'),
c0('Option.some_injective','α a b h','exact oSomeInj certificate h'),
c0('Option.map_injective\'','α β f g h','exact mapFunctionInjPA certificate f g h'),
c0('Option.map_inj','α β f g','exact ⟨mapFunctionInjPA certificate f g,fun h=>congrArg Option.map h⟩'),
c0('Option.map_comm','α β γ δ f1 f2 g1 g2 h a',`have ha:=congrFun h a
exact congrArg some ha`),
c0("Option.guard_eq_some'",'p inst u',`constructor
· intro h
  by_cases hp:p
  · exact hp
  · have hn:(_root_.guard p:Option Unit)=none:=by unfold _root_.guard;rw [if_neg hp];rfl
    exact False.elim (Peanlib.SumBasicExact.distinct certificate ((congrArg oTag hn).symm.trans (congrArg oTag h)))
· intro hp
  cases u
  unfold _root_.guard
  rw [if_pos hp]
  rfl`)
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'option-residual-graph',sharedReceipt:'sumtag-core',host,cases,description:'Native Option finite presence tag and payload decoder map equality, membership uniqueness and guard branch.'})
