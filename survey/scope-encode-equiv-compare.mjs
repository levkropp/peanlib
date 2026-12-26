
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeSigmaPairGraph','ScopeOptionResidualGraph','ScopeOptionEquivGraph','ScopeBoolDecisionGraph','ScopeEncodableReflectGraph','ScopeEncodableEquivGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Sigma.Basic\nimport Mathlib.Data.Option.Basic\nimport Mathlib.Logic.Equiv.Option\nimport Mathlib.Logic.Denumerable\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair Peanlib.ScopeOptionResidual Peanlib.ScopeOptionEquiv Peanlib.EncodeReflect\n'
const c=(source,type,intro,proof)=>['encode_equiv_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const R='reflectDecodeCF α',O='reflectOfNatCF Replay.exportedNegative'
const cases=[
c('Encodable.decode_ofEquiv',`∀ {α:Type u} {β:Type v} [Encodable α] (e:β≃α) (n:Nat),@Encodable.decode β (equivEncodeCF e) n=(Encodable.decode (α:=α) n).map e.invFun`,'α β inst e n','exact equivDecodePA certificate e n'),
c('Denumerable.ofEquiv_ofNat',`∀ (α:Type u) {β:Type v} [Denumerable α] (e:β≃α) (n:Nat),@reflectOfNatCF Replay.exportedNegative β (equivDenCF Replay.exportedNegative e) n=e.invFun (reflectOfNatCF Replay.exportedNegative (α:=α) n)`,'α β inst e n','exact equivOfNatPA certificate e n')
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'encode-equiv-graph',sharedReceipt:'sumtag-core',host,cases,description:'Actual Encodable and Denumerable transport across native equivalence, finite optional decoder state and certified inverse over all natural codes.'})
