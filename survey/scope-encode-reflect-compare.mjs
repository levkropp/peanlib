
import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const includes=['ScopeSumTagReusedFinTableBase','ScopeSumTagReusedSumBasicExact','ScopeSumTagReusedSumRelationExact','ScopeProdPairGraph','ScopeSigmaPairGraph','ScopeOptionResidualGraph','ScopeOptionEquivGraph','ScopeBoolDecisionGraph','ScopeEncodableReflectGraph']
const host='import Mathlib.Data.Sum.Basic\nimport Mathlib.Data.Sum.Order\nimport Mathlib.Data.Prod.Basic\nimport Mathlib.Data.Sigma.Basic\nimport Mathlib.Data.Option.Basic\nimport Mathlib.Logic.Equiv.Option\nimport Mathlib.Logic.Denumerable\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nuniverse u v w z\nopen Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair Peanlib.ScopeOptionResidual Peanlib.ScopeOptionEquiv Peanlib.EncodeReflect\n'
const c=(source,type,intro,proof)=>['encode_reflect_graph_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have certificate := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]


const c0=(source,intro,proof)=>c(source,'type_of% @'+source,intro,proof)
const R='reflectDecodeCF α',O='reflectOfNatCF Replay.exportedNegative'
const cases=[
c0('Encodable.encode_injective','α inst a b h','exact reflectEncodeInjPA certificate h'),
c0('Encodable.encode_inj','α inst a b','exact ⟨reflectEncodeInjPA certificate,fun h=>congrArg Encodable.encode h⟩'),
c0('Encodable.countable','α inst','exact ⟨⟨Encodable.encode,fun _ _ h=>reflectEncodeInjPA certificate h⟩⟩'),
c0('Encodable.surjective_decode_getD','α inst d','exact reflectSurjPA certificate d'),
c('Encodable.surjective_decode_iget','∀ (α:Type u) [Encodable α] [Inhabited α],Function.Surjective (fun n=>(Encodable.decode (α:=α) n).getD (default:α))','α inst1 inst2','exact reflectSurjPA certificate default'),
c("Encodable.mem_decode₂'",`∀ {α:Type u} [Encodable α] {n:Nat} {a:α},${R} n=some a ↔ Encodable.decode n=some a ∧ Encodable.encode a=n`,'α inst n a','exact reflectMemPrimePA certificate n a'),
...['Encodable.mem_decode₂','Encodable.decode₂_eq_some'].map(n=>c(n,`∀ {α:Type u} [Encodable α] {n:Nat} {a:α},${R} n=some a ↔ Encodable.encode a=n`,'α inst n a','exact reflectMemPA certificate n a')),
...['Encodable.decode₂_encode','Encodable.encodek₂'].map(n=>c(n,`∀ {α:Type u} [Encodable α] (a:α),${R} (Encodable.encode a)=some a`,'α inst a','exact (reflectMemPA certificate _ a).mpr rfl')),
c('Encodable.decode₂_ne_none_iff',`∀ {α:Type u} [Encodable α] {n:Nat},${R} n≠none ↔ ∃ a:α,Encodable.encode a=n`,'α inst n','exact reflectSomePA certificate n'),
...['Encodable.decode₂_isPartialInv','Encodable.decode₂_is_partial_inv'].map(n=>c(n,`∀ {α:Type u} [Encodable α],∀ a:α,∀ b:Nat,${R} b=some a ↔ Encodable.encode a=b`,'α inst a b','exact reflectMemPA certificate b a')),
c('Encodable.decode₂_inj',`∀ {α:Type u} [Encodable α] {n:Nat} {a b:α},${R} n=some a → ${R} n=some b → a=b`,'α inst n a b h g','exact oSomeInj certificate (h.symm.trans g)'),
c0('Denumerable.decode_isSome','α inst n','exact reflectDenSomePA certificate n'),
c('Denumerable.decode_eq_ofNat',`∀ (α:Type u) [Denumerable α] (n:Nat),Encodable.decode n=some (${O} (α:=α) n)`,'α inst n','exact reflectDenDecodePA certificate n'),
c('Denumerable.ofNat_of_decode',`∀ {α:Type u} [Denumerable α] {n:Nat} {a:α},Encodable.decode n=some a → ${O} n=a`,'α inst n a h','exact reflectOfNatEqPA certificate n a h'),
c('Denumerable.encode_ofNat',`∀ {α:Type u} [Denumerable α] (n:Nat),Encodable.encode (${O} (α:=α) n)=n`,'α inst n','exact reflectEncodeOfNatPA certificate n'),
c('Denumerable.ofNat_encode',`∀ {α:Type u} [Denumerable α] (a:α),${O} (Encodable.encode a)=a`,'α inst a','exact reflectOfNatEqPA certificate _ a (Encodable.encodek a)')
]
await groupedCohort({stage:process.argv[2],taskId:'sumtag_6c71df64f306b316',cohort:'encode-reflect-graph',sharedReceipt:'sumtag-core',host,cases,description:'Actual Encodable finite code reflection with guarded Option decode and PA presence-bit decision/injectivity; exact partial inverse, code range, reflected decidability and total denumerable decode/inverse without function extensionality or choice.'})
