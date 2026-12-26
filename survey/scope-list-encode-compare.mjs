import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Logic.Equiv.List\nimport Replay\n'+read('survey/ScopeListEncodePairBase.lean.inc')+'\n'+read('survey/ScopeListEncodePairView.lean.inc')+'\n'+read('survey/ScopeListEncodeGraph.lean.inc')+'\nuniverse u\nopen Peanlib.PairView Peanlib.ListEncodeGraph\n'
const c=(source,type,intro,proof)=>['list_encode_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have cert : LECert := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]
const C='Replay.exportedNegative'
const cases=[
c('Encodable.decodeList_encodeList_eq_self',`∀ {α:Type u} [Encodable α] (l:List α),leDecodeCF ${C} (Encodable.encodeList l)=some l`,'α inst l','exact leDecodeEncodePA cert l'),
c('Encodable.decode_list_succ',`∀ {α:Type u} [Encodable α] (v:Nat),leDecodeCF ${C} v.succ=(fun a l=>a::l) <$> Encodable.decode (α:=α) (cleanUnpair v).1 <*> leDecodeCF ${C} (cleanUnpair v).2`,'α inst v','exact leDecodeSuccPA cert v'),
c('Encodable.length_le_encode',`∀ {α:Type u} [Encodable α] (l:List α),l.length≤Encodable.encodeList l`,'α inst l','exact leLengthBoundPA cert l'),
c('Denumerable.denumerable_list_aux',`∀ {α:Type u} [Denumerable α] (n:Nat),∃ l:List α,l∈leDecodeCF ${C} n ∧ Encodable.encodeList l=n`,'α inst n','exact leDenumerableInvPA cert n')
]
await groupedCohort({stage:process.argv[2],taskId:'listencode_d8a8cfcb061df039',cohort:'list-encode-graph',host,cases,description:'Actual native recursive list Nat encode/decode using full first-order PA square-shell pairing/inverse/endpoint graphs. Certified right-tail bound and recursive decoder fuel stabilization replace stock function extensionality in WellFounded.Nat.fix_eq; dependent unpair recursion and true encode/decode inverse for arbitrary Encodable and denumerable lists.'})
