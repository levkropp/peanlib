import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Logic.Equiv.List\nimport Replay\n'+read('survey/ScopeListEncodePairBase.lean.inc')+'\n'+read('survey/ScopeListEncodePairView.lean.inc')+'\n'+read('survey/ScopeListEncodeGraph.lean.inc')+'\n'+read('survey/ScopeListEncodeOfNatGraph.lean.inc')+'\nuniverse u\nopen Peanlib.PairView Peanlib.ListEncodeGraph\n'
const c=(source,type,intro,proof)=>['list_encode_ofnat_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have cert : LECert := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]
const C='Replay.exportedNegative'
const cases=[
c('Encodable.encode_list_cons',`∀ {α:Type u} [Encodable α] (a:α) (l:List α),Encodable.encodeList (a::l)=(cleanPair (Encodable.encode a) (Encodable.encodeList l)).succ`,'α inst a l','exact leEncodeConsPA cert a l'),
c('Encodable.decode_list_zero',`∀ {α:Type u} [Encodable α],leDecodeCF ${C} (α:=α) 0=some []`,'α inst','exact leDecodeZeroPA cert'),
c('Denumerable.list_ofNat_zero',`∀ {α:Type u} [Denumerable α],leListOfNatCF ${C} (α:=α) 0=[]`,'α inst','exact leListOfNatZeroPA cert'),
c('Denumerable.list_ofNat_succ',`∀ {α:Type u} [Denumerable α] (v:Nat),leListOfNatCF ${C} (α:=α) v.succ=leElemOfNatCF (cleanUnpair v).1::leListOfNatCF ${C} (cleanUnpair v).2`,'α inst v','exact leListOfNatSuccPA cert v')
]
await groupedCohort({stage:process.argv[2],taskId:'listencode_d8a8cfcb061df039',cohort:'list-encode-ofnat',sharedReceipt:'list-encode-graph',host,cases,description:'Native list-code constructor and decoder base/Denumerable total decoder projections. PA pairing uniqueness, certified fuel stability and actual denumerability decode witness; exact whole original source projections.'})
