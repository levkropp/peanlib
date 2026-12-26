import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Logic.Equiv.List\nimport Replay\n'+read('survey/ScopeListEncodePairBase.lean.inc')+'\n'+read('survey/ScopeListEncodePairView.lean.inc')+'\n'+read('survey/ScopeListEncodeGraph.lean.inc')+'\n'+read('survey/ScopeListEncodeOfNatGraph.lean.inc')+'\n'+read('survey/ScopePairEncodeGraph.lean.inc')+'\nuniverse u v\nopen Peanlib.PairView Peanlib.ListEncodeGraph\n'
const c=(source,type,intro,proof)=>['pair_encode_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type.replaceAll('→',' → '),'\n  intro '+intro+'\n  have cert : LECert := Replay.exportedNegative\n  '+proof.replaceAll('\n','\n  ')]
const C='Replay.exportedNegative'
const cases=[
c('Encodable.encode_sigma_val',`∀ {α:Type u} {β:α→Type v} [Encodable α] [∀ a,Encodable (β a)] (a:α) (b:β a),sigmaEncodeCF (Sigma.mk a b)=cleanPair (Encodable.encode a) (Encodable.encode b)`,'α β inst1 inst2 a b','exact lePairUniquePA cert _ _ _ (pairGraph _ _)'),
c('Encodable.decode_sigma_val',`∀ {α:Type u} {β:α→Type v} [Encodable α] [∀ a,Encodable (β a)] (n:Nat),sigmaDecodeCF (β:=β) n=(Encodable.decode (cleanUnpair n).1).bind fun a=>(Encodable.decode (cleanUnpair n).2).map (Sigma.mk a)`,'α β inst1 inst2 n','exact sigmaDecodePA cert n'),
c('Encodable.encode_prod_val',`∀ {α:Type u} {β:Type v} [Encodable α] [Encodable β] (a:α) (b:β),productEncodeCF (a,b)=cleanPair (Encodable.encode a) (Encodable.encode b)`,'α β inst1 inst2 a b','exact lePairUniquePA cert _ _ _ (pairGraph _ _)'),
c('Encodable.decode_prod_val',`∀ {α:Type u} {β:Type v} [Encodable α] [Encodable β] (n:Nat),productDecodeCF (α:=α) (β:=β) n=(Encodable.decode (cleanUnpair n).1).bind fun a=>(Encodable.decode (cleanUnpair n).2).map (Prod.mk a)`,'α β inst1 inst2 n','exact prodDecodePA cert n'),
c('Denumerable.sigma_ofNat_val',`∀ {α:Type u} [Denumerable α] {β:α→Type v} [∀ a,Denumerable (β a)] (n:Nat),sigmaOfNatCF ${C} (β:=β) n=Sigma.mk (leElemOfNatCF (α:=α) (cleanUnpair n).1) (leElemOfNatCF (cleanUnpair n).2)`,'α inst1 β inst2 n','exact sigmaOfNatPA cert n'),
c('Denumerable.prod_ofNat_val',`∀ {α:Type u} {β:Type v} [Denumerable α] [Denumerable β] (n:Nat),productOfNatCF ${C} (α:=α) (β:=β) n=(leElemOfNatCF (cleanUnpair n).1,leElemOfNatCF (cleanUnpair n).2)`,'α β inst1 inst2 n','exact productOfNatPA cert n'),
c('Denumerable.prod_nat_ofNat',`productOfNatCF ${C} (α:=Nat) (β:=Nat)=cleanUnpair`,'','rfl')
].map(c=>{c[3]=c[3].replace('  intro \n','');return c})
await groupedCohort({stage:process.argv[2],taskId:'listencode_d8a8cfcb061df039',cohort:'pair-encode',sharedReceipt:'list-encode-graph',host,cases,description:'Actual native Sigma/Prod Encodable and denumerable Nat decoder projections, certified square-shell PA pairing functionality, inverse and recoding; dependent payload and total Nat decoding.'})
