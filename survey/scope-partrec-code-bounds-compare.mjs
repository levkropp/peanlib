import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {createHash} from 'node:crypto'
import {read} from '../tools/environment.mjs'
const host='import Mathlib.Computability.PartrecCode\nimport Replay\nset_option linter.unusedVariables false\n'+read('survey/ScopeListSums.lean.inc')+'\n'+read('survey/ScopePartrecCodeBounds.lean.inc')+'\nopen Peanlib.PartrecBounds Nat.Partrec.Code\n'
const c=(source,type,proof)=>['partrec_bounds_'+createHash('sha256').update(source).digest('hex').slice(0,16),source,type,'\n  '+proof.replaceAll('\n','\n  ')]
const B='∀ a b:Nat.Partrec.Code,'
const cases=[
c('Nat.Partrec.Code.encode_lt_pair',B+'encodeCode a<encodeCode (.pair a b) ∧ encodeCode b<encodeCode (.pair a b)','intro a b\nexact pairBoundPA Replay.exportedNegative a b'),
c('Nat.Partrec.Code.encode_lt_comp',B+'encodeCode a<encodeCode (.comp a b) ∧ encodeCode b<encodeCode (.comp a b)','intro a b\nexact compBoundPA Replay.exportedNegative a b'),
c('Nat.Partrec.Code.encode_lt_prec',B+'encodeCode a<encodeCode (.prec a b) ∧ encodeCode b<encodeCode (.prec a b)','intro a b\nexact precBoundPA Replay.exportedNegative a b'),
c("Nat.Partrec.Code.encode_lt_rfind'","∀ a:Nat.Partrec.Code,encodeCode a<encodeCode (.rfind' a)",'intro a\nexact rfindBoundPA Replay.exportedNegative a')
]
await groupedCohort({stage:process.argv[2],taskId:'partrec_bounds_d0cc8eeaec1f631b',cohort:'partrec-code-bounds',host,cases,description:'Actual finite partial-recursion syntax Gödel code child-index bounds, proved by PA square-shell pair graph and strict constructor-tag growth; full pinned Encodable projection computationally normalizes to the native zero-axiom encodeCode function.'})
