import {groupedCohort} from './scope-grouped-universe-runner.mjs'
import {read} from '../tools/environment.mjs'
const includes=['ScopeBinaryEncodingDivBase','ScopeBinaryEncodingParity','ScopeBinaryEncodingGraph']
const host='import Mathlib.Data.Nat.Bitwise\nimport Mathlib.Data.Nat.Bits\nimport Mathlib.Logic.Encodable.Basic\nimport Replay\n'+includes.map(f=>read('survey/'+f+'.lean.inc')).join('\n')+'\nopen Peanlib.BinaryEncoding\n'
const cases=[['binary_encoding_bool_bound','Encodable.decode_ge_two','∀ n:Nat,2≤n → boolDecodeCF n=none','\n  exact boolDecodeBoundPA Replay.exportedNegative']]
await groupedCohort({stage:process.argv[2],taskId:"binaryencoding_e29e5f3402c55612",cohort:'binary-encoding-bound',host,cases,description:'Actual Bool decoder via native binary Sum and Unit optional decode, bound proving all out-of-range natural codes are rejected; first-order PA parity quotient/remainder uniqueness and native iterative bit split.'})
