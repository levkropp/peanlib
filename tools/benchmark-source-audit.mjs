// Compare identical actual source records with independent and shared strict audits.
import assert from 'node:assert/strict'
import {performance} from 'node:perf_hooks'
import {loadSourceCertificate,prepareSourceCertificateBatch} from './source-certificate.mjs'
const names=["ZMod.isSquare_neg_one_iff_forall_mem_primeFactors_mod_four_ne_three","Nat.eq_sq_add_sq_iff_eq_sq_mul","List.Perm.permutations'","List.permutations_perm_permutations'","List.mem_permutations'","List.Perm.permutations","List.perm_permutations_iff","List.perm_permutations'_iff","List.nodup_permutations'Aux_of_notMem","List.nodup_permutations","List.nodup_permutations_iff","List.permutations_take_two","List.length_foldr_permutationsAux2","List.Perm.subset_congr_left","List.Perm.subset_congr_right","List.set_perm_cons_eraseIdx","List.getElem_cons_eraseIdx_perm","List.perm_insertIdx_iff_of_le","List.Perm.insertIdx_of_le","List.perm_insertIdx_iff"]
const a=performance.now(),direct=names.map(n=>loadSourceCertificate(n)),b=performance.now()
const prepared=prepareSourceCertificateBatch(names),batch=names.map(n=>prepared.load(n)),c=performance.now()
assert.deepEqual(batch,direct)
console.log(JSON.stringify({sources:names.length,directSeconds:(b-a)/1000,batchSeconds:(c-b)/1000,speedup:(b-a)/(c-b),sameAllBytes:true}))
