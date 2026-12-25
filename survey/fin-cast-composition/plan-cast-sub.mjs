import {json,save} from '../../tools/environment.mjs'
const plan=json('.work/fin-gcd6/plans-modular.json').find(p=>p.name==='Fin.castLT_sub_nezero')
if(!plan)throw Error('missing modular source plan')
plan.castSubSupport=true
plan.normalizedType='∀ {n : Nat} {i j : Fin n} (hij : i.val < j.val), (⟨(n-i.val+j.val)%n, Peanlib.FinCastSubSupport.subModBound hij j.isLt⟩ : Fin (n-i.val)) ≠ (⟨0%(n-i.val), Nat.mod_lt 0 (Nat.lt_of_le_of_lt (Nat.zero_le ((n-i.val+j.val)%n)) (Peanlib.FinCastSubSupport.subModBound hij j.isLt))⟩ : Fin (n-i.val))'
save('.work/fin-gcd6/plans-cast-sub.json',JSON.stringify([plan]))

