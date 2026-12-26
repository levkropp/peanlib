import FinXorNumGraph
import Mathlib.Data.Nat.Totient
namespace Peanlib.NatTotientNeZeroExact
open Peanlib.Compare
@[instance_reducible] def zeroCF : Zero Nat := ⟨0⟩
abbrev NZ (n:Nat) := @NeZero Nat zeroCF n
abbrev Cert := nPair (∀ n:Nat,nEx (nCount n n)) (∀ n z:Nat,nle 1 n→nCount n n z→nle 1 z)
theorem nezero (c:Cert) {n:Nat} (inst:NZ n):NZ (phiNat n) := by
  refine ⟨fun e=>?_⟩
  apply c
  intro total pos
  have hn:0<n:=by
    cases n with
    | zero=>exact False.elim ((@NeZero.ne Nat zeroCF 0 inst) rfl)
    | succ n=>exact Nat.succ_pos _
  have hphi:= (nTotientIff total n (phiNat n)).mpr rfl
  have hpos:= (nltIff 0 (phiNat n)).mp (pos n _ ((nltIff 0 n).mpr hn) hphi)
  exact Nat.ne_of_gt hpos e
end Peanlib.NatTotientNeZeroExact
#print axioms Peanlib.NatTotientNeZeroExact.nezero



