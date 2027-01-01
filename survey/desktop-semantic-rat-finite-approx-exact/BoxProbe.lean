import GapProbe
import FiniteFilter
import Lean.Util.CollectAxioms
namespace RatApproxBox
open Peanlib.Compare
def joinFin {m n : Nat} (x : Fin m × Fin n) : Fin (m*n) :=
  ⟨n*x.1.val+x.2.val, by
    have h := smaller (m:=n) (a:=x.1.val) (b:=m) (r:=x.2.val) (s:=0) x.1.isLt x.2.isLt
    rw [Nat.add_zero,Nat.mul_comm n m] at h
    exact h⟩
theorem quotBound {m n : Nat} (hn : 0<n) (z : Fin (m*n)) : z.val/n < m := by
  apply Nat.lt_of_not_ge
  intro h
  have hh : n*m ≤ n*(z.val/n) := Nat.mul_le_mul_left n h
  have hh' : n*m ≤ z.val := Nat.le_trans hh
    (Eq.mp (congrArg (fun w=>n*(z.val/n)≤w) (splitNat hn z.val)) (Nat.le_add_right _ _))
  rw [Nat.mul_comm n m] at hh'
  exact Nat.not_lt_of_ge hh' z.isLt
def splitFin {m n : Nat} (hn : 0<n) (z : Fin (m*n)) : Fin m × Fin n :=
  (⟨z.val/n,quotBound hn z⟩,⟨z.val%n,Nat.mod_lt _ hn⟩)
theorem finEq {n : Nat} {a b : Fin n} (h : a.val=b.val) : a=b := by
  cases a with
  | mk x h1 =>
    cases b with
    | mk y h2 =>
      change x=y at h
      cases h
      rfl
theorem splitJoinFin {m n : Nat} (hn : 0<n) (x : Fin m × Fin n) :
    splitFin hn (joinFin x) = x := by
  let z := joinFin x
  have hz : n*(z.val/n)+z.val%n=n*x.1.val+x.2.val := splitNat hn z.val
  have h := splitUnique (Nat.mod_lt z.val hn) x.2.isLt hz
  cases x with
  | mk i j => exact (congrArg (fun v => (v,(splitFin hn z).2)) (finEq h.1)).trans (congrArg (Prod.mk i) (finEq h.2))
theorem joinSplitFin {m n : Nat} (hn : 0<n) (z : Fin (m*n)) :
    joinFin (splitFin hn z)=z := finEq (splitNat hn z.val)

abbrev Box (B : Nat) := Fin (((B+1)*(B+1))*(B+1))
abbrev BoxCoords (B : Nat) := (Fin (B+1) × Fin (B+1)) × Fin (B+1)
def joinBox {B : Nat} (x : BoxCoords B) : Box B := joinFin (joinFin x.1,x.2)
def splitBox {B : Nat} (z : Box B) : BoxCoords B :=
  let o := splitFin (Nat.succ_pos B) z
  (splitFin (Nat.succ_pos B) o.1,o.2)
theorem splitJoinBox {B : Nat} (x : BoxCoords B) : splitBox (joinBox x)=x := by
  unfold splitBox joinBox
  rw [splitJoinFin]
  change (splitFin (Nat.succ_pos B) (joinFin x.1),x.2)=x
  rw [splitJoinFin]
theorem joinSplitBox {B : Nat} (z : Box B) : joinBox (splitBox z)=z := by
  unfold joinBox splitBox
  change joinFin (joinFin (splitFin (Nat.succ_pos B) (splitFin (Nat.succ_pos B) z).1),(splitFin (Nat.succ_pos B) z).2)=z
  rw [joinSplitFin]
  exact joinSplitFin (Nat.succ_pos B) z
#print axioms joinFin
#print axioms quotBound
#print axioms splitFin
#print axioms splitJoinFin
#print axioms joinSplitFin
#print axioms splitJoinBox
#print axioms joinSplitBox
end RatApproxBox

