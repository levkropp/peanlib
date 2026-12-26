import FactorView
namespace Peanlib.PrimorialChooseView
open Peanlib.Compare Peanlib.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
def facNat : Nat → Nat
  | 0 => 1
  | Nat.succ n => Nat.succ n * facNat n

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => chooseNat n k + chooseNat n (k+1)

theorem chooseEmpty {n k : Nat} (h : n < k) : chooseNat n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k =>
      have a := Nat.lt_of_succ_lt_succ h
      rw [chooseNat, ih a, ih (Nat.lt_succ_of_lt a)]

theorem chooseSelf (n : Nat) : chooseNat n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chooseNat, ih, chooseEmpty (Nat.lt_succ_self _)]

theorem facPos (n : Nat) : 0 < facNat n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [facNat]
    exact Nat.mul_pos (Nat.succ_pos _) ih

theorem facStepProd {n k r : Nat} (sum : k.succ + r.succ = n.succ)
    (h : facNat k * facNat r.succ * chooseNat n k = facNat n)
    (j : facNat k.succ * facNat r * chooseNat n k.succ = facNat n) :
    facNat k.succ * facNat r.succ * chooseNat n.succ k.succ = facNat n.succ := by
  have a : facNat k.succ * facNat r.succ * chooseNat n k = k.succ * facNat n := by
    rw [facNat.eq_2 k, Peanlib.Compare.mulAssoc k.succ, Peanlib.Compare.mulAssoc k.succ, h]
  have b : facNat k.succ * facNat r.succ * chooseNat n k.succ = r.succ * facNat n := by
    rw [facNat.eq_2 r, mulSwap _ r.succ, Peanlib.Compare.mulAssoc r.succ, j]
  rw [chooseNat, Nat.mul_add, a, b, Nat.mul_comm k.succ, Nat.mul_comm r.succ, ← Nat.mul_add, sum,
    Nat.mul_comm, facNat.eq_2 n]

theorem facSplit (n k r : Nat) (sum : k + r = n) :
    facNat k * facNat r * chooseNat n k = facNat n := by
  induction n generalizing k r with
  | zero =>
    cases k with
    | zero =>
      rw [Nat.zero_add] at sum
      subst r
      rfl
    | succ k =>
      rw [Nat.succ_add] at sum
      exact nomatch sum
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.zero_add] at sum
      subst r
      rw [facNat.eq_1, Nat.one_mul, chooseNat, Nat.mul_one]
    | succ k =>
      cases r with
      | zero =>
        rw [Nat.add_zero] at sum
        rw [sum, facNat.eq_1, Nat.mul_one, chooseSelf, Nat.mul_one]
      | succ r =>
        have left : k + r.succ = n := Nat.succ.inj ((Nat.succ_add _ _).symm.trans sum)
        have right : k.succ + r = n := Nat.succ.inj ((Nat.add_succ _ _).symm.trans sum)
        exact facStepProd sum (ih _ _ left) (ih _ _ right)


abbrev FacPA (n z:Nat) := NEx fun a=>NEx fun b=>NPair (Cell a b 0 1) (NPair (∀ i x, NLt i n→Cell a b i x→Cell a b (i+1) ((i+1)*x)) (Cell a b n z))
abbrev ChoosePA (n k z:Nat) := NPair (NLt n k→z=0) (NLe k n→NEx fun r=>NEx fun x=>NEx fun y=>NEx fun w=>NPair (k+r=n) (NPair (FacPA n x) (NPair (FacPA k y) (NPair (FacPA r w) (y*w*z=x)))))
theorem facWitness (app:AppendLaw) (n:Nat) : FacPA n (facNat n) := by
  intro no; apply tableExists app facNat (n+1)
  intro a ax; apply ax; intro b tf
  apply no a; intro nb; apply nb b
  intro first; apply first (firstCell tf)
  intro rest; apply rest
  · intro i x hi hx
    have h := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt h)))
    rw [ex]
    exact tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h))
  · exact lastCell tf
theorem chooseWitness (app:AppendLaw) (n k:Nat) : ChoosePA n k (chooseNat n k) := by
  intro f; apply f
  · intro e; exact chooseEmpty ((nLtIff _ _).mp e)
  · intro le no
    obtain ⟨r,e⟩ := Nat.le.dest ((nLeIff _ _).mp le)
    apply no r; intro nx; apply nx (facNat n); intro ny; apply ny (facNat k); intro nw; apply nw (facNat r)
    intro p; apply p e; intro q; apply q (facWitness app n); intro u; apply u (facWitness app k); intro t
    exact t (facWitness app r) (facSplit n k r e)
end Peanlib.PrimorialChooseView
#print axioms Peanlib.PrimorialChooseView.chooseWitness

