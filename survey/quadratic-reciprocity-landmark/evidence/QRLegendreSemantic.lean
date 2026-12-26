import QRNative
import LegendreGateway
namespace Peanlib.QRLegendre
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.LegendreGateway
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
theorem zintNat (n a:Nat) : zint n (Int.ofNat a)=zcast n a := by cases n <;> rfl
theorem distinctNonzero (p q:Nat)(hp:factorPrime p)(hq:factorPrime q)(h:p≠q) : zcast p q≠zzero p := by
  intro hz
  have hd : p∣q := (dvdMod _ _).mpr (castZero.mp hz)
  apply primePAFromValue q hq
  intro _ divisor
  apply h
  exact divisor p (dvdGraphPA hd) (fun e=>Nat.lt_irrefl 1 (e ▸ factorPrimeLower p hp))
theorem negOneEven (n:Nat)(h:twiceNat n) : Int.pow (-1) n=1 := by
  have e:n%2=0 := (dvdMod _ _).mp ((evenDvd _).mp h)
  change (if n%2=0 then Int.ofNat (Nat.pow 1 n) else -Int.ofNat (Nat.pow 1 n))=1
  rw [if_pos e]
  exact congrArg Int.ofNat (Nat.one_pow n)
theorem negOneDouble (k:Nat) : Int.pow (-1) (k+k)=1 :=
  negOneEven _ ⟨k,rfl⟩
theorem negOneOdd (n:Nat)(h:¬twiceNat n) : Int.pow (-1) n=(-1) := by
  have nz:n%2≠0 := fun e=>h ((evenDvd _).mpr ((dvdMod _ _).mpr e))
  change (if n%2=0 then Int.ofNat (Nat.pow 1 n) else -Int.ofNat (Nat.pow 1 n))=(-1)
  rw [if_neg nz]
  exact congrArg (fun k=> -Int.ofNat k) (Nat.one_pow n)

theorem codedReciprocity (p q:Nat) [hp:Fact (factorPrime p)] [hq:Fact (factorPrime q)]
    (hp2:p≠2)(hq2:q≠2)(hpq:p≠q) :
    Int.mul (cleanLegendre q hq.out (Int.ofNat p)) (cleanLegendre p hp.out (Int.ofNat q)) =
      Int.pow (-1) (p/2*(q/2)) := by
  have pp:0<p:=Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower p hp.out)
  have qp:0<q:=Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower q hq.out)
  have pz:=distinctNonzero p q hp.out hq.out hpq
  have qz:=distinctNonzero q p hq.out hp.out (fun e=>hpq e.symm)
  have parity:=Peanlib.QRNative.squareParity p q hp2 hq2 hpq
  letI : Decidable (cleanSquare p (zcast p q)) := squareDecision p pp _
  letI : Decidable (cleanSquare q (zcast q p)) := squareDecision q qp _
  letI : Decidable (twiceNat (p/2*(q/2))) := decidable_of_iff (2∣p/2*(q/2)) (evenDvd _).symm
  unfold cleanLegendre
  rw [zintNat,zintNat,if_neg qz,if_neg pz]
  by_cases hps:cleanSquare p (zcast p q)
  · by_cases hqs:cleanSquare q (zcast q p)
    · have ev:twiceNat (p/2*(q/2)):=parity.mpr ⟨fun _=>hqs,fun _=>hps⟩
      rw [if_pos hps,if_pos hqs,negOneEven _ ev]
      rfl
    · have ne:¬twiceNat (p/2*(q/2)):=fun e=>hqs ((parity.mp e).mp hps)
      rw [if_pos hps,if_neg hqs,negOneOdd _ ne]
      rfl
  · by_cases hqs:cleanSquare q (zcast q p)
    · have ne:¬twiceNat (p/2*(q/2)):=fun e=>hps ((parity.mp e).mpr hqs)
      rw [if_neg hps,if_pos hqs,negOneOdd _ ne]
      rfl
    · have ev:twiceNat (p/2*(q/2)):=parity.mpr ⟨fun h=>False.elim (hps h),fun h=>False.elim (hqs h)⟩
      rw [if_neg hps,if_neg hqs,negOneEven _ ev]
      rfl

/-- The raw Legendre spelling uses classical finite-field infrastructure; the
    complete computational sign theorem above has zero axioms. -/
def rawTarget : Prop := ∀ p q:Nat, ∀ [hp:Fact (factorPrime p)] [hq:Fact (factorPrime q)],
  p≠2→q≠2→p≠q→@legendreSym q ⟨hq.out⟩ (Int.ofNat p) * @legendreSym p ⟨hp.out⟩ (Int.ofNat q)=(-1)^(p/2*(q/2))
def codedTarget : Prop := ∀ p q:Nat, ∀ [hp:Fact (factorPrime p)] [hq:Fact (factorPrime q)],
  p≠2→q≠2→p≠q→Int.mul (cleanLegendre q hq.out (Int.ofNat p)) (cleanLegendre p hp.out (Int.ofNat q))=Int.pow (-1) (p/2*(q/2))
theorem closedSemanticEquivalence : rawTarget ↔ codedTarget := by
  constructor
  · intro raw p q hp hq h1 h2 h3
    rw [semantic_character q (Int.ofNat p),semantic_character p (Int.ofNat q)]
    exact @raw p q hp hq h1 h2 h3
  · intro coded p q hp hq h1 h2 h3
    rw [←semantic_character q (Int.ofNat p),←semantic_character p (Int.ofNat q)]
    exact @coded p q hp hq h1 h2 h3
theorem rawToCoded : rawTarget → codedTarget := closedSemanticEquivalence.mp
theorem codedToRaw : codedTarget → rawTarget := closedSemanticEquivalence.mpr
theorem codedProof : codedTarget := @codedReciprocity
theorem rawProof : rawTarget := codedToRaw codedProof
end Peanlib.QRLegendre
#print axioms Peanlib.QRLegendre.zintNat
#print axioms Peanlib.QRLegendre.distinctNonzero
#print axioms Peanlib.QRLegendre.negOneDouble
#print axioms Peanlib.QRLegendre.negOneEven
#print axioms Peanlib.QRLegendre.negOneOdd
#print axioms Peanlib.QRLegendre.codedTarget
#print axioms Peanlib.QRLegendre.codedProof
#print axioms Peanlib.QRLegendre.closedSemanticEquivalence
#print axioms Peanlib.QRLegendre.rawToCoded
#print axioms Peanlib.QRLegendre.codedToRaw
#print axioms Peanlib.QRLegendre.rawProof
