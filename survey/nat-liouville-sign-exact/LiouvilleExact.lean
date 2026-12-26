import Replay
import CardExact
import Mathlib.NumberTheory.ArithmeticFunction.Liouville
import Lean.Elab.Command
namespace Peanlib.LiouvilleExact
open Peanlib.ScopeListSum
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev Ev (n:Nat) := NEx fun k=>n=k+k
abbrev Same (m n:Nat) := NPair (Ev m→Ev n) (Ev n→Ev m)
abbrev EvenAdd := ∀ m n:Nat,NPair (Ev (m+n)→Same m n) (Same m n→Ev (m+n))
abbrev HalfWitness := ∀ n:Nat,NEx fun q=> (n=2*q→False)→n=2*q+1
abbrev Odd := ∀ q:Nat,Ev (2*q+1)→False
abbrev Bundle := NPair (Ev 0) (NPair EvenAdd (NPair HalfWitness Odd))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.LiouvilleExact.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "Liouville parity bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.LiouvilleExact.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

theorem evenIff (n:Nat) : Ev n↔n%2=0 := by
  constructor
  · intro h; apply Decidable.byContradiction; intro bad
    apply h; intro k hk
    exact bad ((dvdModClean 2 n).mp ⟨k,hk.trans (Nat.two_mul k).symm⟩)
  · intro h den
    obtain ⟨k,hk⟩ := (dvdModClean 2 n).mpr h
    exact den k (hk.trans (Nat.two_mul k))

theorem powPos {n:Nat} (h:Ev n) : Int.pow (Int.negSucc 0) n=1 := by
  change Int.pow (Int.negSucc 0) n=1
  have e : Int.pow (Int.negSucc 0) n = (if n%2=0 then Int.ofNat (Nat.pow 1 n) else Int.negOfNat (Nat.pow 1 n)) := rfl
  have hpow : Nat.pow 1 n=1 := Nat.one_pow n
  rw [e, if_pos ((evenIff n).mp h),hpow]
  rfl

theorem powNeg {n:Nat} (h:Ev n→False) : Int.pow (Int.negSucc 0) n=(-1) := by
  change Int.pow (Int.negSucc 0) n=(-1)
  have e : Int.pow (Int.negSucc 0) n = (if n%2=0 then Int.ofNat (Nat.pow 1 n) else Int.negOfNat (Nat.pow 1 n)) := rfl
  have hpow : Nat.pow 1 n=1 := Nat.one_pow n
  rw [e, if_neg (fun he=>h ((evenIff n).mpr he)),hpow]
  rfl

theorem evZero : Ev 0 := fun no=>laws (fun e _=>e no)
theorem addForward {m n:Nat} (h:Ev (m+n)) : Same m n := fun no=>laws (fun _ r=>r (fun add _=>add m n (fun f _=>f h no)))
theorem addBackward {m n:Nat} (h:Same m n) : Ev (m+n) := fun no=>laws (fun _ r=>r (fun add _=>add m n (fun _ f=>f h no)))
theorem sameForward {m n:Nat} (h:Same m n) (em:Ev m) : Ev n := fun no=>h (fun f _=>f em no)
theorem sameBackward {m n:Nat} (h:Same m n) (en:Ev n) : Ev m := fun no=>h (fun _ f=>f en no)
theorem halfWitness (n:Nat) : NEx (fun q=>(n=2*q→False)→n=2*q+1) := fun no=>laws (fun _ r=>r (fun _ r=>r (fun t _=>t n no)))
theorem odd (q:Nat) : Ev (2*q+1)→False := fun h=>laws (fun _ r=>r (fun _ r=>r (fun _ f=>f q h)))

theorem powAddSign (m n:Nat) : Int.pow (Int.negSucc 0) (m+n)=Int.mul (Int.pow (Int.negSucc 0) m) (Int.pow (Int.negSucc 0) n) := by
  by_cases em:m%2=0
  · have hm := (evenIff m).mpr em
    by_cases en:n%2=0
    · have hn := (evenIff n).mpr en
      have hs : Same m n := fun den=>den (fun _=>hn) (fun _=>hm)
      rw [powPos (addBackward hs),powPos hm,powPos hn];rfl
    · have hn : Ev n→False := fun h=>en ((evenIff n).mp h)
      have hs : Ev (m+n)→False := fun h=>hn (sameForward (addForward h) hm)
      rw [powNeg hs,powPos hm,powNeg hn];rfl
  · have hm : Ev m→False := fun h=>em ((evenIff m).mp h)
    by_cases en:n%2=0
    · have hn := (evenIff n).mpr en
      have hs : Ev (m+n)→False := fun h=>hm (sameBackward (addForward h) hn)
      rw [powNeg hs,powNeg hm,powPos hn];rfl
    · have hn : Ev n→False := fun h=>en ((evenIff n).mp h)
      have hs : Same m n := fun den=>den (fun h=>False.elim (hm h)) (fun h=>False.elim (hn h))
      rw [powPos (addBackward hs),powNeg hm,powNeg hn];rfl

theorem powNeZero (n:Nat) : Int.pow (Int.negSucc 0) n≠0 := by
  intro bad
  apply halfWitness n;intro q h
  by_cases eq:n=2*q
  · have ev : Ev n := fun den=>den q (eq.trans (Nat.two_mul q))
    rw [powPos ev] at bad;exact Nat.noConfusion (Int.ofNat.inj bad)
  · have no : Ev n→False := fun e=>odd q (h eq ▸ e)
    rw [powNeg no] at bad;exact Int.noConfusion bad

def L (n:Nat) : Int := if n=0 then 0 else Int.pow (Int.negSucc 0) (primeCard n)

theorem cardOne : primeCard 1=0 := by
  apply Decidable.byContradiction;intro bad
  apply CardReplay.exportedNegative
  intro _ rest;apply rest;intro _ rest;apply rest;intro _ rest;apply rest;intro _ rest;apply rest;intro _ rest;apply rest;intro _ rest;apply rest;intro _ rest;apply rest;intro _ rest;apply rest;intro _ rest;apply rest;intro _ rest;apply rest;intro _ rest;apply rest;intro o _
  exact bad (congrArg List.length (factorBaseFromPA 1 o))

theorem exactNeZero : ∀ {n:Nat},n≠0→L n≠0 := by
  intro n hn
  unfold L
  rw [if_neg hn]
  exact powNeZero _

theorem exactOne : L 1=1 := by
  unfold L
  rw [if_neg (Nat.noConfusion),cardOne]
  exact powPos evZero

theorem signCases (n:Nat) : L n=0∨L n=1∨L n=-1 := by
  unfold L
  by_cases hz:n=0
  · exact Or.inl (if_pos hz)
  · rw [if_neg hz]
    by_cases h:primeCard n%2=0
    · exact Or.inr (Or.inl (powPos ((evenIff _).mpr h)))
    · exact Or.inr (Or.inr (powNeg (fun ev=>h ((evenIff _).mp ev))))

theorem exactMul : ∀ m n:Nat,L (m*n)=Int.mul (L m) (L n) := by
  intro m n
  by_cases hm:m=0
  · subst m
    rw [Nat.zero_mul]
    change (0 : Int)=Int.mul 0 (L n)
    rcases signCases n with h|h|h <;> rw [h] <;> rfl
  · by_cases hn:n=0
    · subst n
      rw [Nat.mul_zero]
      change (0 : Int)=Int.mul (L m) 0
      rcases signCases m with h|h|h <;> rw [h] <;> rfl
    · unfold L
      rw [if_neg (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_of_ne_zero hm) (Nat.zero_lt_of_ne_zero hn))), if_neg hm, if_neg hn, digits_exact_mul hm hn]
      exact powAddSign _ _

theorem exactMultiplicative : L 1=1 ∧ ∀ {m n:Nat}, Nat.Coprime m n→L (m*n)=Int.mul (L m) (L n) :=
  ⟨exactOne,fun {_ _} _=>exactMul _ _⟩
end Peanlib.LiouvilleExact
#print axioms Peanlib.LiouvilleExact.exactNeZero
#print axioms Peanlib.LiouvilleExact.exactOne
#print axioms Peanlib.LiouvilleExact.exactMul
#print axioms Peanlib.LiouvilleExact.exactMultiplicative
#print axioms Nat.two_mul
#print axioms Peanlib.ScopeListSum.dvdModClean
#print axioms Peanlib.LiouvilleExact.evenIff
#print axioms Peanlib.LiouvilleExact.powPos
#print axioms Peanlib.LiouvilleExact.powNeg
#print axioms Peanlib.LiouvilleExact.powAddSign
#print axioms Peanlib.LiouvilleExact.powNeZero
#print axioms Peanlib.LiouvilleExact.cardOne
#print axioms Peanlib.LiouvilleExact.signCases
#print axioms Nat.zero_mul
#print axioms Nat.mul_zero
#print axioms Nat.mul_ne_zero
