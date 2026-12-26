import LLStrictNativeMinHost
import LLStrictNativeResidueLinked
import Lean.Util.CollectAxioms
namespace Peanlib.LLStrictOrderHost
open Peanlib.ScopeListSum
abbrev DvdPA (d n : Nat) := NEx fun q => d*q=n
abbrev LTrace (m d k z : Nat) := NEx fun v => NEx fun A => NEx fun B =>
  NPair (RGraphPA 4 m v) (NPair (Cell A B 0 v) (NPair (LLStepPA A B k m d) (Cell A B k z)))
abbrev StrictLaw := ∀ k e N m d q : Nat, LLPower k e → LLPower (k+2) N → m+1=N → LLSub m 2 d → LTrace m d k 0 → Peanlib.LucasMinFac.PrimePA q → DvdPA q m → NLt N (q*q)
abbrev RawTarget := ∀ p:Nat, cleanLLZMod (p+2) ((p+2)-2)=llZZero (llQ (p+2)) → Nat.pow 2 (p+2) < Nat.pow (llMinQ (p+2)) 2

theorem powWitness (app : AppendLaw) (n : Nat) : LLPower n (Nat.pow 2 n) := by
  rw [←llQAddOne n]
  exact llPowerWitness app n

theorem zeroIff (small:LLSmallRem) (q r:Nat) (h:r<q) : llZCast q r=llZZero q ↔ r=0 := by
  cases q with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ q=>
    constructor
    · intro e
      have h2:=congrArg Fin.val e
      change r%(q+1)=0 at h2
      exact (llSmallRemValue small r _ h).symm.trans h2
    · intro e; cases e; rfl

theorem strictConditional (law : StrictLaw) : RawTarget := by
  intro p h
  apply Decidable.byContradiction
  intro deny
  apply LLStrictNativeResidueLinked.exportedNegative
  intro app rest; apply rest
  intro uniq rest; apply rest
  intro _pos rest; apply rest
  intro ge2 rest; apply rest
  intro _bound rest; apply rest
  intro _negBound rest; apply rest
  intro small rest; apply rest
  intro _shift rest; apply rest
  intro red rest; apply rest
  intro _sqr rest; apply rest
  intro _plain rest; apply rest
  intro ge3 _rem
  apply LLStrictNativeMinLinked.exportedNegative
  intro _app rest; apply rest
  intro search rest; apply rest
  intro _big _rem2
  let m := llQ (p+2)
  let q := llMinQ (p+2)
  have hp : 2≤p+2 := Nat.le_add_left 2 p
  have hm : 2≤m := llQGe2Value app ge2 (p+2) hp
  have qh : 3≤m := llQGe3Value app ge3 (p+2) hp
  have mpos : 0<m := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm
  have eqZ : cleanLLZMod (p+2) p=llZCast m (cleanLLNat m p) := llZModNatValue app uniq small red m p qh
  have zh : llZCast m (cleanLLNat m p)=llZZero m := eqZ.symm.trans h
  have nz : cleanLLNat m p=0 := (zeroIff small m _ (llNatBound m p mpos)).mp zh
  have least : Peanlib.LucasMinFac.LeastFactorPA m q := Peanlib.LucasMinFac.leastFromSearch search m hm
  apply search
  intro _base more
  apply more
  intro _even more
  apply more
  intro _advance more
  apply more
  intro _terminal prime
  apply least
  intro _lo more
  apply more
  intro dvd _noSmall
  apply llTraceWitness app m (cleanLLNat m) (fun _=>rfl) p
  intro a b first steps last
  have last0 : Cell a b p 0 := nz ▸ last
  have trace : LTrace m (m-2) p 0 := by
    intro no
    apply no (4%m)
    intro noV
    apply noV a
    intro noA
    apply noA b
    intro noB
    exact noB (remGraphPA 4 m) (fun no1=>no1 first (fun no2=>no2 steps last0))
  have result : Nat.pow 2 (p+2)<q*q := (nLtIff _ _).mp (law p (Nat.pow 2 p) (Nat.pow 2 (p+2)) m (m-2) q (powWitness app p) (powWitness app (p+2)) (llQAddOne _) (llSubWitness m 2) trace (prime m q least) dvd)
  exact deny (Eq.mpr (congrArg (fun t=>Nat.pow 2 (p+2)<t) (llSquare q)) result)
#print axioms powWitness
#print axioms zeroIff
#print axioms strictConditional
end Peanlib.LLStrictOrderHost
