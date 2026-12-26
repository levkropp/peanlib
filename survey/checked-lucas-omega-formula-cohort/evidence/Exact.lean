import LucasOmegaExact
import Lean.Util.CollectAxioms
namespace Peanlib.LLOmegaFormula
open Peanlib.ScopeListSum Peanlib.LLOmegaHost
open Lean Elab Command
set_option maxHeartbeats 512000000
set_option maxRecDepth 65536

def xSub (q:Nat) (a b:LucasLehmer.X q) : LucasLehmer.X q := (llZSub q a.1 b.1,llZSub q a.2 b.2)
def xFormula (p:Nat) (k:Int) : LucasLehmer.X (llMinQ (p+2)) :=
  let q:=llMinQ (p+2)
  xSub q (llXMul q (llXMul q (llXIntCast q k) (llXNatCast q (llQ (p+2)))) (power q (Nat.pow 2 p))) (llXOne q)
def xFormulaAlt (p:Nat) (k:Int) : LucasLehmer.X (llMinQ (p+2)) :=
  let q:=llMinQ (p+2)
  xSub q (llXMul q (llXIntCast q (Int.mul k (Int.ofNat (llQ (p+2))))) (power q (Nat.pow 2 p))) (llXOne q)
abbrev RawTarget := ∀ p:Nat, cleanLLZMod (p+2) ((p+2)-2)=llZZero (llQ (p+2)) → ∃ k:Int,power (llMinQ (p+2)) (Nat.pow 2 (p+1)) = xFormula p k
abbrev RawTargetAlt := ∀ p:Nat, cleanLLZMod (p+2) ((p+2)-2)=llZZero (llQ (p+2)) → ∃ k:Int,power (llMinQ (p+2)) (Nat.pow 2 (p+1)) = xFormulaAlt p k

theorem intCastZero (small:LLSmallRem) (q:Nat) (hq:0<q) : llXIntCast q 0=llXZero q := by
  cases q with
  | zero=>exact False.elim (Nat.not_lt_zero _ hq)
  | succ q=>
    apply llXProdEq
    · apply llFinExt
      change 0%(q+1)=0
      exact llSmallRemValue small 0 _ (Nat.zero_lt_succ _)
    · rfl

theorem zeroMul (small:LLSmallRem) (q:Nat) (hq:0<q) (a:LucasLehmer.X q) : llXMul q (llXZero q) a=llXZero q := by
  cases q with
  | zero=>exact False.elim (Nat.not_lt_zero _ hq)
  | succ q=>
    have h0 : 0%(q+1)=0 := llSmallRemValue small 0 _ (Nat.zero_lt_succ _)
    have prodZero (t:Nat) : (0*t)%(q+1)=0 := (congrArg (fun u=>u%(q+1)) (Nat.zero_mul t)).trans h0
    have inner : ((3%(q+1))*0)%(q+1)=0 := (congrArg (fun u=>u%(q+1)) (Nat.mul_zero (3%(q+1)))).trans h0
    apply llXProdEq
    · apply llFinExt
      change ((0*a.1.val)%(q+1) + (((3%(q+1))*0)%(q+1)*a.2.val)%(q+1))%(q+1)=0
      rw [prodZero,inner,prodZero]
      exact h0
    · apply llFinExt
      change ((0*a.2.val)%(q+1) + (0*a.1.val)%(q+1))%(q+1)=0
      rw [prodZero,prodZero]
      exact h0

theorem zeroSubOne (q:Nat) (hq:0<q) : xSub q (llXZero q) (llXOne q)=negOne q := by
  cases q with
  | zero=>exact False.elim (Nat.not_lt_zero _ hq)
  | succ q=>rfl

theorem formulaZero (p:Nat) : xFormula p 0=negOne (llMinQ (p+2)) := by
  let q:=llMinQ (p+2)
  let : Decidable (xFormula p 0=negOne q) := llXDecEq _ _ _
  apply Decidable.byContradiction
  intro deny
  apply LLStrictNativeResidueLinked.exportedNegative
  intro _app rest; apply rest
  intro _uniq rest; apply rest
  intro _pos rest; apply rest
  intro _ge2 rest; apply rest
  intro _bound rest; apply rest
  intro _negBound rest; apply rest
  intro small rest; apply rest
  intro _shift rest; apply rest
  intro _red rest; apply rest
  intro _sqr rest; apply rest
  intro _plain rest; apply rest
  intro _ge3 _rem
  have hq:0<q := llMinFacPos (llQ (p+2))
  apply deny
  change xSub q (llXMul q (llXMul q (llXIntCast q 0) (llXNatCast q (llQ (p+2)))) (power q (Nat.pow 2 p))) (llXOne q)=negOne q
  rw [intCastZero small q hq,zeroMul small q hq _,zeroMul small q hq _,zeroSubOne q hq]

theorem exact : ∀ p:Nat, cleanLLZMod (p+2) ((p+2)-2)=llZZero (llQ (p+2)) → ∃ k:Int,power (llMinQ (p+2)) (Nat.pow 2 (p+1)) = xFormula p k := by
  intro p h
  exact ⟨0,(Peanlib.LucasOmegaExact.negative p h).trans (formulaZero p).symm⟩
#print axioms intCastZero
#print axioms zeroMul
#print axioms zeroSubOne
#print axioms formulaZero
#print axioms exact
end Peanlib.LLOmegaFormula

