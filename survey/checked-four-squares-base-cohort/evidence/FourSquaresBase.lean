import Replay
import GraphHost
import Peanis.Analysis.Integers
import Mathlib.NumberTheory.SumFourSquares
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.FourSquaresBase
open Peanlib.Compare Peanis.Analysis.Difference
def im (a b:Nat) : Int := Int.mul (Int.ofNat a) (Int.ofNat b)
def q1 (a b c d x y z w:Nat) : Int := Int.sub (Int.sub (Int.sub (im a x) (im b y)) (im c z)) (im d w)
def q2 (a b c d x y z w:Nat) : Int := Int.sub (Int.add (Int.add (im a y) (im b x)) (im c w)) (im d z)
def q3 (a b c d x y z w:Nat) : Int := Int.add (Int.add (Int.sub (im a z) (im b w)) (im c x)) (im d y)
def q4 (a b c d x y z w:Nat) : Int := Int.add (Int.sub (Int.add (im a w) (im b z)) (im c y)) (im d x)
theorem addVal (a b c:Nat) : value (a+c) b = value a b + Int.ofNat c := by
  have E:=Peanis.Analysis.Difference.add a b c 0
  rw [Nat.add_zero,Peanis.Analysis.Difference.pos] at E
  exact E
theorem subVal (a b c:Nat) : value a (b+c) = value a b - Int.ofNat c := by
  have E:=Peanis.Analysis.Difference.add a b 0 c
  have F:=Peanis.Analysis.Difference.flip c 0
  rw [Peanis.Analysis.Difference.pos] at F
  rw [Nat.add_zero,F] at E
  exact E
theorem q1Val (a b c d x y z w:Nat) : q1 a b c d x y z w=value (a*x) (b*y+c*z+d*w) := by
  change Int.ofNat (a*x)-Int.ofNat (b*y)-Int.ofNat (c*z)-Int.ofNat (d*w)=_
  rw [← Peanis.Analysis.Difference.pos (a*x),← subVal (a*x) 0 (b*y),Nat.zero_add,← subVal,← subVal]
theorem q2Val (a b c d x y z w:Nat) : q2 a b c d x y z w=value (a*y+b*x+c*w) (d*z) := by
  change Int.ofNat (a*y)+Int.ofNat (b*x)+Int.ofNat (c*w)-Int.ofNat (d*z)=_
  rw [← Peanis.Analysis.Difference.pos (a*y),← addVal,← addVal,← subVal,Nat.zero_add]
theorem q3Val (a b c d x y z w:Nat) : q3 a b c d x y z w=value (a*z+c*x+d*y) (b*w) := by
  change Int.ofNat (a*z)-Int.ofNat (b*w)+Int.ofNat (c*x)+Int.ofNat (d*y)=_
  rw [← Peanis.Analysis.Difference.pos (a*z),← subVal,Nat.zero_add,← addVal,← addVal]
theorem q4Val (a b c d x y z w:Nat) : q4 a b c d x y z w=value (a*w+b*z+d*x) (c*y) := by
  change Int.ofNat (a*w)+Int.ofNat (b*z)-Int.ofNat (c*y)+Int.ofNat (d*x)=_
  rw [← Peanis.Analysis.Difference.pos (a*w),← addVal,← subVal,Nat.zero_add,← addVal]
abbrev GapPA (a b r:Nat) := (a+r=b→False)→b+r=a
theorem gapValue (a b:Nat) : GapPA a b (value a b).natAbs := by
  cases h:value a b with
  | ofNat n =>
    have e := (Peanis.Analysis.Difference.eq a b n 0).mp (h.trans (Peanis.Analysis.Difference.pos n).symm)
    rw [Nat.add_zero] at e
    exact fun _=>e.symm
  | negSucc n =>
    have e := (Peanis.Analysis.Difference.eq a b 0 (n+1)).mp (h.trans (Peanis.Analysis.Difference.neg n).symm)
    rw [Nat.add_zero] at e
    exact fun no=>False.elim (no e)
def norm (a b c d:Nat) := a*a+b*b+c*c+d*d
def normPow (a b c d:Nat) := Nat.pow a 2+Nat.pow b 2+Nat.pow c 2+Nat.pow d 2
theorem sqEq (a:Nat) : Nat.pow a 2=a*a := congrArg (fun m:Nat=>m*a) (Nat.one_mul a)
theorem normEq (a b c d:Nat) : normPow a b c d=norm a b c d := by
  unfold normPow norm
  rw [sqEq a,sqEq b,sqEq c,sqEq d]
theorem identityCore (a b c d x y z w:Nat) : norm (q1 a b c d x y z w).natAbs (q2 a b c d x y z w).natAbs (q3 a b c d x y z w).natAbs (q4 a b c d x y z w).natAbs =
    norm a b c d * norm x y z w := by
  apply Decidable.byContradiction
  intro no
  apply Replay.exportedNegative
  intro id rest
  have g1 : GapPA (a*x) (b*y+c*z+d*w) (q1 a b c d x y z w).natAbs := by rw [q1Val];exact gapValue _ _
  have g2 : GapPA (a*y+b*x+c*w) (d*z) (q2 a b c d x y z w).natAbs := by rw [q2Val];exact gapValue _ _
  have g3 : GapPA (a*z+c*x+d*y) (b*w) (q3 a b c d x y z w).natAbs := by rw [q3Val];exact gapValue _ _
  have g4 : GapPA (a*w+b*z+d*x) (c*y) (q4 a b c d x y z w).natAbs := by rw [q4Val];exact gapValue _ _
  exact no (id a b c d x y z w _ _ _ _ g1 g2 g3 g4)
theorem exact_identity (a b c d x y z w:Nat) :
    normPow (q1 a b c d x y z w).natAbs (q2 a b c d x y z w).natAbs (q3 a b c d x y z w).natAbs (q4 a b c d x y z w).natAbs =
    normPow a b c d * normPow x y z w := by
  rw [normEq,normEq a b c d,normEq x y z w]
  exact identityCore a b c d x y z w
theorem exact_bound {a b c d k m:Nat} (h:normPow a b c d=k*m) (ha:2*a<m) (hb:2*b<m)
    (hc:2*c<m) (hd:2*d<m) : k<m := by
  apply Decidable.byContradiction
  intro no
  apply Replay.exportedNegative
  intro _ rest
  apply rest
  intro _ bound
  exact no ((nltIff k m).mp (bound a b c d k m ((normEq _ _ _ _).symm.trans h)
    ((nltIff _ _).mpr ha) ((nltIff _ _).mpr hb) ((nltIff _ _).mpr hc) ((nltIff _ _).mpr hd)))
end Peanlib.FourSquaresBase
#print axioms Peanlib.FourSquaresBase.gapValue
#print axioms Peanlib.FourSquaresBase.exact_identity
#print axioms Peanlib.FourSquaresBase.exact_bound
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  for (source,proof) in [(`Nat.euler_four_squares,`Peanlib.FourSquaresBase.exact_identity),(`Int.lt_of_sum_four_squares_eq_mul,`Peanlib.FourSquaresBase.exact_bound)] do
    let s ← getConstInfo source
    let t ← getConstInfo proof
    let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "type mismatch {source}: {s.type} vs {t.type}"
    let ax ← collectAxioms proof
    unless ax.isEmpty do throwError "Axioms {source}: {ax}"
    logInfo m!"exact zero-axiom: {source}"
