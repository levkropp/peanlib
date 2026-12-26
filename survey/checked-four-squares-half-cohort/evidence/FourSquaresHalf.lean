import Replay
import QuadraticHost
import Mathlib.NumberTheory.SumFourSquares
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.FourSquaresHalf
open Peanlib.Compare Peanlib.QuadraticHost
def norm (a b c d:Nat) := a*a+b*b+c*c+d*d
def Rep (n:Nat) := ∃ a b c d:Nat,norm a b c d=n
theorem selfLeSq (a:Nat) : a≤a*a := by
  cases a with
  | zero => exact Nat.le_refl _
  | succ a => exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
theorem repBounds {a b c d n:Nat} (e:norm a b c d=n) : a≤n ∧ b≤n ∧ c≤n ∧ d≤n := by
  unfold norm at e
  exact ⟨e ▸ Nat.le_trans (selfLeSq a) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),
    e ▸ Nat.le_trans (selfLeSq b) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))),
    e ▸ Nat.le_trans (selfLeSq c) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)),
    e ▸ Nat.le_trans (selfLeSq d) (Nat.le_add_left _ _)⟩
theorem repStable (n:Nat) : (¬¬Rep n)→Rep n := by
  intro h
  let Pd (a b c:Nat) := ∃ d,d≤n ∧ norm a b c d=n
  let Pc (a b:Nat) := ∃ c,c≤n ∧ Pd a b c
  let Pb (a:Nat) := ∃ b,b≤n ∧ Pc a b
  let dd : Decidable (∃ a,a≤n ∧ Pb a) := boundedDec Pb (fun a=>boundedDec (Pc a)
    (fun b=>boundedDec (Pd a b) (fun c=>boundedDec (fun d=>norm a b c d=n) (fun _=>Nat.decEq _ _) n) n) n) n
  have e : ∃ a,a≤n ∧ Pb a := by
    apply @Decidable.byContradiction _ dd
    intro deny
    apply h
    intro H
    obtain ⟨a,b,c,d,e⟩:=H
    have bounds:=repBounds e
    exact deny ⟨a,bounds.1,b,bounds.2.1,c,bounds.2.2.1,d,bounds.2.2.2,e⟩
  obtain ⟨a,_,b,_,c,_,d,_,e⟩:=e
  exact ⟨a,b,c,d,e⟩
theorem halfNat (m a b c d:Nat) (h:norm a b c d=2*m) : Rep m := by
  apply repStable
  intro deny
  exact Replay.exportedNegative a b c d m h (fun a ha=>ha (fun b hb=>hb (fun c hc=>hc (fun d e=>deny ⟨a,b,c,d,e⟩))))
theorem sqAbs (x:Int) : Int.pow x 2=Int.ofNat (x.natAbs*x.natAbs) := by
  cases x with
  | ofNat x => exact congrArg Int.ofNat (congrArg (fun m:Nat=>m*x) (Nat.one_mul x))
  | negSucc x => exact congrArg Int.ofNat (congrArg (fun m:Nat=>m*(x+1)) (Nat.one_mul (x+1)))
theorem exact_private {m a b c d:Int} (h : Int.pow a 2+Int.pow b 2+Int.pow c 2+Int.pow d 2=Int.mul (Int.ofNat 2) m) :
    ∃ w x y z:Int,Int.pow w 2+Int.pow x 2+Int.pow y 2+Int.pow z 2=m := by
  rw [sqAbs a,sqAbs b,sqAbs c,sqAbs d] at h
  change Int.ofNat (norm a.natAbs b.natAbs c.natAbs d.natAbs)=Int.mul (Int.ofNat 2) m at h
  cases m with
  | negSucc m => exact False.elim (Int.noConfusion h)
  | ofNat m =>
    have e : norm a.natAbs b.natAbs c.natAbs d.natAbs=2*m := Int.ofNat.inj h
    obtain ⟨w,x,y,z,eq⟩:=halfNat m a.natAbs b.natAbs c.natAbs d.natAbs e
    refine ⟨Int.ofNat w,Int.ofNat x,Int.ofNat y,Int.ofNat z,?_⟩
    rw [sqAbs,sqAbs,sqAbs,sqAbs]
    exact congrArg Int.ofNat eq
end Peanlib.FourSquaresHalf
#print axioms Peanlib.FourSquaresHalf.repStable
#print axioms Peanlib.FourSquaresHalf.exact_private
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let source := (Name.str (Name.str (Name.num `_private.Mathlib.NumberTheory.SumFourSquares 0) "Nat") "sum_four_squares_of_two_mul_sum_four_squares")
  unless ("`" ++ source.toString) == "`_private.Mathlib.NumberTheory.SumFourSquares.0.Nat.sum_four_squares_of_two_mul_sum_four_squares" do throwError "private source canonical kernel name mismatch"
  let s ← getConstInfo source
  let t ← getConstInfo ``Peanlib.FourSquaresHalf.exact_private
  let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "type mismatch {s.type} vs {t.type}"
  let ax ← collectAxioms ``Peanlib.FourSquaresHalf.exact_private
  unless ax.isEmpty do throwError "Axioms {ax}"
  logInfo "exact zero-axiom: _private.Mathlib.NumberTheory.SumFourSquares.0.Nat.sum_four_squares_of_two_mul_sum_four_squares"
