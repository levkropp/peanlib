import MapNormPort
namespace Peanlib.EDSRec
open Lean Elab Command
local instance (priority:=10000) complDecEven : DecidablePred (fun n:Nat=>Even n) := cleanEvenDec
variable {R:Type u} [CommRing R] (b c d:R) (k:Int)

private theorem halfLift2 (n:Nat):n/2+1<n+2 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (halfLe n) 1) (Nat.lt_succ_self (n+1))

def complStep (n:Nat) (rec:∀ j:Nat,j<n→R) : R :=
  match n with
  | 0 => 0
  | 1 => 1
  | (j+2) =>
    let m:=j/2+1
    if hn:Even j then rec m (halfLift2 j) * complTwoCF b c d (m*k) else
      have hnpos : 0<j := by cases j with | zero=>exact False.elim (hn ⟨0,rfl⟩) | succ i=>exact Nat.succ_pos i
      have hlt : m+1<j+2 := Nat.add_lt_add_right (halfLt j hnpos) 2
      rec m (halfLift2 j)^2 * normCF b c d ((m+1)*k+1) * normCF b c d ((m+1)*k-1) -
        rec (m+1) hlt^2 * normCF b c d (m*k+1) * normCF b c d (m*k-1)

def complRecCF (n:Nat):R := WellFounded.Nat.fix (fun x:Nat=>x) (complStep b c d k) n

theorem complStepCongr (n:Nat) (g h:∀ j:Nat,j<n→R)
    (eq:∀ j (hg hh:j<n),g j hg=h j hh):complStep b c d k n g=complStep b c d k n h := by
  rcases n with _|_|n
  all_goals try rfl
  simp only [complStep.eq_3]
  by_cases hn : Even n
  · rw [dif_pos hn,dif_pos hn]
    repeat rw [eq]
  · rw [dif_neg hn,dif_neg hn]
    repeat rw [eq]

theorem complGoCongr (fuel1:Nat) : ∀ n fuel2 (h1:n<fuel1) (h2:n<fuel2),
    WellFounded.Nat.fix.go (fun x:Nat=>x) (complStep b c d k) fuel1 n h1 =
      WellFounded.Nat.fix.go (fun x:Nat=>x) (complStep b c d k) fuel2 n h2 := by
  induction fuel1 with
  | zero => intro n t hn ht;exact False.elim (Nat.not_lt_zero _ hn)
  | succ f ih =>
    intro n t hn ht
    cases t with
    | zero=>exact False.elim (Nat.not_lt_zero _ ht)
    | succ t =>
      apply complStepCongr
      intro j hj1 hj2
      exact ih j t _ _

theorem complFixStep (n:Nat):complRecCF b c d k n=complStep b c d k n (fun j _=>complRecCF b c d k j) := by
  calc
    _ = WellFounded.Nat.fix.go (fun x:Nat=>x) (complStep b c d k) (n+1) n (Nat.lt_succ_self n) := complGoCongr b c d k _ _ _ _ _
    _ = _ := by
      apply complStepCongr
      intro j h1 h2
      exact complGoCongr b c d k _ _ _ _ _

theorem exactComplEven (m:Nat) : complRecCF b c d k (2*(m+1)) =
    complRecCF b c d k (m+1)*complTwoCF b c d ((m+1)*k) := by
  rw [show 2*(m+1)=2*m+2 by rfl,complFixStep,complStep.eq_3,dif_pos (show Even (2*m) from ⟨m,Nat.two_mul m⟩),halfTwicePA]
  rfl

theorem exactComplOdd (m:Nat) : complRecCF b c d k (2*(m+1)+1) =
    complRecCF b c d k (m+1)^2 * normCF b c d ((m+2)*k+1) * normCF b c d ((m+2)*k-1) -
      complRecCF b c d k (m+2)^2 * normCF b c d ((m+1)*k+1) * normCF b c d ((m+1)*k-1) := by
  rw [show 2*(m+1)+1=2*m+1+2 by rfl,complFixStep,complStep.eq_3,dif_neg (notEvenOddPA m)]
  change complRecCF b c d k ((2*m+1)/2+1)^2 * normCF b c d ((Int.ofNat (((2*m+1)/2+1)+1))*k+1) * normCF b c d ((Int.ofNat (((2*m+1)/2+1)+1))*k-1) -
      complRecCF b c d k ((2*m+1)/2+1+1)^2 * normCF b c d ((Int.ofNat ((2*m+1)/2+1))*k+1) * normCF b c d ((Int.ofNat ((2*m+1)/2+1))*k-1) = _
  rw [halfOddPA]
  rfl
#print axioms halfLift2
#print axioms complStep
#print axioms complRecCF
#print axioms complStepCongr
#print axioms complGoCongr
#print axioms complFixStep
#print axioms exactComplEven
#print axioms exactComplOdd
run_cmd do
 let e←getEnv
 let .ok true := Kernel.isDefEq e {} (mkConst `complEDS' [Level.param `u]) (mkConst `Peanlib.EDSRec.complRecCF [Level.param `u]) | throwError "native complEDS' not equal"
 IO.println "literal native complEDS' kernel equal"
end Peanlib.EDSRec
