import CassiniReplay
import IntFibRecSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.IntCassini
open Peanlib.IntFib Peanlib.IntFibRec Peanlib.ENatPowCompare
abbrev fibH : FibTotalCert := IntFibReplay_fib_total.exportedNegative

theorem mulNegNat (a b:Nat) : (-(Int.ofNat a)) * (-(Int.ofNat b)) = Int.ofNat (a*b) := by
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => change Int.negOfNat (0*(b+1)) = Int.ofNat (0*(b+1));rw [Nat.zero_mul];rfl
  | succ a => cases b <;> rfl
theorem squareCF (z:Int) : Int.pow z 2=z*z := by
  cases z with
  | ofNat a =>
    change Int.ofNat ((1*a)*a)=Int.ofNat (a*a)
    rw [Nat.one_mul]
  | negSucc a =>
    change Int.ofNat ((1*(a+1))*(a+1))=Int.ofNat ((a+1)*(a+1))
    rw [Nat.one_mul]
theorem subSuccCF (a : Nat) : a.succ-a=1 := by
  induction a with
  | zero => rfl
  | succ a ih => exact (Nat.succ_sub_succ_eq_sub (a+1) a).trans ih
theorem subBeforeCF (a : Nat) : a-a.succ=0 := by
  induction a with
  | zero => rfl
  | succ a ih => exact (Nat.succ_sub_succ_eq_sub a (a+1)).trans ih
theorem subStep (a :Nat):Int.subNatNat a a.succ=Int.negSucc 0 := by
  unfold Int.subNatNat
  rw [subSuccCF]
theorem subStep' (a:Nat):Int.subNatNat a.succ a=1 := by
  unfold Int.subNatNat
  rw [subBeforeCF,subSuccCF];rfl
theorem subNat (a b:Nat):Int.ofNat a-Int.ofNat b=Int.subNatNat a b := by
  cases b with
  | zero =>
    change Int.ofNat (a+0)=Int.subNatNat a 0
    unfold Int.subNatNat
    rw [Nat.zero_sub];rfl
  | succ b => rfl
theorem castEven (n:Nat) : Even (Int.ofNat n) ↔ twiceNat n := by
  constructor
  · intro e
    have q : Int.ofNat (n%2)=0 := (evenIffCF _).mp e
    exact (evenDvd n).mpr ((Peanlib.Compare.dvdMod 2 n).mpr (Int.ofNat.inj q))
  · intro e
    exact (evenIffCF _).mpr (congrArg Int.ofNat ((Peanlib.Compare.dvdMod 2 n).mp ((evenDvd n).mp e)))
theorem powEven (n:Nat) (h:Even (Int.ofNat n)) : Int.pow (-1) n=1 := by
  have e:Int.ofNat (n%2)=0 := (evenIffCF _).mp h
  change (if n%2=0 then Int.ofNat (Nat.pow 1 n) else Int.negOfNat (Nat.pow 1 n))=1
  rw [if_pos (Int.ofNat.inj e),show Nat.pow 1 n=1 from Nat.one_pow n];rfl
theorem powOdd (n:Nat) (h:¬Even (Int.ofNat n)) : Int.pow (-1) n=(-1:Int) := by
  have e:¬n%2=0 := fun q=>h ((evenIffCF _).mpr (congrArg Int.ofNat q))
  change (if n%2=0 then Int.ofNat (Nat.pow 1 n) else Int.negOfNat (Nat.pow 1 n))=(-1:Int)
  rw [if_neg e,show Nat.pow 1 n=1 from Nat.one_pow n];rfl

theorem determinant (n:Nat) :
    (twiceNat n → fibNat n.succ*fibNat n.succ = fibNat n*fibNat n.succ+fibNat n*fibNat n+1) ∧
    (¬twiceNat n → fibNat n.succ*fibNat n.succ+1 = fibNat n*fibNat n.succ+fibNat n*fibNat n) := by
  have H:=CassiniPA.Replay.exportedNegative n (fibNat n) (fibNat n.succ) (fibReal n) (fibReal n.succ)
  constructor
  · intro e
    apply Decidable.byContradiction
    intro no
    exact H (fun first _ => no (first ((nEvenIff n).mpr e)))
  · intro e
    apply Decidable.byContradiction
    intro no
    exact H (fun _ second => no (second (fun h=>e ((nEvenIff n).mp h))))

theorem castSubOne (n:Nat) : Int.ofNat n.succ-1=Int.ofNat n := by
  change Int.subNatNat n.succ 1=Int.ofNat n
  unfold Int.subNatNat
  rw [Nat.succ_sub_succ_eq_sub,Nat.zero_sub,Nat.succ_sub_succ_eq_sub,Nat.sub_zero]

theorem fibOfNat (n:Nat) : iFib (Int.ofNat n)=Int.ofNat (fibNat n) := iFibOfNatCF fibH n

theorem natCassini (n:Nat) : iFib ((n:Int)+1)*iFib ((n:Int)-1)-Int.pow (iFib (n:Int)) 2 = Int.pow (-1) n := by
  cases n with
  | zero => rfl
  | succ n =>
    change iFib (Int.ofNat n.succ.succ)*iFib (Int.ofNat n.succ-1)-Int.pow (iFib (Int.ofNat n.succ)) 2=Int.pow (-1) n.succ
    rw [castSubOne,fibOfNat,fibOfNat,fibOfNat,squareCF,fibNext]
    let a:=fibNat n
    let b:=fibNat n.succ
    change Int.ofNat ((a+b)*a)-Int.ofNat (b*b)=Int.pow (-1) n.succ
    rw [subNat]
    have prod:(a+b)*a=a*b+a*a := (Nat.mul_comm _ _).trans ((Nat.mul_add a a b).trans (Nat.add_comm _ _))
    cases cleanDecEven (Int.ofNat n) with
    | isTrue e =>
      have he:=((determinant n).1 ((castEven n).mp e))
      change b*b=a*b+a*a+1 at he
      have sign : ¬Even (Int.ofNat n.succ) := fun h=>((evenNextCF (Int.ofNat n)).mp h) e
      rw [powOdd _ sign,prod,he]
      exact subStep _
    | isFalse e =>
      have he:=((determinant n).2 (fun h=>e ((castEven n).mpr h)))
      change b*b+1=a*b+a*a at he
      have sign : Even (Int.ofNat n.succ) := (evenNextCF (Int.ofNat n)).mpr e
      rw [powEven _ sign,prod,←he]
      exact subStep' _

theorem negShiftPlus (n:Nat) : (-(Int.ofNat n.succ)+1)=-(Int.ofNat n) := by cases n <;> rfl
theorem negShiftMinus (n:Nat) : (-(Int.ofNat n.succ)-1)=-(Int.ofNat n.succ.succ) := rfl

theorem signedCassini (z:Int) : iFib (z+1)*iFib (z-1)-Int.pow (iFib z) 2 = Int.pow (-1) z.natAbs := by
  cases z with
  | ofNat n => exact natCassini n
  | negSucc n =>
    change iFib (-(Int.ofNat n.succ)+1)*iFib (-(Int.ofNat n.succ)-1)-Int.pow (iFib (-(Int.ofNat n.succ))) 2=Int.pow (-1) n.succ
    rw [negShiftPlus,negShiftMinus,signedNegCF fibH,signedNegCF fibH,signedNegCF fibH]
    unfold negCFIte
    rw [fibOfNat,fibOfNat,fibOfNat]
    have hpos:=natCassini n.succ
    change iFib (Int.ofNat n.succ.succ)*iFib (Int.ofNat n.succ-1)-Int.pow (iFib (Int.ofNat n.succ)) 2=Int.pow (-1) n.succ at hpos
    rw [castSubOne,fibOfNat,fibOfNat,fibOfNat,squareCF] at hpos
    let a:=fibNat n;let b:=fibNat n.succ;let c:=fibNat n.succ.succ
    change Int.ofNat (c*a)-Int.ofNat (b*b)=Int.pow (-1) n.succ at hpos
    cases cleanDecEven (Int.ofNat n) with
    | isTrue e =>
      have j:¬Even (Int.ofNat n.succ) := fun h=>((evenNextCF (Int.ofNat n)).mp h) e
      have k:Even (Int.ofNat n.succ.succ) := (evenNextCF (Int.ofNat n.succ)).mpr j
      rw [if_pos e,if_pos k,if_neg j,mulNegNat,squareCF]
      change Int.ofNat (a*c)-Int.ofNat (b*b)=Int.pow (-1) n.succ
      rw [Nat.mul_comm a c];exact hpos
    | isFalse e =>
      have j:Even (Int.ofNat n.succ) := (evenNextCF (Int.ofNat n)).mpr e
      have k:¬Even (Int.ofNat n.succ.succ) := fun h=>((evenNextCF (Int.ofNat n.succ)).mp h) j
      rw [if_neg e,if_neg k,if_pos j,squareCF,mulNegNat]
      change Int.ofNat (a*c)-Int.ofNat (b*b)=Int.pow (-1) n.succ
      rw [Nat.mul_comm a c];exact hpos
end Peanlib.IntCassini
#print axioms Peanlib.IntCassini.determinant
#print axioms Peanlib.IntCassini.natCassini
#print axioms Peanlib.IntCassini.signedCassini
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  for n in [``Peanlib.IntCassini.determinant,``Peanlib.IntCassini.natCassini,``Peanlib.IntCassini.signedCassini] do
    let ax ← collectAxioms n
    unless ax.isEmpty do throwError "unexpected axioms {n}: {ax}"
  let source := `_private.Mathlib.Data.Int.Fib.Lemmas
  let s := Name.str (Name.str (Name.num source 0) "Int") "fib_natCast_succ_mul_fib_natCast_pred_sub_fib_natCast_sq"
  for (src,p) in [(s,``Peanlib.IntCassini.natCassini),(``Int.fib_succ_mul_fib_pred_sub_fib_sq,``Peanlib.IntCassini.signedCassini)] do
    let a ← getConstInfo src
    let b ← getConstInfo p
    let .ok true := Kernel.isDefEq (← getEnv) {} a.type b.type | throwError "actual source mismatch {src}: {a.type} vs {b.type}"
    logInfo "exact zero-axiom: {src}"
