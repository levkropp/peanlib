import Replay
import GraphBridge
import BinaryNat
import Mathlib.Data.Num.Bitwise
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.BinaryShiftAlias
open Peanlib.Compare Peanlib.BinaryNat
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev Pow (a k x:Nat):=nTrace (fun _ x=>x*a) k x
abbrev SL (a k x:Nat):=nEx fun t=>nPair (Pow 2 k t) (x=a*t)
abbrev SR (a k x:Nat):=nEx fun t=>nPair (Pow 2 k t) (nQuot a t x)
abbrev Total := ∀ a k:Nat,nEx (Pow a k)
abbrev QuotComp := ∀ n d q z:Nat,nle 1 d→nQuot n d q→nQuot q 2 z→nQuot n (d*2) z
abbrev LeftUnique := ∀ a k x y:Nat,SL a k x→SL a k y→x=y
abbrev RightUnique := ∀ a k x y:Nat,SR a k x→SR a k y→x=y
abbrev HalfEven := ∀ a:Nat,nQuot (a+a) 2 a
abbrev HalfOdd := ∀ a:Nat,nQuot (a+a+1) 2 a
abbrev Bundle := nPair Total (nPair QuotComp (nPair LeftUnique (nPair RightUnique (nPair HalfEven HalfOdd))))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.BinaryShiftAlias.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "binary shift PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.BinaryShiftAlias.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

theorem total : Total := fun a k no=>laws (fun v _=>v a k no)
theorem comp : QuotComp := fun n d q z hd hq hz no=>laws (fun _ r=>r (fun v _=>v n d q z hd hq hz no))
theorem leftUnique : LeftUnique := by
  intro a k x y hx hy;apply Decidable.byContradiction;intro no
  exact laws (fun _ r=>r (fun _ s=>s (fun v _=>no (v a k x y hx hy))))
theorem rightUnique : RightUnique := by
  intro a k x y hx hy;apply Decidable.byContradiction;intro no
  exact laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun v _=>no (v a k x y hx hy)))))
theorem halfEven : HalfEven := fun a no=>laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun _ u=>u (fun v _=>v a no)))))
theorem halfOdd : HalfOdd := fun a no=>laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun _ u=>u (fun _ v=>v a no)))))

theorem doubleCF (a:Nat):2*a=a+a := (Nat.mul_comm _ _).trans ((Nat.mul_succ a 1).trans (congrArg (·+a) (Nat.mul_one a)))
theorem shiftLeftVal (a n:Nat):Nat.shiftLeft a n=a*Nat.pow 2 n := by
  induction n generalizing a with
  | zero=>exact (Nat.mul_one _).symm
  | succ n ih=>
    change Nat.shiftLeft (2*a) n=a*(Nat.pow 2 n*2)
    rw [ih]
    exact (congrArg (·*Nat.pow 2 n) (Nat.mul_comm 2 a)).trans ((Peanlib.Compare.mulAssoc _ _ _).trans (congrArg (a*·) (Nat.mul_comm _ _)))
theorem divOneCF (a:Nat):a=a/1 := by
  apply (ndivIff _ _ _).mp
  intro no;apply no
  · intro h;cases h
  · intro _ deny;apply deny 0;intro h;exact h ((nleIff _ _).mpr (Nat.le_refl 1)) ((congrArg (·+0) (Nat.one_mul a)).trans (Nat.add_zero a))

theorem twoPowPos (n:Nat):0<Nat.pow 2 n := by
  induction n with
  | zero=>exact Nat.succ_pos 0
  | succ n ih=>exact Nat.mul_pos ih (Nat.succ_pos 1)

theorem shiftRightVal (a n:Nat):Nat.shiftRight a n=a/Nat.pow 2 n := by
  induction n with
  | zero=>exact divOneCF a
  | succ n ih=>
    change Nat.shiftRight a n/2=a/(Nat.pow 2 n*2)
    rw [ih]
    exact (ndivIff _ _ _).mp (comp a (Nat.pow 2 n) (a/Nat.pow 2 n) (a/Nat.pow 2 n/2) ((nleIff _ _).mpr (twoPowPos n)) ((ndivIff _ _ _).mpr rfl) ((ndivIff _ _ _).mpr rfl))
theorem leftNative (a n:Nat):SL a n (Nat.shiftLeft a n) := fun no=>no (Nat.pow 2 n) (fun reject=>reject ((nPowerIff total _ _ _).mpr rfl) (shiftLeftVal a n))
theorem rightNative (a n:Nat):SR a n (Nat.shiftRight a n) := fun no=>no (Nat.pow 2 n) (fun reject=>reject ((nPowerIff total _ _ _).mpr rfl) ((ndivIff _ _ _).mpr (shiftRightVal a n)))

theorem pShiftLeft (p:PosNum) (n:Nat):pVal (PosNum.shiftl p n)=Nat.shiftLeft (pVal p) n := by
  induction n generalizing p with
  | zero=>rfl
  | succ n ih=>
    change pVal (PosNum.shiftl p.bit0 n)=Nat.shiftLeft (2*pVal p) n
    rw [ih,pBit0,←doubleCF]
theorem nShiftLeft (p:Num) (n:Nat):nVal (Num.shiftl p n)=Nat.shiftLeft (nVal p) n := by
  cases p with
  | zero=>exact (shiftLeftVal 0 n).symm ▸ (Nat.zero_mul _).symm
  | pos p=>exact pShiftLeft p n

theorem shiftRightStep (a n:Nat):Nat.shiftRight (a/2) n=Nat.shiftRight a n.succ := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg (·/2) ih
theorem shiftRightZero (n:Nat):Nat.shiftRight 0 n=0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact (congrArg (·/2) ih).trans rfl

theorem pShiftRight (p:PosNum) (n:Nat):nVal (PosNum.shiftr p n)=Nat.shiftRight (pVal p) n := by
  induction n generalizing p with
  | zero=>cases p <;> rfl
  | succ n ih=>
    cases p with
    | one=>
      change 0=Nat.shiftRight 1 n.succ
      rw [←shiftRightStep];exact (shiftRightZero n).symm
    | bit0 p=>
      change nVal (PosNum.shiftr p n)=Nat.shiftRight (pVal p+pVal p) n.succ
      rw [ih,←shiftRightStep,←(ndivIff _ _ _).mp (halfEven (pVal p))]
    | bit1 p=>
      change nVal (PosNum.shiftr p n)=Nat.shiftRight (pVal p+pVal p+1) n.succ
      rw [ih,←shiftRightStep,←(ndivIff _ _ _).mp (halfOdd (pVal p))]
theorem nShiftRight (p:Num) (n:Nat):nVal (Num.shiftr p n)=Nat.shiftRight (nVal p) n := by
  cases p with
  | zero=>exact (shiftRightZero n).symm
  | pos p=>exact pShiftRight p n

theorem pLeftGraph (p:PosNum) (n:Nat):SL (pVal p) n (pVal (PosNum.shiftl p n)) := (pShiftLeft p n).symm ▸ leftNative (pVal p) n
theorem pRightGraph (p:PosNum) (n:Nat):SR (pVal p) n (nVal (PosNum.shiftr p n)) := (pShiftRight p n).symm ▸ rightNative (pVal p) n
theorem nLeftGraph (p:Num) (n:Nat):SL (nVal p) n (nVal (Num.shiftl p n)) := (nShiftLeft p n).symm ▸ leftNative (nVal p) n
theorem nRightGraph (p:Num) (n:Nat):SR (nVal p) n (nVal (Num.shiftr p n)) := (nShiftRight p n).symm ▸ rightNative (nVal p) n

theorem exactPL : ∀ (p:PosNum) (n:Nat),PosNum.shiftl p n=p<<<n := by
  intro p n;apply pInj _ _;exact leftUnique _ _ _ _ (pLeftGraph p n) (pLeftGraph p n)
theorem exactPR : ∀ (p:PosNum) (n:Nat),PosNum.shiftr p n=p>>>n := by
  intro p n;apply nInj _ _;exact rightUnique _ _ _ _ (pRightGraph p n) (pRightGraph p n)
theorem exactNL : ∀ (p:Num) (n:Nat),Num.shiftl p n=p<<<n := by
  intro p n;apply nInj _ _;exact leftUnique _ _ _ _ (nLeftGraph p n) (nLeftGraph p n)
theorem exactNR : ∀ (p:Num) (n:Nat),Num.shiftr p n=p>>>n := by
  intro p n;apply nInj _ _;exact rightUnique _ _ _ _ (nRightGraph p n) (nRightGraph p n)
#print axioms shiftRightVal
#print axioms pShiftRight
#print axioms exactPL
#print axioms exactPR
#print axioms exactNL
#print axioms exactNR
end Peanlib.BinaryShiftAlias

