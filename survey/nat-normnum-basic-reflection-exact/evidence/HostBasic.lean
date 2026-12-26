import Replay
import GraphBridge
import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.PowMod
import Lean.Elab.Command
namespace Peanlib.NatNormReflect
open Peanlib.Compare
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev Pow (a n x:Nat):=nTrace (fun _ x=>x*a) n x
abbrev Sub (a b c:Nat):=nPair (nle b a→b+c=a) (nle a b→c=0)
abbrev Gcd (a b c:Nat):=nPair (nDvd c a) (nPair (nDvd c b) (∀d,nDvd d a→nDvd d b→nDvd d c))
abbrev Lcm (a b c:Nat):=nPair (nDvd a c) (nPair (nDvd b c) (∀d,nDvd a d→nDvd b d→nDvd c d))
abbrev Sqrt (a c:Nat):=nPair (nle (c*c) a) (nle a.succ (c.succ*c.succ))
abbrev Square (a:Nat):=nEx fun b=>b*b=a
abbrev T_powerTotal := ∀ a n:Nat,nEx (Pow a n)
abbrev T_succ := ∀ a x c:Nat,a=x→x.succ=c→a.succ=c
abbrev T_sub := ∀ a b x y c:Nat,a=x→b=y→Sub x y c→Sub a b c
abbrev T_mod := ∀ a b x y c:Nat,a=x→b=y→nRem x y c→nRem a b c
abbrev T_div := ∀ a b x y c:Nat,a=x→b=y→nQuot x y c→nQuot a b c
abbrev T_gcd := ∀ a b x y c:Nat,a=x→b=y→Gcd x y c→Gcd a b c
abbrev T_lcm := ∀ a b x y c:Nat,a=x→b=y→Lcm x y c→Lcm a b c
abbrev T_sqrt := ∀ a x c:Nat,a=x→Sqrt x c→Sqrt a c
abbrev T_log := ∀ a b x y c:Nat,a=x→b=y→nLog x y c→nLog a b c
abbrev T_clog := ∀ a b x y c:Nat,a=x→b=y→nClog x y c→nClog a b c
abbrev T_dvdTrue := ∀ a b x y:Nat,a=x→b=y→nRem y x 0→nDvd a b
abbrev T_dvdFalse := ∀ a b x y c:Nat,a=x→b=y→nRem y x c.succ→(nDvd a b→False)
abbrev T_square := ∀ a x b:Nat,a=x→b*b=x→Square a
abbrev T_notSquare := ∀ a x b c:Nat,a=x→b*b=c→nle c.succ x→nle x (c+2*b)→(Square a→False)
abbrev T_modZeroZero := ∀ a p z:Nat,Pow a 0 p→nRem p 0 z→z=1
abbrev T_modZeroOne := ∀ a p z:Nat,Pow a 0 p→nRem p 1 z→z=0
abbrev T_modZeroBig := ∀ a b p z:Nat,Pow a 0 p→nRem p b.succ.succ z→z=1
abbrev T_modOne := ∀ a b p z:Nat,Pow a 1 p→nRem p b z→nRem a b z
abbrev Bundle := nPair T_powerTotal (nPair T_succ (nPair T_sub (nPair T_mod (nPair T_div (nPair T_gcd (nPair T_lcm (nPair T_sqrt (nPair T_log (nPair T_clog (nPair T_dvdTrue (nPair T_dvdFalse (nPair T_square (nPair T_notSquare (nPair T_modZeroZero (nPair T_modZeroOne (nPair T_modZeroBig (T_modOne)))))))))))))))))
open Lean Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
 let ty:=mkConst `Peanlib.NatNormReflect.Bundle
 let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "full concrete norm reflection PA bundle mismatch"
 addDecl (.thmDecl {name:=`Peanlib.NatNormReflect.certified,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
instance remStable (a b c:Nat):Stable (nRem a b c) := ⟨fun h no=>h (fun p=>p no)⟩
instance quotStable (a b c:Nat):Stable (nQuot a b c) := ⟨fun h no=>h (fun p=>p no)⟩
theorem firstP {a b:Prop}[Stable a](h:nPair a b):a := Stable.take (fun no=>h (fun p _=>no p))
theorem tailP {a b:Prop}[Stable b](h:nPair a b):b := Stable.take (fun no=>h (fun _ p=>no p))
theorem law_powerTotal : T_powerTotal := firstP (certified)
theorem law_succ : T_succ := firstP (tailP (certified))
theorem law_sub : T_sub := firstP (tailP (tailP (certified)))
theorem law_mod : T_mod := firstP (tailP (tailP (tailP (certified))))
theorem law_div : T_div := firstP (tailP (tailP (tailP (tailP (certified)))))
theorem law_gcd : T_gcd := firstP (tailP (tailP (tailP (tailP (tailP (certified))))))
theorem law_lcm : T_lcm := firstP (tailP (tailP (tailP (tailP (tailP (tailP (certified)))))))
theorem law_sqrt : T_sqrt := firstP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (certified))))))))
theorem law_log : T_log := firstP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (certified)))))))))
theorem law_clog : T_clog := firstP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (certified))))))))))
theorem law_dvdTrue : T_dvdTrue := firstP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (certified)))))))))))
theorem law_dvdFalse : T_dvdFalse := firstP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (certified))))))))))))
theorem law_square : T_square := firstP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (certified)))))))))))))
theorem law_notSquare : T_notSquare := firstP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (certified))))))))))))))
theorem law_modZeroZero : T_modZeroZero := firstP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (certified)))))))))))))))
theorem law_modZeroOne : T_modZeroOne := firstP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (certified))))))))))))))))
theorem law_modZeroBig : T_modZeroBig := firstP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (certified)))))))))))))))))
theorem law_modOne : T_modOne := tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (tailP (certified)))))))))))))))))
@[instance_reducible] def amo : AddMonoidWithOne Nat where
  add:=Nat.add
  add_assoc:=Nat.add_assoc
  zero:=0
  zero_add:=Nat.zero_add
  add_zero:=Nat.add_zero
  nsmul:=fun n x=>Nat.mul n x
  nsmul_zero:=Nat.zero_mul
  nsmul_succ:=Nat.succ_mul
  one:=1
  natCast:=id
  natCast_zero:=rfl
  natCast_succ:=fun _=>rfl
abbrev IsN (a n:Nat):=@Mathlib.Meta.NormNum.IsNat Nat amo a n
abbrev Dvd (a b:Nat):=∃ d:Nat,b=Nat.mul a d
abbrev Sq (a:Nat):=∃ b:Nat,a=Nat.mul b b
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (a,b) in [(mkConst `Peanlib.Compare.floorLog,mkConst `Nat.log),(mkConst `Peanlib.Compare.ceilLog,mkConst `Nat.clog)] do
    let .ok true := Kernel.isDefEq env {} a b | throwError "actual native log definitions mismatch"

theorem exact_succ : ∀{a x c:Nat},IsN a x→x.succ=c→IsN a.succ c := fun ha hc=>⟨law_succ _ _ _ ha.out hc⟩
theorem exact_sub : ∀{a b x y c:Nat},IsN a x→IsN b y→Nat.sub x y=c→IsN (Nat.sub a b) c := fun ha hb hc=>⟨((nsubIff _ _ _).mp (law_sub _ _ _ _ _ ha.out hb.out ((nsubIff _ _ _).mpr hc.symm))).symm⟩
theorem exact_mod : ∀{a b x y c:Nat},IsN a x→IsN b y→Nat.mod x y=c→IsN (Nat.mod a b) c := fun ha hb hc=>⟨((nmodIff _ _ _).mp (law_mod _ _ _ _ _ ha.out hb.out ((nmodIff _ _ _).mpr hc.symm))).symm⟩
theorem exact_div : ∀{a b x y c:Nat},IsN a x→IsN b y→Nat.div x y=c→IsN (Nat.div a b) c := fun ha hb hc=>⟨((ndivIff _ _ _).mp (law_div _ _ _ _ _ ha.out hb.out ((ndivIff _ _ _).mpr hc.symm))).symm⟩
theorem exact_gcd : ∀{a b x y c:Nat},IsN a x→IsN b y→Nat.gcd x y=c→IsN (Nat.gcd a b) c := fun ha hb hc=>⟨((nGcdIff _ _ _).mp (law_gcd _ _ _ _ _ ha.out hb.out ((nGcdIff _ _ _).mpr hc.symm))).symm⟩
theorem exact_lcm : ∀{a b x y c:Nat},IsN a x→IsN b y→Nat.lcm x y=c→IsN (Nat.lcm a b) c := fun ha hb hc=>⟨((nLcmIff _ _ _).mp (law_lcm _ _ _ _ _ ha.out hb.out ((nLcmIff _ _ _).mpr hc.symm))).symm⟩
theorem exact_log : ∀{a x b y c:Nat},IsN a x→IsN b y→floorLog x y=c→IsN (floorLog a b) c := fun ha hb hc=>⟨((nLogIff law_powerTotal _ _ _).mp (law_log _ _ _ _ _ ha.out hb.out ((nLogIff law_powerTotal _ _ _).mpr hc.symm))).symm⟩
theorem exact_clog : ∀{a x b y c:Nat},IsN a x→IsN b y→ceilLog x y=c→IsN (ceilLog a b) c := fun ha hb hc=>⟨((nClogIff law_powerTotal _ _ _).mp (law_clog _ _ _ _ _ ha.out hb.out ((nClogIff law_powerTotal _ _ _).mpr hc.symm))).symm⟩

theorem exact_sqrt : ∀{a x c:Nat},IsN a x→Nat.sqrt x=c→IsN (Nat.sqrt a) c := fun ha hc=>⟨((nSqrtIff _ _).mp (law_sqrt _ _ _ ha.out ((nSqrtIff _ _).mpr hc.symm))).symm⟩

theorem exact_dvd_true : ∀{a b x y:Nat},IsN a x→IsN b y→Nat.mod y x=0→Dvd a b := by
  intro a b x y ha hb h
  obtain ⟨d,e⟩ := (nDvdIff a b).mp (law_dvdTrue a b x y ha.out hb.out ((nmodIff _ _ _).mpr h.symm))
  exact ⟨d,e⟩
theorem exact_dvd_false : ∀{a b x y c:Nat},IsN a x→IsN b y→Nat.mod y x=c.succ→¬Dvd a b := by
  intro a b x y c ha hb h hd
  obtain ⟨d,e⟩:=hd
  exact law_dvdFalse a b x y c ha.out hb.out ((nmodIff _ _ _).mpr h.symm) ((nDvdIff a b).mpr ⟨d,e⟩)

theorem exact_square : ∀(a n:Nat),IsN a n→∀m:Nat,Nat.mul m m=n→Sq a := by
  intro a n h m e
  obtain ⟨r,hr⟩ := Stable.take (P:=∃r:Nat,r*r=a) (fun no=>law_square a n m h.out e (fun r h=>no ⟨r,h⟩))
  exact ⟨r,hr.symm⟩
theorem exact_not_square : ∀(a n:Nat),IsN a n→∀m k:Nat,Nat.mul m m=k→Nat.blt k n=true→Nat.ble n (Nat.add k (Nat.mul 2 m))=true→¬Sq a := by
  intro a n h m k hm hl hu hs
  obtain ⟨r,hr⟩:=hs
  exact law_notSquare a n m k h.out hm ((nltIff _ _).mpr (Nat.le_of_ble_eq_true hl)) ((nleIff _ _).mpr (Nat.le_of_ble_eq_true hu)) (fun no=>no r hr.symm)

theorem exact_powzero_zero : ∀{a:Nat},Nat.mod (Nat.pow a 0) 0=1 := fun {a}=>
  law_modZeroZero a (Nat.pow a 0) (Nat.mod (Nat.pow a 0) 0) ((nPowerIff law_powerTotal _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl)
theorem exact_powzero_one : ∀{a:Nat},Nat.mod (Nat.pow a 0) 1=0 := fun {a}=>
  law_modZeroOne a (Nat.pow a 0) (Nat.mod (Nat.pow a 0) 1) ((nPowerIff law_powerTotal _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl)
theorem exact_powzero_big : ∀{a m:Nat},Nat.mod (Nat.pow a 0) m.succ.succ=1 := fun {a m}=>
  law_modZeroBig a m (Nat.pow a 0) (Nat.mod (Nat.pow a 0) m.succ.succ) ((nPowerIff law_powerTotal _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl)
theorem exact_powone : ∀{a m:Nat},Nat.mod (Nat.pow a 1) m=Nat.mod a m := fun {a m}=>
  (nmodIff _ _ _).mp (law_modOne a m (Nat.pow a 1) (Nat.mod (Nat.pow a 1) m) ((nPowerIff law_powerTotal _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl))
#print axioms amo
#print axioms certified
#print axioms exact_succ
#print axioms exact_sub
#print axioms exact_mod
#print axioms exact_div
#print axioms exact_gcd
#print axioms exact_lcm
#print axioms exact_sqrt
#print axioms exact_log
#print axioms exact_clog
#print axioms exact_dvd_true
#print axioms exact_dvd_false
#print axioms exact_square
#print axioms exact_not_square
#print axioms exact_powzero_zero
#print axioms exact_powzero_one
#print axioms exact_powzero_big
#print axioms exact_powone
end Peanlib.NatNormReflect
