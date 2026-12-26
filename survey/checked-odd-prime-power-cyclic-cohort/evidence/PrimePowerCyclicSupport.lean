import PrimitiveRootSupport
import CyclicFixedExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
namespace Peanlib.PrimePowerCyclicSupport
open Peanlib.PrimitiveRootSupport Peanlib.LucasSupport Peanlib.CyclicSupport Peanlib.CyclicFixedExact Peanlib.ZModInt Peanlib.ZModBridge Peanlib.ENatPow Peanlib.Compare Peanlib.SignedBits
abbrev ReachBound (m g x:Nat) : Prop := PrimitiveRootSupport.NEx fun k=>PrimitiveRootSupport.NEx fun z=>nPair (nle k.succ m) (nPair (PowG g k z) (M m z x))
abbrev ModCyc (m:Nat) := PrimitiveRootSupport.NEx fun g=>PrimitiveRootSupport.NEx fun h=>nPair (U m g h) (∀ x y:Nat,U m x y→ReachBound m g x)
abbrev PowerCycCert := ∀ N t m:Nat,NPr N.succ→nle 3 N.succ→PowG N.succ t m→ModCyc m
def ReachCheck (m g x y:Nat) := (x*y)%m=1%m→∃ k:Nat,k<m∧Nat.pow g k%m=x%m
def PairCheck (m g h:Nat) := (g*h)%m=1%m∧∀ x:Nat,x<m→∀ y:Nat,y<m→ReachCheck m g x y
def decReachCheck (m g x y:Nat) : Decidable (ReachCheck m g x y) := by
  unfold ReachCheck
  letI := boundedExDec (fun k=>Nat.pow g k%m=x%m) (fun _=>inferInstance) m
  exact inferInstance
def decPairCheck (m g h:Nat) : Decidable (PairCheck m g h) := by
  unfold PairCheck
  letI := allBoundDec (fun x=>∀ y:Nat,y<m→ReachCheck m g x y) (fun x=>allBoundDec (ReachCheck m g x) (decReachCheck m g x) m) m
  exact inferInstance
theorem realizeReach (m g x y:Nat) (hx:x<m) (hy:y<m) (graph:∀ x y:Nat,U m x y→ReachBound m g x) : ReachCheck m g x y := by
  intro product
  cases boundedExDec (fun k=>Nat.pow g k%m=x%m) (fun _=>inferInstance) m with
  | isTrue yes => exact yes
  | isFalse no =>
    exfalso
    apply graph x y ((UIff _ _ _).mpr ⟨hx,hy,product⟩)
    intro k hk
    apply hk
    intro z hz
    apply hz
    intro kBound rest
    apply rest
    intro hp hm
    have e := (powGraph _ _ _).mp hp
    exact no ⟨k,(nltIff _ _).mp kBound,(congrArg (·%m) e.symm).trans ((nModEqIff _ _ _).mp hm)⟩
theorem realizeCyc (m:Nat) (H:ModCyc m) : ∃ g:Nat,g<m∧∃ h:Nat,h<m∧PairCheck m g h := by
  let d := boundedExDec (fun g=>∃ h:Nat,h<m∧PairCheck m g h) (fun g=>boundedExDec (PairCheck m g) (decPairCheck m g) m) m
  cases d with
  | isTrue yes => exact yes
  | isFalse no =>
    exfalso
    apply H
    intro g hg
    apply hg
    intro h hh
    apply hh
    intro hu graph
    have props := (UIff _ _ _).mp hu
    refine no ⟨g,props.1,h,props.2.1,props.2.2,?_⟩
    intro x hx y hy
    exact realizeReach m g x y hx hy graph
theorem nativeCyc (m:Nat) (H:ModCyc m.succ) : cleanCyclic m.succ := by
  obtain ⟨g,hg,h,hh,hprod,reach⟩:=realizeCyc m.succ H
  let a : Fin m.succ := ⟨g,hg⟩
  let b : Fin m.succ := ⟨h,hh⟩
  let gen : zunits m.succ := ⟨a,b,finEqCF _ _ hprod,finEqCF _ _ ((congrArg (·%m.succ) (Nat.mul_comm h g)).trans hprod)⟩
  refine @IsCyclic.mk (zunits m.succ) (cleanUnitPow m.succ) ⟨gen,?_⟩
  intro u
  obtain ⟨k,hk,eq⟩:=reach u.val.val u.val.isLt u.inv.val u.inv.isLt (congrArg Fin.val u.val_inv)
  refine ⟨Int.ofNat k,unitExt (finEqCF _ _ ?_)⟩
  exact (PrimitiveRootSupport.natPowVal m k gen).trans (eq.trans (smallModPACF splitCert _ _ u.val.isLt))
theorem powPosCF (p n:Nat) (h:0<p) : 0<Nat.pow p n := by
  induction n with
  | zero => exact Nat.succ_pos 0
  | succ n ih => exact Nat.mul_pos ih h
theorem threeLE (p:Nat) (hp:znatPrime p) (h2:p≠2) : 3≤p := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ (znatPrimeLowerCF _ hp))
  | succ p => cases p with
    | zero => exact False.elim (Nat.ne_of_lt (znatPrimeLowerCF _ hp) rfl)
    | succ p => cases p with
      | zero => exact False.elim (h2 rfl)
      | succ p => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))
theorem oddPowCyclic (F:PowerCycCert) (p:Nat) (hp:znatPrime p) (h2:p≠2) (n:Nat) : cleanCyclic (Nat.pow p n) := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ (znatPrimeLowerCF _ hp))
  | succ N =>
    have H := F N n (Nat.pow N.succ n) (prToGraph _ hp) ((nleIff _ _).mpr (threeLE _ hp h2)) (powReal _ _)
    cases E:Nat.pow N.succ n with
    | zero => exact False.elim (Nat.ne_of_gt (powPosCF N.succ n (Nat.succ_pos N)) E)
    | succ m => exact nativeCyc m (Eq.mp (congrArg ModCyc E) H)
end Peanlib.PrimePowerCyclicSupport
#print axioms Peanlib.PrimePowerCyclicSupport.realizeReach
#print axioms Peanlib.PrimePowerCyclicSupport.realizeCyc
#print axioms Peanlib.PrimePowerCyclicSupport.nativeCyc
#print axioms Peanlib.PrimePowerCyclicSupport.oddPowCyclic
