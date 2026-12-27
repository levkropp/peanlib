import Replay
import GraphHost
import TransportCF
namespace Peanlib.CloudZModCastTransport
open Peanlib.Compare Peanlib.CloudZModTransport

def zint (n:Nat) : Int→ZMod n :=
  Nat.casesOn n id (fun m a=>
    if 0≤a then ⟨a.natAbs%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩
    else ⟨(m.succ-a.natAbs%m.succ)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
abbrev SubG (n u w:Nat) := nPair (nle u n→u+w=n) (nle n u→w=0)
abbrev CastGraph (n p q r s:Nat) :=
  nPair (n=0→nPair (r=p) (s=q))
    (nle 1 n→nPair (s=0) (nPair (q=0→nRem p n r)
      (q≠0→∀ u v, nRem q n u→SubG n u v→nRem v n r)))
theorem castPos (m a:Nat) : zint m.succ (.ofNat a)=⟨a%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
  change (if 0≤Int.ofNat a then (⟨a%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin m.succ)
    else ⟨(m.succ-a%m.succ)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)=_
  exact if_pos (Int.ofNat_nonneg a)
theorem castNeg (m a:Nat) : zint m.succ (.negSucc a)=⟨(m.succ-a.succ%m.succ)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩ := by
  change (if 0≤Int.negSucc a then (⟨a.succ%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin m.succ)
    else ⟨(m.succ-a.succ%m.succ)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)=_
  exact if_neg (fun h=>by cases h)
theorem castGraph (n:Nat) (a:Int) : CastGraph n (ipos a) (ineg a) (pos n (zint n a)) (neg n (zint n a)) := by
  cases n with
  | zero =>
    intro no
    apply no
    · intro _ h
      exact h rfl rfl
    · intro h
      exact False.elim (Nat.not_lt_zero 0 ((nltIff 0 0).mp h))
  | succ m =>
    intro no
    apply no
    · intro h
      exact False.elim (Nat.noConfusion h)
    · intro _
      cases a with
      | ofNat a =>
        rw [castPos]
        intro h
        apply h rfl
        intro h'
        apply h'
        · intro _; exact (nmodIff _ _ _).mpr rfl
        · intro hn; exact False.elim (hn rfl)
      | negSucc a =>
        rw [castNeg]
        intro h
        apply h rfl
        intro h'
        apply h'
        · intro hn
          exact False.elim (Nat.noConfusion hn)
        · intro _ u v hu hv
          have eu : u=a.succ%m.succ := (nmodIff _ _ _).mp hu
          have ev : v=m.succ-u := (nsubIff _ _ _).mp hv
          have e : v=m.succ-a.succ%m.succ := ev.trans (congrArg (fun t=>m.succ-t) eu)
          exact (nmodIff _ _ _).mpr (congrArg (fun t=>t%m.succ) e.symm)
theorem castTransportGraph {m n:Nat} (h:m=n) (a:Int) :
    CastGraph n (ipos a) (ineg a) (pos n (transport h (zint m a))) (neg n (transport h (zint m a))) := by
  subst n
  cases m with
  | zero => exact castGraph 0 a
  | succ m => exact castGraph m.succ a
theorem castTransport : ∀ {m n:Nat} (h:m=n) (a:Int), transport h (zint m a)=zint n a := by
  intro m n h a
  let x:=transport h (zint m a)
  let y:=zint n a
  have cert := Replay.exportedNegative n (ipos a) (ineg a) (pos n x) (neg n x) (pos n y) (neg n y)
      (castTransportGraph h a) (castGraph n a)
  have hp : pos n x=pos n y := Decidable.byContradiction (fun no=>cert (fun e _=>no e))
  have hq : neg n x=neg n y := Decidable.byContradiction (fun no=>cert (fun _ e=>no e))
  exact coordsInject n hp hq
end Peanlib.CloudZModCastTransport
#print axioms Peanlib.CloudZModCastTransport.zint
#print axioms Peanlib.CloudZModCastTransport.castPos
#print axioms Peanlib.CloudZModCastTransport.castNeg
#print axioms Peanlib.CloudZModCastTransport.castGraph
#print axioms Peanlib.CloudZModCastTransport.castTransport
