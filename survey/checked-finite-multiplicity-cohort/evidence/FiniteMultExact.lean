import NormBase
import FMultReplay
import Mathlib.RingTheory.Multiplicity
import Lean.Util.CollectAxioms
namespace Peanlib.FiniteMultExact
open Peanlib.Compare Peanlib.PadicNormExact Peanlib.RatValuation
abbrev FGraph (a b:Nat) := nEx fun n=>nEx fun x=>nPair (Pow a (n+1) x) (¬nDvd x b)
abbrev Target (a b:Nat) := nPair (a≠1) (nle 1 b)
abbrev ClassLaw := ∀ a b,nPair (FGraph a b→Target a b) (Target a b→FGraph a b)
abbrev BoundLaw := ∀ a b x,a≠1→nle 1 b→Pow a (b+1) x→¬nDvd x b
abbrev Bundle := nPair ClassLaw BoundLaw
open Lean Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let some (.thmInfo raw) := env.find? `FMultReplay.exportedNegative | throwError "actual PA finite multiplicity missing"
 let ty:=mkConst `Peanlib.FiniteMultExact.Bundle
 let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "actual PA finite multiplicity full formula mismatch"
 addDecl (.thmDecl {name:=`Peanlib.FiniteMultExact.certified,levelParams:=[],type:=ty,value:=mkConst `FMultReplay.exportedNegative})
abbrev NFin (a b:Nat) : Prop := ∃ n:Nat,¬Nat.pow a (n+1)∣b
abbrev IFin (a b:Int) : Prop := ∃ n:Nat,¬Int.pow a (n+1)∣b
theorem nGraph (a b:Nat) (h:NFin a b) : FGraph a b := by
 intro deny;obtain ⟨n,hd⟩:=h
 apply deny n;intro no;apply no (Nat.pow a (n+1));intro f
 exact f (powGraph a (n+1)) (fun dvd=>hd ((nDvdIff _ _).mp dvd))
theorem nClass : ∀ {a b:Nat},NFin a b↔a≠1 ∧ 0<b := by
 intro a b;constructor
 · intro h
   let : Decidable (a≠1 ∧ 0<b) := @instDecidableAnd _ _ (@instDecidableNot _ (Nat.decEq a 1)) (Nat.decLt 0 b)
   apply Decidable.byContradiction;intro bad
   apply certified;intro law _
   exact law a b (fun f _=>f (nGraph a b h) (fun ha hb=>bad ⟨ha,(nltIff _ _).mp hb⟩))
 · intro h
   refine ⟨b,?_⟩;intro hd
   apply certified;intro _ bound
   exact bound a b _ h.1 ((nltIff _ _).mpr h.2) (powGraph a (b+1)) ((nDvdIff _ _).mpr hd)
theorem absPow (a:Int) (n:Nat) : (Int.pow a n).natAbs=Nat.pow a.natAbs n := by
 cases a with
 | ofNat a=>rfl
 | negSucc a=>
   change (if n%2=0 then Int.ofNat (Nat.pow (a+1) n) else Int.neg (Int.ofNat (Nat.pow (a+1) n))).natAbs=Nat.pow (a+1) n
   by_cases h:n%2=0
   · rw [if_pos h];rfl
   · rw [if_neg h];exact absNegOfNat _
theorem dvdMagnitude (a b:Int) : a∣b↔a.natAbs∣b.natAbs := by
 constructor
 · intro h;obtain ⟨w,e⟩:=h
   exact ⟨w.natAbs,(congrArg Int.natAbs e).trans (absMul a w)⟩
 · intro h
   cases a with
   | ofNat a=>exact (dvdAbs a b).mpr h
   | negSucc a=>
     obtain ⟨w,e⟩:=h
     cases b with
     | ofNat b=>
       refine ⟨Int.negOfNat w,?_⟩
       cases w with
       | zero=>
         change b=(a+1)*0 at e
         rw [Nat.mul_zero] at e
         rw [e]; rfl
       | succ w=>
         change Int.ofNat b=Int.ofNat ((a+1)*(w+1))
         exact congrArg Int.ofNat e
     | negSucc b=>
       refine ⟨Int.ofNat w,?_⟩
       cases w with
       | zero=>
         change b+1=(a+1)*0 at e
         rw [Nat.mul_zero] at e
         exact False.elim (Nat.noConfusion e)
       | succ w=>
         change Int.negSucc b=Int.negOfNat ((a+1)*(w+1))
         change b+1=(a+1)*(w+1) at e
         rw [←e];rfl
theorem powDvdMag (a b:Int) (n:Nat) : Int.pow a n∣b↔Nat.pow a.natAbs n∣b.natAbs :=
 (dvdMagnitude (Int.pow a n) b).trans (Eq.mp (congrArg (fun z=>((Int.pow a n).natAbs∣b.natAbs)↔z∣b.natAbs) (absPow a n)) Iff.rfl)
theorem iToN (a b:Int) : IFin a b↔NFin a.natAbs b.natAbs := by
 constructor
 · intro h;obtain ⟨n,h⟩:=h
   exact ⟨n,fun d=>h ((powDvdMag a b (n+1)).mpr d)⟩
 · intro h;obtain ⟨n,h⟩:=h
   exact ⟨n,fun d=>h ((powDvdMag a b (n+1)).mp d)⟩
theorem posAbs (b:Int) : 0<b.natAbs↔b≠0 := by
 constructor
 · intro h e; exact Nat.not_lt_zero _ (e ▸ h)
 · intro h;exact Nat.pos_of_ne_zero (absNonzero h)
theorem iClass : ∀ {a b:Int},IFin a b↔a.natAbs≠1 ∧ b≠0 := by
 intro a b
 exact (iToN a b).trans ((nClass (a:=a.natAbs) (b:=b.natAbs)).trans ⟨fun h=>⟨h.1,(posAbs b).mp h.2⟩,fun h=>⟨h.1,(posAbs b).mpr h.2⟩⟩)
theorem iAbs : ∀ {a b:Int},IFin a b↔NFin a.natAbs b.natAbs := by
 intro a b
 have h : a.natAbs≠1 ∧ b≠0 ↔ a.natAbs≠1 ∧ 0<b.natAbs := ⟨fun h=>⟨h.1,(posAbs b).mpr h.2⟩,fun h=>⟨h.1,(posAbs b).mp h.2⟩⟩
 exact (iClass (a:=a) (b:=b)).trans (h.trans (nClass (a:=a.natAbs) (b:=b.natAbs)).symm)
theorem primeInt : ∀ {p:Nat} [_hp:Fact (PadicNormExact.Prime p)] {a:Int},IFin (Int.ofNat p) a↔a≠0 := by
 intro p hp a
 exact (iClass (a:=Int.ofNat p) (b:=a)).trans ⟨fun h=>h.2,fun h=>⟨fun e=>Nat.lt_irrefl _ (e ▸ primeLower p hp.out),h⟩⟩
#print axioms certified
#print axioms nGraph
#print axioms nClass
#print axioms absPow
#print axioms dvdMagnitude
#print axioms powDvdMag
#print axioms iToN
#print axioms iClass
#print axioms iAbs
#print axioms primeInt
end Peanlib.FiniteMultExact
