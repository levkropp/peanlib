import Replay
import Probe
import FinTableBase
import GraphHost
namespace Peanlib.CloudGodelExact
open Peanlib.CloudGodel Peanlib.FinTableBase
set_option maxHeartbeats 16000000
abbrev FactG (n f:Nat) := NEx fun a=>NEx fun b=> NPair (Cell a b 0 1)
 (NPair (∀ j x:Nat, NLt j n→Cell a b j x→Cell a b j.succ (j.succ*x)) (Cell a b n f))
theorem appendCert : AppendLaw := by
 intro a b n y no
 exact Replay.exportedNegative (fun app _=>app a b n y no)
theorem factRealize (n:Nat) : FactG n (Nat.factorial n) := by
 intro no
 apply tableExists appendCert Nat.factorial (n+1)
 intro a an
 apply an
 intro b ht
 apply no a
 intro deny
 apply deny b
 intro reject
 apply reject
 · exact ht 0 ((nLtIff _ _).mpr (Nat.succ_pos n))
 · intro next
   apply next
   · intro j x hj hx
     have hj0:NLt j (n+1) := (nLtIff _ _).mpr (Nat.lt_trans ((nLtIff _ _).mp hj) (Nat.lt_succ_self n))
     have ex:=cellUnique hx (ht j hj0)
     rw [ex]
     exact ht j.succ ((nLtIff _ _).mpr (Nat.succ_lt_succ ((nLtIff _ _).mp hj)))
   · exact ht n ((nLtIff _ _).mpr (Nat.lt_succ_self n))
theorem maxLeftCF (a b:Nat) : a≤Nat.max a b := by
 change a≤(if a≤b then b else a)
 by_cases h:a≤b
 · exact (if_pos h).symm ▸ h
 · exact (if_neg h).symm ▸ Nat.le_refl a
theorem maxRightCF (a b:Nat) : b≤Nat.max a b := by
 change b≤(if a≤b then b else a)
 by_cases h:a≤b
 · exact (if_pos h).symm ▸ Nat.le_refl b
 · have hh:b≤a := (Nat.le_total a b).elim (fun e=>False.elim (h e)) (fun e=>e)
   exact (if_neg h).symm ▸ hh
def zeroIdx (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
theorem loopSuccCF {α:Type u} {n:Nat} (f:Fin (n+1)→α→α) (i:Nat) (hi:i+1≤n+1) (x:α) :
 Fin.foldr.loop (n+1) f (i+1) hi x=f (zeroIdx n) (Fin.foldr.loop n (fun j=>f j.succ) i (Nat.le_of_succ_le_succ hi) x) := by
 induction i generalizing x with
 | zero=>rfl
 | succ i ih=>exact ih (Nat.le_of_lt hi) (f ⟨i+1,hi⟩ x)
theorem ofFnSuccCF {α:Type u} {n:Nat} (f:Fin (n+1)→α) :
 List.ofFn f=f (zeroIdx n)::List.ofFn (fun i:Fin n=>f i.succ) :=
 loopSuccCF (fun i x=>f i::x) n (Nat.le_refl _) []
theorem mapOfFnCF {α:Type u} {β:Type v} {n:Nat} (f:Fin n→α) (g:α→β) :
 (List.ofFn f).map g=List.ofFn (fun i=>g (f i)) := by
 induction n with
 | zero=>rfl
 | succ n ih=>
   rw [ofFnSuccCF f,ofFnSuccCF (fun i:Fin (n+1)=>g (f i))]
   exact congrArg (List.cons (g (f (zeroIdx n)))) (ih (fun i=>f i.succ))
theorem finRangeMapCF {α:Type u} {n:Nat} (f:Fin n→α) :
 (List.finRange n).map f=List.ofFn f := mapOfFnCF (fun i=>i) f
theorem maxOfFn {m:Nat} (a:Fin m→Nat) (i:Fin m) : a i≤(List.ofFn a).foldr Nat.max 0 := by
 induction m with
 | zero=>exact False.elim (Nat.not_lt_zero _ i.isLt)
 | succ m ih=>
   rw [ofFnSuccCF]
   cases i with
   | mk j hj=>
     cases j with
     | zero=>exact maxLeftCF _ _
     | succ j=>
       let k:Fin m:=⟨j,Nat.lt_of_succ_lt_succ hj⟩
       exact Nat.le_trans (ih (fun j=>a j.succ) k) (maxRightCF _ _)
theorem dataTop {m:Nat} (a:Fin m→Nat) (i:Fin m) : a i≤Nat.max m (((List.finRange m).map a).foldr Nat.max 0) := by
 rw [finRangeMapCF]
 exact Nat.le_trans (maxOfFn a i) (maxRightCF _ _)
theorem coprimeForward {m:Nat} (a:Fin m→Nat) (i j:Fin m) (h:i.val<j.val) : Nat.Coprime (coprimesCF a i) (coprimesCF a j) := by
 let t:=Nat.max m (((List.finRange m).map a).foldr Nat.max 0)
 let f:=Nat.factorial (t+1)
 apply (Peanlib.Compare.nCoprimeIff _ _).mp
 intro d ha hb
 have bound:NLe m t := (nLeIff _ _).mpr (maxLeftCF _ _)
 let fact:=factRealize (t+1)
 exact Decidable.byContradiction (fun no=>Replay.exportedNegative (fun _ rest=>rest (fun law _=>no (law m t f i.val j.val bound fact ((nLtIff _ _).mpr h) ((nLtIff _ _).mpr j.isLt) d ha hb))))
theorem exactPairwise (a:Fin m→Nat) : ∀ ⦃i j:Fin m⦄,i≠j→Nat.Coprime (coprimesCF a i) (coprimesCF a j) := by
 intro i j hn
 have hne:i.val≠j.val := fun he=>hn (Fin.ext he)
 rcases Nat.le_total i.val j.val with h|h
 · exact coprimeForward a i j (Nat.lt_of_le_of_ne h hne)
 · have hp:=coprimeForward a j i (Nat.lt_of_le_of_ne h (fun e=>hne e.symm))
   apply (Peanlib.Compare.nCoprimeIff _ _).mp
   intro d hi hj
   exact (Peanlib.Compare.nCoprimeIff _ _).mpr hp d hj hi
theorem exactBound {m:Nat} (a:Fin m→Nat) (i:Fin m) : a i<coprimesCF a i := by
 let t:=Nat.max m (((List.finRange m).map a).foldr Nat.max 0)
 let f:=Nat.factorial (t+1)
 apply (nLtIff _ _).mp
 intro deny
 exact Replay.exportedNegative (fun _ rest=>rest (fun _ law=>law t f i.val (a i) ((nLeIff _ _).mpr (dataTop a i)) (factRealize (t+1)) deny))
#print axioms appendCert
#print axioms factRealize
#print axioms maxLeftCF
#print axioms maxRightCF
#print axioms ofFnSuccCF
#print axioms maxOfFn
#print axioms exactPairwise
#print axioms exactBound
end Peanlib.CloudGodelExact
