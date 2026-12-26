import CountExact
import ListBagInterExact
import SortedExact
import BagCertReplay
import ListBagClean
import Mathlib.Data.PNat.Factors
import Lean.Elab.Command
namespace Peanlib.PNatGcdFactors
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.PNatFactorsView Peanlib.PNatFactorFactory Peanlib.PNatFactorCountView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

theorem gcdPositive (a b:PNat) : 0<Nat.gcd a.val b.val := by
  apply Nat.zero_lt_of_ne_zero
  intro h
  have hd := (gcdGreatest a.val b.val).1
  obtain ⟨k,eq⟩ := hd
  rw [h,Nat.zero_mul] at eq
  exact (Nat.ne_of_gt a.property) eq

def pGcd (m n : PNat) : PNat := ⟨Nat.gcd m.val n.val, gcdPositive m n⟩
@[instance_reducible] def cleanBEq : BEq CleanPrimes := ⟨fun x y => decide (x=y)⟩
def cleanBag (l r : List CleanPrimes) : List CleanPrimes := @Peanlib.ListBagClean.bagCF CleanPrimes cleanBEq l r

abbrev GcdType := ∀ m n : PNat, (factorPrimeList (pGcd m n):Multiset CleanPrimes) =
  (cleanBag (factorPrimeList m) (factorPrimeList n):Multiset CleanPrimes)

local instance : BEq CleanPrimes := cleanBEq
local instance : LawfulBEq CleanPrimes where
  rfl := by intro a; exact decide_eq_true (rfl : a=a)
  eq_of_beq := by intro a b h; exact of_decide_eq_true h

abbrev Cert := Peanlib.ListCountErase.Cert
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo h) := env.find? `BagCertReplay.exportedNegative | throwError "missing bag cert"
  let ty := mkConst `Peanlib.PNatGcdFactors.Cert
  let .ok true := Kernel.isDefEq env {} h.type ty | throwError "bag PA certificate type mismatch"
  addDecl (.thmDecl {name := `Peanlib.PNatGcdFactors.bagCert,levelParams := [],type:=ty,value:=mkConst `BagCertReplay.exportedNegative})

open Lean Elab Command in
run_cmd liftTermElabM do
  let t ← Elab.Term.elabType (← `(∀ (n : Nat) {i j : Fin (cleanPrimeFactorsList n).length}, i.val≤j.val→(cleanPrimeFactorsList n).get i≤(cleanPrimeFactorsList n).get j))
  let t ← instantiateMVars t
  addDecl (.thmDecl {name:=`Peanlib.PNatGcdFactors.sortedUnified,levelParams:=[],type:=t,value:=mkConst `SortedPA.ScopeListSum.digits_exact_sorted})

theorem getFromMem {α : Type} {l : List α} {a : α} (h : a∈l) : ∃ i : Fin l.length, l.get i=a := by
  induction h with
  | head l => exact ⟨⟨0,Nat.zero_lt_succ _⟩,rfl⟩
  | tail b h ih =>
    obtain ⟨i,e⟩:=ih
    exact ⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,e⟩

theorem pairwiseOfIndex : ∀ l : List Nat, (∀ i j : Fin l.length,i.val≤j.val→l.get i≤l.get j) → l.Pairwise (·≤·) := by
  intro l; induction l with
  | nil => intro _; exact .nil
  | cons a l ih =>
    intro ordered
    apply List.Pairwise.cons
    · intro b hb
      obtain ⟨j,e⟩:=getFromMem hb
      have h := ordered ⟨0,Nat.zero_lt_succ _⟩ ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩ (Nat.zero_le _)
      change a≤l.get j at h
      exact e ▸ h
    · apply ih
      intro i j h
      exact ordered ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩ (Nat.succ_le_succ h)

theorem fromNatValues : ∀ l : List Nat, ∀ h : ∀ p : Nat,p∈l→factorPrime p, (fromNat l h).map Subtype.val=l
  | [],_ => rfl
  | a::l,h => congrArg (List.cons a) (fromNatValues l (fun p hp=>h p (.tail a hp)))

theorem memMap {α β : Type} (f : α→β) {l : List α} {a : α} (h : a∈l) : f a∈l.map f := by
  induction h with
  | head => exact .head _
  | tail b _ ih => exact .tail (f b) ih

abbrev Rel (a b : CleanPrimes) := a.val≤b.val

theorem mapSorted (l : List CleanPrimes) (h : (l.map Subtype.val).Pairwise (·≤·)) : l.Pairwise Rel := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    cases h with
    | cons hh ht => exact .cons (fun b hb=>hh b.val (memMap Subtype.val hb)) (ih ht)

theorem sortedFactors (n : PNat) : (factorPrimeList n).Pairwise Rel := by
  apply mapSorted
  unfold factorPrimeList
  rw [fromNatValues]
  exact pairwiseOfIndex _ (fun i j h=>sortedUnified n.val h)

theorem sublistMem {α : Type} {l r : List α} (h:l.Sublist r) {a:α} (ha:a∈l) : a∈r := by
  induction h with
  | slnil=>cases ha
  | cons b h ih=>exact .tail b (ih ha)
  | cons_cons b h ih=>cases ha with
    | head=>exact .head _
    | tail _ ha=>exact .tail b (ih ha)

theorem sublistSorted {l r : List CleanPrimes} (h:l.Sublist r) (s:r.Pairwise Rel) : l.Pairwise Rel := by
  induction h with
  | slnil=>exact .nil
  | cons b h ih=>cases s with | cons _ st=>exact ih st
  | cons_cons b h ih=>cases s with | cons sh st=>exact .cons (fun a ha=>sh a (sublistMem h ha)) (ih st)

theorem headLe {a b : CleanPrimes} {l : List CleanPrimes} (s : (a::l).Pairwise Rel) (h : b∈a::l) : a.val≤b.val := by
  cases h with
  | head => exact Nat.le_refl _
  | tail _ h => cases s with | cons sh _=>exact sh b h

theorem addLeftCancel (a x y : Nat) : a+x=a+y→x=y := by
  induction a with
  | zero => intro h; rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih => intro h; rw [Nat.succ_add,Nat.succ_add] at h; exact ih (Nat.succ.inj h)

theorem sortedCountsUnique (l r : List CleanPrimes) (hl:l.Pairwise Rel) (hr:r.Pairwise Rel)
    (h : ∀ p : CleanPrimes, l.count p=r.count p) : l=r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil=>rfl
    | cons b r =>
      have k := Peanlib.ListNodupCount.lower (Peanlib.ListCountErase.listCert bagCert) b (b::r) (.head _)
      exact False.elim (Nat.not_succ_le_zero _ ((h b).symm ▸ k))
  | cons a l ih =>
    cases r with
    | nil =>
      have k := Peanlib.ListNodupCount.lower (Peanlib.ListCountErase.listCert bagCert) a (a::l) (.head _)
      exact False.elim (Nat.not_succ_le_zero _ ((h a) ▸ k))
    | cons b r =>
      have pa := Peanlib.ListNodupCount.lower (Peanlib.ListCountErase.listCert bagCert) a (a::l) (.head _)
      have pb := Peanlib.ListNodupCount.lower (Peanlib.ListCountErase.listCert bagCert) b (b::r) (.head _)
      have ma : a∈b::r := Peanlib.ListBagInterExact.countPositiveMem bagCert a _ ((h a) ▸ pa)
      have mb : b∈a::l := Peanlib.ListBagInterExact.countPositiveMem bagCert b _ ((h b).symm ▸ pb)
      have eq : a=b := Subtype.eq (Nat.le_antisymm (headLe hl mb) (headLe hr ma))
      subst b
      cases hl with | cons _ hlt =>
        cases hr with | cons _ hrt =>
          apply congrArg (List.cons a)
          apply ih r hlt hrt
          intro p
          have z := h p
          rw [Peanlib.ListNodupCount.countStep,Peanlib.ListNodupCount.countStep] at z
          exact addLeftCancel _ _ _ z

theorem countSym (p : CleanPrimes) (l : List CleanPrimes) (k : Nat) :
    List.countP.go (fun q=>decide (q=p)) l k=List.countP.go (fun q=>decide (p=q)) l k := by
  induction l generalizing k with
  | nil=>rfl
  | cons q l ih =>
    change (bif decide (q=p) then List.countP.go (fun q=>decide (q=p)) l (k+1) else List.countP.go (fun q=>decide (q=p)) l k)=
      (bif decide (p=q) then List.countP.go (fun q=>decide (p=q)) l (k+1) else List.countP.go (fun q=>decide (p=q)) l k)
    by_cases e:p=q
    · rw [decide_eq_true e,decide_eq_true e.symm]; exact ih _
    · rw [decide_eq_false e,decide_eq_false (fun h=>e h.symm)]; exact ih _

theorem primeCountAsScalar (n : PNat) (p : CleanPrimes) :
    (factorPrimeList n).count p=FactorDvdPA.ValuationView.scalarFactor n.val p.val := by
  calc
    _ = primeCount p (factorPrimeList n) := countSym p _ 0
    _ = (cleanPrimeFactorsList n.val).count p.val := Peanlib.PNatFactorCountExact.primeCountEq p _ _
    _ = FactorDvdPA.FactorizationView.scalarFactor n.val p.val := Peanlib.PNatFactorCountExact.countUnified
    _ = _ := FactorDvdPA.FactorizationView.scalarFactorEq _ _

abbrev G (a b g : Nat) := NPair (DvdGraphPA g a) (NPair (DvdGraphPA g b) (∀ d,DvdGraphPA d a→DvdGraphPA d b→DvdGraphPA d g))
abbrev F := FactorDvdPA.ValuationView.nScalarFactor
abbrev GcdLaw := ∀ a b g p x y z : Nat, a≠0→b≠0→g≠0→PrimePA p→G a b g→F a p x→F b p y→F g p z→
    NPair (NLe z x) (NPair (NLe z y) (∀ t : Nat,NLe t x→NLe t y→NLe t z))

theorem factorCountGraph (n : PNat) (p : CleanPrimes) : F n.val p.val ((factorPrimeList n).count p) :=
  (FactorDvdPA.ValuationView.nScalarFactorIff FactorDvdPA.Checked.power_total.exportedNegative n.val p.val _).mpr (primeCountAsScalar n p)

theorem gcdCount (law : GcdLaw) (m n : PNat) (p : CleanPrimes) :
    (factorPrimeList (pGcd m n)).count p=Nat.min ((factorPrimeList m).count p) ((factorPrimeList n).count p) := by
  apply Decidable.byContradiction; intro deny
  apply law m.val n.val (pGcd m n).val p.val _ _ _ (Nat.ne_of_gt m.property) (Nat.ne_of_gt n.property)
    (Nat.ne_of_gt (pGcd m n).property) (primePAFromValue p.val p.property)
    ((FactorDvdPA.Compare.nGcdIff _ _ _).mpr rfl)
    (factorCountGraph m p) (factorCountGraph n p) (factorCountGraph (pGcd m n) p)
  intro left rest; apply rest; intro right glb
  exact deny (Nat.le_antisymm
    (Peanlib.ListBagInterExact.leMin ((nLeIff _ _).mp left) ((nLeIff _ _).mp right))
    ((nLeIff _ _).mp (glb _ ((nLeIff _ _).mpr (Peanlib.ListBagInterExact.minLELeft _ _)) ((nLeIff _ _).mpr (Peanlib.ListBagInterExact.minLERight _ _)))))

theorem exactFrom (law : GcdLaw) : GcdType := by
  intro m n
  apply congrArg (fun l : List CleanPrimes => (l:Multiset CleanPrimes))
  apply sortedCountsUnique
  · exact sortedFactors (pGcd m n)
  · exact sublistSorted (Peanlib.ListBagInterExact.bagSublist bagCert _ _) (sortedFactors m)
  · intro p
    exact (gcdCount law m n p).trans (Peanlib.ListBagInterExact.bagCount bagCert p _ _).symm

end Peanlib.PNatGcdFactors
#print axioms Peanlib.PNatGcdFactors.bagCert
#print axioms Peanlib.PNatGcdFactors.sortedUnified
#print axioms Peanlib.PNatGcdFactors.gcdCount
#print axioms Peanlib.PNatGcdFactors.exactFrom

#print axioms Peanlib.PNatGcdFactors.GcdType
#print axioms Peanlib.PNatGcdFactors.getFromMem
#print axioms Peanlib.PNatGcdFactors.pairwiseOfIndex
#print axioms Peanlib.PNatGcdFactors.fromNatValues
#print axioms Peanlib.PNatGcdFactors.memMap
#print axioms Peanlib.PNatGcdFactors.mapSorted
#print axioms Peanlib.PNatGcdFactors.sortedFactors
#print axioms Peanlib.PNatGcdFactors.sublistMem
#print axioms Peanlib.PNatGcdFactors.sublistSorted
#print axioms Peanlib.PNatGcdFactors.headLe
#print axioms Peanlib.PNatGcdFactors.sortedCountsUnique
#print axioms Peanlib.PNatGcdFactors.cleanBEq
#print axioms Peanlib.PNatGcdFactors.cleanBag
#print axioms Peanlib.PNatGcdFactors.countSym
#print axioms Peanlib.PNatGcdFactors.primeCountAsScalar
#print axioms Peanlib.PNatGcdFactors.factorCountGraph
#print axioms Peanlib.ListBagInterExact.bagSublist
#print axioms Peanlib.ListBagInterExact.bagCount
