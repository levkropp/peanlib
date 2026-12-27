import CopSemanticBase
import Mathlib.Data.Fintype.Basic
namespace Peanlib.CopSemanticAll
open Peanlib.CopSemanticBase Peanlib.CopListExact Peanlib.ScopeListSum
open Finset
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev RawML := ∀ {m:Multiset Nat}{k:Nat},Nat.Coprime m.prod k↔∀ n∈m,Nat.Coprime n k
abbrev RawMR := ∀ {k:Nat}{m:Multiset Nat},Nat.Coprime k m.prod↔∀ n∈m,Nat.Coprime k n
abbrev RawFL := ∀ {ι:Type u}{t:Finset ι}{s:ι→Nat}{x:Nat},Nat.Coprime (∏ i∈t,s i) x↔∀ i∈t,Nat.Coprime (s i) x
abbrev RawFR := ∀ {ι:Type u}{x:Nat}{t:Finset ι}{s:ι→Nat},Nat.Coprime x (∏ i∈t,s i)↔∀ i∈t,Nat.Coprime x (s i)
abbrev RawTL := ∀ {ι:Type u}[Fintype ι]{s:ι→Nat}{x:Nat},Nat.Coprime (∏ i,s i) x↔∀ i,Nat.Coprime (s i) x
abbrev RawTR := ∀ {ι:Type u}[Fintype ι]{x:Nat}{s:ι→Nat},Nat.Coprime x (∏ i,s i)↔∀ i,Nat.Coprime x (s i)

theorem prodNat_eq (l:List Nat):prodNat l=l.prod := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (a*·) ih

theorem listToMultiset (h:ListLaw):RawML := by
  intro m k
  induction m using Quotient.inductionOn with
  | h l=>
    change Nat.Coprime ((l:Multiset Nat).prod) k↔∀ n∈(l:Multiset Nat),Nat.Coprime n k
    simpa only [prodNat_eq,Multiset.prod_coe,Multiset.mem_coe] using h l k

theorem multisetToList (h:RawML):ListLaw := by
  intro l k
  rw [prodNat_eq]
  simpa only [Multiset.prod_coe,Multiset.mem_coe] using (h (m:=(l:Multiset Nat)) (k:=k))

theorem multisetLeftToRight (h:RawML):RawMR := by
  intro k m;constructor
  · intro cop x hx
    exact flipCop ((h (m:=m) (k:=k)).mp (flipCop cop) x hx)
  · intro all
    exact flipCop ((h (m:=m) (k:=k)).mpr (fun x hx=>flipCop (all x hx)))

theorem multisetRightToLeft (h:RawMR):RawML := by
  intro m k;constructor
  · intro cop x hx
    exact flipCop ((h (m:=m) (k:=k)).mp (flipCop cop) x hx)
  · intro all
    exact flipCop ((h (m:=m) (k:=k)).mpr (fun x hx=>flipCop (all x hx)))

theorem multisetToFinset (h:RawML):RawFL.{u} := by
  intro ι t s x
  rw [Finset.prod_eq_multiset_prod]
  constructor
  · intro cp i hi
    exact (h (m:=t.val.map s) (k:=x)).mp cp (s i) (Multiset.mem_map_of_mem s (Finset.mem_def.mp hi))
  · intro all
    apply (h (m:=t.val.map s) (k:=x)).mpr
    intro y hy
    obtain ⟨i,hi,e⟩:=Multiset.mem_map.mp hy
    exact e ▸ all i (Finset.mem_def.mpr hi)

theorem finsetToFintype (h:RawFL.{u}):RawTL.{u} := by
  intro ι inst s x
  simpa using (h (t:=(Finset.univ:Finset ι)) (s:=s) (x:=x))

theorem finsetLeftToRight (h:RawFL.{u}):RawFR.{u} := by
  intro ι x t s;constructor
  · intro cp i hi;exact flipCop ((h (t:=t) (s:=s) (x:=x)).mp (flipCop cp) i hi)
  · intro all;exact flipCop ((h (t:=t) (s:=s) (x:=x)).mpr (fun i hi=>flipCop (all i hi)))

theorem finsetRightToLeft (h:RawFR.{u}):RawFL.{u} := by
  intro ι t s x;constructor
  · intro cp i hi;exact flipCop ((h (t:=t) (s:=s) (x:=x)).mp (flipCop cp) i hi)
  · intro all;exact flipCop ((h (t:=t) (s:=s) (x:=x)).mpr (fun i hi=>flipCop (all i hi)))

theorem fintypeLeftToRight (h:RawTL.{u}):RawTR.{u} := by
  intro ι inst x s;constructor
  · intro cp i;exact flipCop ((h (s:=s) (x:=x)).mp (flipCop cp) i)
  · intro all;exact flipCop ((h (s:=s) (x:=x)).mpr (fun i=>flipCop (all i)))

theorem fintypeRightToLeft (h:RawTR.{u}):RawTL.{u} := by
  intro ι inst s x;constructor
  · intro cp i;exact flipCop ((h (s:=s) (x:=x)).mp (flipCop cp) i)
  · intro all;exact flipCop ((h (s:=s) (x:=x)).mpr (fun i=>flipCop (all i)))

-- The source universe is preserved. Each arbitrary list occurrence has
-- its own index in ULift (Fin length), including repeated values.
theorem fintypeToList (raw:RawTL.{u}):ListLaw := by
  intro l k
  let f:ULift.{u} (Fin l.length)→Nat := fun i=>l[i.down.val]'i.down.isLt
  let equiv:Fin l.length ≃ ULift.{u} (Fin l.length) := Equiv.ulift.symm
  have eqprod:(∏ i:ULift.{u} (Fin l.length),f i)=prodNat l:=by
    have e := Fintype.prod_equiv equiv (fun i:Fin l.length=>l[i.val]'i.isLt) f (fun i=>rfl)
    exact e.symm.trans (Fin.prod_univ_getElem l)
  have eqall:(∀ i:ULift.{u} (Fin l.length),Nat.Coprime (f i) k) ↔ ∀ x∈l,Nat.Coprime x k:=by
    constructor
    · intro h x hx
      obtain ⟨i,hi,e⟩:=List.mem_iff_getElem.mp hx
      exact e ▸ h (ULift.up ⟨i,hi⟩)
    · intro h i
      exact h _ (List.mem_iff_getElem.mpr ⟨i.down.val,i.down.isLt,rfl⟩)
  exact ((show Nat.Coprime (prodNat l) k↔∀ i:ULift.{u} (Fin l.length),Nat.Coprime (f i) k from eqprod ▸ raw (s:=f) (x:=k))).trans eqall

theorem rawMLToCoded : RawML→Coded := fun h=>listToLaw (multisetToList h)
theorem codedToRawML : Coded→RawML := fun h=>listToMultiset (lawToList h)
theorem eqML : RawML↔Coded := ⟨rawMLToCoded,codedToRawML⟩

theorem rawMRToCoded : RawMR→Coded := fun h=>rawMLToCoded (multisetRightToLeft h)
theorem codedToRawMR : Coded→RawMR := fun h=>multisetLeftToRight (codedToRawML h)
theorem eqMR : RawMR↔Coded := ⟨rawMRToCoded,codedToRawMR⟩

theorem rawFLToCoded : RawFL.{u}→Coded := fun h=>listToLaw (fintypeToList (finsetToFintype h))
theorem codedToRawFL : Coded→RawFL.{u} := fun h=>multisetToFinset (codedToRawML h)
theorem eqFL : RawFL.{u}↔Coded := ⟨rawFLToCoded,codedToRawFL⟩

theorem rawFRToCoded : RawFR.{u}→Coded := fun h=>rawFLToCoded (finsetRightToLeft h)
theorem codedToRawFR : Coded→RawFR.{u} := fun h=>finsetLeftToRight (codedToRawFL h)
theorem eqFR : RawFR.{u}↔Coded := ⟨rawFRToCoded,codedToRawFR⟩

theorem rawTLToCoded : RawTL.{u}→Coded := fun h=>listToLaw (fintypeToList h)
theorem codedToRawTL : Coded→RawTL.{u} := fun h=>finsetToFintype (codedToRawFL h)
theorem eqTL : RawTL.{u}↔Coded := ⟨rawTLToCoded,codedToRawTL⟩

theorem rawTRToCoded : RawTR.{u}→Coded := fun h=>rawTLToCoded (fintypeRightToLeft h)
theorem codedToRawTR : Coded→RawTR.{u} := fun h=>fintypeLeftToRight (codedToRawTL h)
theorem eqTR : RawTR.{u}↔Coded := ⟨rawTRToCoded,codedToRawTR⟩

end Peanlib.CopSemanticAll
