import FinTableBase
import Mathlib.Data.Nat.Find
namespace Peanlib.NatGreatest
open Peanlib.FinTableBase
abbrev After (a b k n:Nat) := ∀ i, NLt k i→NLe i n→¬Cell a b i 1
abbrev Greatest (a b k n:Nat) := NPair (NLe k n) (NPair (k≠0→Cell a b k 1) (After a b k n))
abbrev ExistsLaw := ∀ a b n,NEx (fun k=>Greatest a b k n)
abbrev CompareLaw := ∀ a b n k j,After a b k n→NLe j n→Cell a b j 1→NLe j k
abbrev Cert := NPair AppendLaw (NPair ExistsLaw CompareLaw)
theorem append (cert:Cert) : AppendLaw := fun a b n y no=>cert (fun law _=>law a b n y no)
theorem existsLaw (cert:Cert) : ExistsLaw := fun a b n no=>cert (fun _ both=>both (fun law _=>law a b n no))
theorem compare (cert:Cert) : CompareLaw := fun a b n k j h hj hm no=>cert (fun _ both=>both (fun _ law=>law a b n k j h hj hm no))
def indicator (p:Nat→Prop) [DecidablePred p] (i:Nat) : Nat := if p i then 1 else 0
theorem cellIff {n a b:Nat} (p:Nat→Prop) [DecidablePred p] (t:Table a b (n+1) (indicator p)) (i:Nat) (hi:i≤n) :
    Cell a b i 1 ↔ p i := by
  have hc := t i ((nLtIff _ _).mpr (Nat.succ_le_succ hi))
  constructor
  · intro h
    by_cases hp:p i
    · exact hp
    · exact False.elim (Nat.noConfusion ((cellUnique h hc).trans (if_neg hp)))
  · intro hp
    exact Eq.mp (congrArg (Cell a b i) (if_pos hp)) hc
theorem native (p:Nat→Prop) [DecidablePred p] (n:Nat) :
    Nat.findGreatest p n≤n ∧ (Nat.findGreatest p n≠0→p (Nat.findGreatest p n)) ∧
      ∀ j, Nat.findGreatest p n<j→j≤n→¬p j := by
  induction n with
  | zero =>
    exact ⟨Nat.le_refl 0,fun ne=>False.elim (ne rfl),fun _ h hn=>False.elim (Nat.not_lt_of_ge hn h)⟩
  | succ n ih =>
    change (if p (n+1) then n+1 else Nat.findGreatest p n)≤n+1 ∧
      ((if p (n+1) then n+1 else Nat.findGreatest p n)≠0→p (if p (n+1) then n+1 else Nat.findGreatest p n)) ∧
      ∀ j,(if p (n+1) then n+1 else Nat.findGreatest p n)<j→j≤n+1→¬p j
    by_cases hp:p (n+1)
    · rw [if_pos hp]
      exact ⟨Nat.le_refl _,fun _=>hp,fun _ h hn=>False.elim (Nat.not_lt_of_ge hn h)⟩
    · rw [if_neg hp]
      refine ⟨Nat.le_trans ih.1 (Nat.le_succ n),ih.2.1,?_⟩
      intro j h hj
      by_cases e:j=n+1
      · exact fun h=>hp (Eq.mp (congrArg p e) h)
      · exact ih.2.2 j h (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hj e))
theorem afterNative {n a b:Nat} (p:Nat→Prop) [DecidablePred p] (t:Table a b (n+1) (indicator p)) :
    After a b (Nat.findGreatest p n) n := by
  intro i hi hn hm
  exact (native p n).2.2 i ((nLtIff _ _).mp hi) ((nLeIff _ _).mp hn) ((cellIff p t i ((nLeIff _ _).mp hn)).mp hm)
theorem realize (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat)
    (no : ∀ k, k≤n→(k≠0→p k)→(∀ j,k<j→j≤n→¬p j)→k=Nat.findGreatest p n→False) : False := by
  apply tableExists (append cert) (indicator p) (n+1)
  intro a ha
  apply ha
  intro b t
  apply existsLaw cert a b n
  intro k hk
  apply hk
  intro hbound rest
  apply rest
  intro hmark hafter
  let m := Nat.findGreatest p n
  have hkn := (nLeIff k n).mp hbound
  have hmn := (native p n).1
  have hmark' : k≠0→p k := fun h=>(cellIff p t k hkn).mp (hmark h)
  have hm : k≤m := by
    by_cases h:k=0
    · exact Eq.mpr (congrArg (fun z=>z≤m) h) (Nat.zero_le _)
    · exact (nLeIff _ _).mp (compare cert a b n m k (afterNative p t) hbound (hmark h))
  have hmk : m≤k := by
    by_cases h:m=0
    · exact Eq.mpr (congrArg (fun z=>z≤k) h) (Nat.zero_le _)
    · exact (nLeIff _ _).mp (compare cert a b n k m hafter ((nLeIff _ _).mpr hmn)
        ((cellIff p t m hmn).mpr ((native p n).2.1 h)))
  have eq : k=m := Nat.le_antisymm hm hmk
  exact no k hkn hmark' (fun j hj hjn hp=>hafter j ((nLtIff _ _).mpr hj) ((nLeIff _ _).mpr hjn) ((cellIff p t j hjn).mpr hp)) eq
theorem facts (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) :
    Nat.findGreatest p n≤n ∧ (Nat.findGreatest p n≠0→p (Nat.findGreatest p n)) ∧
      ∀ j, Nat.findGreatest p n<j→j≤n→¬p j := by
  refine ⟨?_,?_,?_⟩
  · apply Decidable.byContradiction
    intro no
    exact realize cert p n fun k hk _ _ e=>no (Eq.mp (congrArg (fun z=>z≤n) e) hk)
  · intro hn
    apply Decidable.byContradiction
    intro no
    exact realize cert p n fun k _ hm _ e=>no (Eq.mp (congrArg p e) (hm (fun hk=>hn (e.symm.trans hk))))
  · intro j hj hn hp
    exact realize cert p n fun k _ _ hmax e=>hmax j (Eq.mpr (congrArg (fun z=>z<j) e) hj) hn hp
theorem eqIff (cert:Cert) (p:Nat→Prop) [DecidablePred p] (k m:Nat) :
    Nat.findGreatest p k=m ↔ m≤k ∧ (m≠0→p m) ∧ ∀ {n},m<n→n≤k→¬p n := by
  constructor
  · intro e
    subst m
    exact ⟨(facts cert p k).1,(facts cert p k).2.1,fun {n} hn hnk=> (facts cert p k).2.2 n hn hnk⟩
  · intro ⟨hm,hp,hmax⟩
    have a := facts cert p k
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro h
      exact hmax h a.1 (a.2.1 (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le m) h)))
    · apply Nat.le_of_not_gt
      intro h
      exact a.2.2 m h hm (hp (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) h)))
theorem le (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) : Nat.findGreatest p n≤n := (facts cert p n).1
theorem leGreatest (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n m:Nat) (hmb:m≤n) (hm:p m) : m≤Nat.findGreatest p n :=
  Nat.le_of_not_gt (fun hl=>(facts cert p n).2.2 m hl hmb hm)
theorem greatest (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n k:Nat) (hk:Nat.findGreatest p n<k) (hkb:k≤n) :
    ¬p k := (facts cert p n).2.2 k hk hkb
theorem ofNeZero (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n m:Nat) (h:Nat.findGreatest p n=m) (h0:m≠0) : p m :=
  ((eqIff cert p n m).mp h).2.1 h0
theorem eq (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) (h:p n) : Nat.findGreatest p n=n :=
  Nat.le_antisymm (le cert p n) (leGreatest cert p n n (Nat.le_refl n) h)
theorem zero (cert:Cert) (p:Nat→Prop) [DecidablePred p] : Nat.findGreatest p 0=0 :=
  Nat.le_antisymm (le cert p 0) (Nat.zero_le _)
theorem ofNot (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) (h:¬p (n+1)) :
    Nat.findGreatest p (n+1)=Nat.findGreatest p n := by
  have f := facts cert p n
  apply (eqIff cert p (n+1) _).mpr
  refine ⟨Nat.le_trans f.1 (Nat.le_succ n),f.2.1,?_⟩
  intro j hj hjn hp
  by_cases e:j=n+1
  · exact h (Eq.mp (congrArg p e) hp)
  · exact f.2.2 j hj (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hjn e)) hp
theorem succ (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) :
    Nat.findGreatest p (n+1)=if p (n+1) then n+1 else Nat.findGreatest p n := by
  by_cases h:p (n+1)
  · rw [if_pos h]
    exact eq cert p (n+1) h
  · rw [if_neg h]
    exact ofNot cert p n h
theorem eqZeroIff (cert:Cert) (p:Nat→Prop) [DecidablePred p] (k:Nat) :
    Nat.findGreatest p k=0 ↔ ∀ {n},0<n→n≤k→¬p n := by
  constructor
  · exact fun h=>((eqIff cert p k 0).mp h).2.2
  · exact fun h=>(eqIff cert p k 0).mpr ⟨Nat.zero_le k,fun ne=>False.elim (ne rfl),h⟩
theorem pos (cert:Cert) (p:Nat→Prop) [DecidablePred p] (k:Nat) :
    0<Nat.findGreatest p k ↔ ∃ n,0<n ∧ n≤k ∧ p n := by
  constructor
  · exact fun h=>⟨Nat.findGreatest p k,h,le cert p k,(facts cert p k).2.1 (Nat.ne_of_gt h)⟩
  · intro ⟨n,h0,hn,hp⟩
    exact Nat.lt_of_lt_of_le h0 (leGreatest cert p k n hn hp)
theorem spec (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n m:Nat) (hmb:m≤n) (hm:p m) : p (Nat.findGreatest p n) := by
  by_cases hz:Nat.findGreatest p n=0
  · have h := leGreatest cert p n m hmb hm
    have e := Nat.le_antisymm h (Eq.mpr (congrArg (fun z=>z≤m) hz) (Nat.zero_le m))
    exact Eq.mp (congrArg p e) hm
  · exact (facts cert p n).2.1 hz
theorem monoRight (cert:Cert) (p:Nat→Prop) [DecidablePred p] (m n:Nat) (h:m≤n) : Nat.findGreatest p m≤Nat.findGreatest p n := by
  by_cases hz:Nat.findGreatest p m=0
  · exact Eq.mpr (congrArg (fun z=>z≤Nat.findGreatest p n) hz) (Nat.zero_le _)
  · exact leGreatest cert p n _ (Nat.le_trans (le cert p m) h) ((facts cert p m).2.1 hz)
theorem monoLeft (cert:Cert) (p q:Nat→Prop) [DecidablePred p] [DecidablePred q] (h:∀ n,p n→q n) (n:Nat) :
    Nat.findGreatest p n≤Nat.findGreatest q n := by
  by_cases hz:Nat.findGreatest p n=0
  · exact Eq.mpr (congrArg (fun z=>z≤Nat.findGreatest q n) hz) (Nat.zero_le _)
  · exact leGreatest cert q n _ (le cert p n) (h _ ((facts cert p n).2.1 hz))
theorem mono (cert:Cert) (p q:Nat→Prop) [DecidablePred p] [DecidablePred q] (h:∀ n,p n→q n) (m n:Nat) (hm:m≤n) :
    Nat.findGreatest p m≤Nat.findGreatest q n :=
  Nat.le_trans (monoRight cert p m n hm) (monoLeft cert p q h n)
end Peanlib.NatGreatest
#print axioms Peanlib.NatGreatest.append
#print axioms Peanlib.NatGreatest.existsLaw
#print axioms Peanlib.NatGreatest.compare
#print axioms Peanlib.NatGreatest.cellIff
#print axioms Peanlib.NatGreatest.native
#print axioms Peanlib.NatGreatest.afterNative
#print axioms Peanlib.NatGreatest.realize
#print axioms Peanlib.NatGreatest.facts
#print axioms Peanlib.NatGreatest.eqIff
#print axioms Peanlib.NatGreatest.le
#print axioms Peanlib.NatGreatest.leGreatest
#print axioms Peanlib.NatGreatest.greatest
#print axioms Peanlib.NatGreatest.ofNeZero
#print axioms Peanlib.NatGreatest.eq
#print axioms Peanlib.NatGreatest.zero
#print axioms Peanlib.NatGreatest.ofNot
#print axioms Peanlib.NatGreatest.succ
#print axioms Peanlib.NatGreatest.eqZeroIff
#print axioms Peanlib.NatGreatest.pos
#print axioms Peanlib.NatGreatest.spec
#print axioms Peanlib.NatGreatest.monoRight
#print axioms Peanlib.NatGreatest.monoLeft
#print axioms Peanlib.NatGreatest.mono
