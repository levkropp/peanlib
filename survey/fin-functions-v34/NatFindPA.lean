import FinPredicateSupport
import NatFindClean
namespace Peanlib.NatFindPA
open Peanlib.FinTableBase
open Peanlib.FinPredicate
def indicator (p:Nat→Prop) [DecidablePred p] (i:Nat) : Nat := if p i then 1 else 0
theorem cellIff {n a b:Nat} (p:Nat→Prop) [DecidablePred p] (t:Table a b n (indicator p)) (i:Nat) (hi:i<n) :
    Cell a b i 1 ↔ p i := by
  have hc := t i ((nLtIff _ _).mpr hi)
  constructor
  · intro h
    by_cases hp:p i
    · exact hp
    · exact False.elim (Nat.noConfusion ((cellUnique h hc).trans (if_neg hp)))
  · intro hp
    exact Eq.mp (congrArg (Cell a b i) (if_pos hp)) hc
theorem earliest {n a b:Nat} (p:Nat→Prop) [DecidablePred p] (h:∃n,p n) (t:Table a b n (indicator p)) (hn:NatFindClean.find p h<n) :
    ∀ j, NLt j (NatFindClean.find p h)→¬Cell a b j 1 := by
  intro j hj hmark
  have hj' := (nLtIff _ _).mp hj
  exact NatFindClean.min p h j hj' ((cellIff p t j (Nat.lt_trans hj' hn)).mp hmark)
theorem boundLeft (a b:Nat) : a<a+b+1 := Nat.lt_succ_of_le (Nat.le_add_right a b)
theorem boundRight (a b:Nat) : b<a+b+1 := Nat.lt_succ_of_le (Nat.le_add_left b a)
theorem spec (cert:Cert) (p:Nat→Prop) [DecidablePred p] (h:∃n,p n) : p (NatFindClean.find p h) := by
  apply Decidable.byContradiction
  intro no
  have hcopy := h
  obtain ⟨j,hj⟩ := hcopy
  let m := NatFindClean.find p h
  let n := m+j+1
  have hm : m<n := boundLeft m j
  have hjn : j<n := boundRight m j
  apply tableExists (append cert) (indicator p) n
  intro a ha
  apply ha
  intro b t
  have ex : NEx (fun i=>NPair (NLt i n) (Cell a b i 1)) :=
    fun no=>no j (fun k=>k ((nLtIff _ _).mpr hjn) ((cellIff p t j hjn).mpr hj))
  apply minimum cert a b n ex
  intro k hk
  apply hk
  intro hkn rest
  apply rest
  intro hmark hprior
  have hk' := (nLtIff _ _).mp hkn
  have hmk := (nLeIff _ _).mp (compare cert a b m k (earliest p h t hm) hmark)
  have hkm := (nLeIff _ _).mp (compare cert a b k m hprior ((cellIff p t m hm).mpr (NatFindClean.spec p h)))
  exact no (Eq.mp (congrArg p (Nat.le_antisymm hkm hmk)) ((cellIff p t k hk').mp hmark))
theorem leOfPos (cert:Cert) (p:Nat→Prop) [DecidablePred p] (h:∃n,p n) (j:Nat) (hj:p j) : NatFindClean.find p h≤j := by
  apply Decidable.byContradiction
  intro no
  let m := NatFindClean.find p h
  let n := m+j+1
  apply tableExists (append cert) (indicator p) n
  intro a ha
  apply ha
  intro b t
  exact no ((nLeIff _ _).mp (compare cert a b m j (earliest p h t (boundLeft m j)) ((cellIff p t j (boundRight m j)).mpr hj)))
theorem min (cert:Cert) (p:Nat→Prop) [DecidablePred p] (h:∃n,p n) (m:Nat) (hm:m<NatFindClean.find p h) : ¬p m :=
  fun hp=>Nat.not_lt_of_ge (leOfPos cert p h m hp) hm
theorem eqIff (cert:Cert) (p:Nat→Prop) [DecidablePred p] (h:∃n,p n) (m:Nat) :
    NatFindClean.find p h=m ↔ p m ∧ ∀ n<m,¬p n := by
  constructor
  · intro e
    subst m
    exact ⟨spec cert p h,min cert p h⟩
  · intro ⟨hm,hmin⟩
    exact Nat.le_antisymm (leOfPos cert p h m hm) (Nat.le_of_not_gt (fun hl=>hmin _ hl (spec cert p h)))
theorem ltIff (cert:Cert) (p:Nat→Prop) [DecidablePred p] (h:∃n,p n) (n:Nat) :
    NatFindClean.find p h<n ↔ ∃ m<n,p m := ⟨fun hh=>⟨NatFindClean.find p h,hh,spec cert p h⟩,
      fun ⟨m,hm,hp⟩=>Nat.lt_of_le_of_lt (leOfPos cert p h m hp) hm⟩
theorem leIff (cert:Cert) (p:Nat→Prop) [DecidablePred p] (h:∃n,p n) (n:Nat) :
    NatFindClean.find p h≤n ↔ ∃ m≤n,p m := ⟨fun hh=>⟨NatFindClean.find p h,hh,spec cert p h⟩,
      fun ⟨m,hm,hp⟩=>Nat.le_trans (leOfPos cert p h m hp) hm⟩
theorem leFindIff (cert:Cert) (p:Nat→Prop) [DecidablePred p] (h:∃n,p n) (n:Nat) :
    n≤NatFindClean.find p h ↔ ∀ m<n,¬p m :=
  ⟨fun hn m hm=>min cert p h m (Nat.lt_of_lt_of_le hm hn),fun hh=>Nat.le_of_not_gt (fun hn=>hh _ hn (spec cert p h))⟩
theorem ltFindIff (cert:Cert) (p:Nat→Prop) [DecidablePred p] (h:∃n,p n) (n:Nat) :
    n<NatFindClean.find p h ↔ ∀ m≤n,¬p m :=
  ⟨fun hn m hm=>min cert p h m (Nat.lt_of_le_of_lt hm hn),fun hh=>Nat.lt_of_not_ge (fun hn=>hh _ hn (spec cert p h))⟩
theorem eqZero (cert:Cert) (p:Nat→Prop) [DecidablePred p] (h:∃n,p n) :
    NatFindClean.find p h=0 ↔ p 0 :=
  ⟨fun e=>Eq.mp (congrArg p e) (spec cert p h),fun hp=>Nat.le_antisymm (leOfPos cert p h 0 hp) (Nat.zero_le _)⟩
theorem pos (cert:Cert) (p:Nat→Prop) [DecidablePred p] (h:∃n,p n) :
    0<NatFindClean.find p h ↔ ¬p 0 :=
  ⟨fun h0 hp=>Nat.not_lt_of_ge (leOfPos cert p h 0 hp) h0,fun hp=>Nat.lt_of_not_ge (fun h0=>hp ((eqZero cert p h).mp (Nat.le_antisymm h0 (Nat.zero_le _))))⟩
theorem monoLe (cert:Cert) (p q:Nat→Prop) [DecidablePred p] [DecidablePred q] (x:Nat)
    (hx:q x) (hpq:∀ n≤x,q n→p n) :
    NatFindClean.find p ⟨x,hpq x (Nat.le_refl x) hx⟩≤NatFindClean.find q ⟨x,hx⟩ :=
  leOfPos cert p _ _ (hpq _ (leOfPos cert q _ x hx) (spec cert q _))
theorem mono (cert:Cert) (p q:Nat→Prop) [DecidablePred p] [DecidablePred q] (h:∀ n,q n→p n)
    (hp:∃n,p n) (hq:∃n,q n) : NatFindClean.find p hp≤NatFindClean.find q hq :=
  leOfPos cert p hp _ (h _ (spec cert q hq))
theorem congrLe (cert:Cert) (p q:Nat→Prop) [DecidablePred p] [DecidablePred q] (x:Nat)
    (hx:p x) (hpq:∀ n≤x,p n↔q n) :
    NatFindClean.find p ⟨x,hx⟩=NatFindClean.find q ⟨x,(hpq x (Nat.le_refl x)).mp hx⟩ :=
  Nat.le_antisymm (monoLe cert p q x ((hpq x (Nat.le_refl x)).mp hx) (fun n hn=>(hpq n hn).mpr))
    (monoLe cert q p x hx (fun n hn=>(hpq n hn).mp))
theorem congrAll (cert:Cert) (p q:Nat→Prop) [DecidablePred p] [DecidablePred q] (hp:∃n,p n) (hq:∃n,q n)
    (h:∀ {n},p n↔q n) : NatFindClean.find p hp=NatFindClean.find q hq :=
  Nat.le_antisymm (mono cert p q (fun _=>h.mpr) hp hq) (mono cert q p (fun _=>h.mp) hq hp)
theorem compSucc (cert:Cert) (p:Nat→Prop) [DecidablePred p] (h₁:∃n,p n) (h₂:∃n,p (n+1)) (h0:¬p 0) :
    NatFindClean.find p h₁=NatFindClean.find (fun n=>p (n+1)) h₂+1 := by
  apply (eqIff cert p h₁ _).mpr
  refine ⟨spec cert (fun n=>p (n+1)) h₂,?_⟩
  intro n hn
  cases n with
  | zero => exact h0
  | succ n => exact min cert (fun n=>p (n+1)) h₂ n (Nat.le_of_succ_le_succ hn)
theorem addShift (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) (hm:∃m,p (m+n)) (hn:∃m,p m)
    (h:n≤NatFindClean.find p hn) : NatFindClean.find (fun m=>p (m+n)) hm+n=NatFindClean.find p hn := by
  symm
  apply (eqIff cert p hn _).mpr
  refine ⟨spec cert (fun m=>p (m+n)) hm,?_⟩
  intro j hj hp
  have hjn : n≤j := Nat.le_trans h (leOfPos cert p hn j hp)
  obtain ⟨k,e⟩ := Nat.le.dest hjn
  have e' : k+n=j := (Nat.add_comm k n).trans e
  have hk : k<NatFindClean.find (fun m=>p (m+n)) hm :=
    Nat.lt_of_add_lt_add_right (Eq.mpr (congrArg (fun z=>z<NatFindClean.find (fun m=>p (m+n)) hm+n) e') hj)
  exact min cert (fun m=>p (m+n)) hm k hk (Eq.mpr (congrArg p e') hp)
end Peanlib.NatFindPA
#print axioms Peanlib.NatFindPA.cellIff
#print axioms Peanlib.NatFindPA.earliest
#print axioms Peanlib.NatFindPA.spec
#print axioms Peanlib.NatFindPA.leOfPos
#print axioms Peanlib.NatFindPA.min
#print axioms Peanlib.NatFindPA.eqIff
#print axioms Peanlib.NatFindPA.ltIff
#print axioms Peanlib.NatFindPA.leIff
#print axioms Peanlib.NatFindPA.leFindIff
#print axioms Peanlib.NatFindPA.ltFindIff
#print axioms Peanlib.NatFindPA.eqZero
#print axioms Peanlib.NatFindPA.pos
#print axioms Peanlib.NatFindPA.monoLe
#print axioms Peanlib.NatFindPA.mono
#print axioms Peanlib.NatFindPA.congrLe
#print axioms Peanlib.NatFindPA.congrAll
#print axioms Peanlib.NatFindPA.compSucc
#print axioms Peanlib.NatFindPA.addShift
