import Lean.Util.CollectAxioms
import Mathlib.Data.Seq.Computation
import Replay
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
namespace Peanlib.FinTableBase

abbrev NEx (P : Nat  →  Prop) := (∀ x, P x  →  False)  →  False
abbrev NPair (P Q : Prop) := (P  →  Q  →  False)  →  False
abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)
abbrev NLt (x y : Nat) := NLe x.succ y
abbrev modulus (b i : Nat) := (i.succ*b).succ
abbrev Cell (a b i x : Nat) := NPair (NLt x (modulus b i)) (NEx fun q => a=q*modulus b i+x)
abbrev Table (a b n : Nat) (f : Nat  →  Nat) := ∀ i, NLt i n  →  Cell a b i (f i)
abbrev AppendLaw := ∀ a b n y : Nat, NEx fun c => NEx fun d => NPair (Cell c d n y)
    (∀ i x, NLt i n  →  Cell a b i x  →  Cell c d i x)

theorem nLeIff (x y : Nat) : NLe x y ↔ x≤y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y ↔ x<y := nLeIff _ _

theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) : m*a+r < m*b+s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m*a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r<m) (hs : s<m) (he : m*a+r=m*b+s) : a=b ∧ r=s := by
  have e : a=b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (smaller h hs))
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (smaller h hr))
  subst b
  exact ⟨rfl,(readSub he).trans (undo _ _)⟩

theorem cellUnique {a b i x y : Nat} (p : Cell a b i x) (q : Cell a b i y) : x=y := by
  apply Decidable.byContradiction
  intro ne
  apply p
  intro hx ex
  apply q
  intro hy ey
  apply ex
  intro u eu
  apply ey
  intro v ev
  have e : modulus b i*u+x=modulus b i*v+y := by
    rw [Nat.mul_comm (modulus b i) u,Nat.mul_comm (modulus b i) v]
    exact eu.symm.trans ev
  exact ne (splitUnique ((nLtIff _ _).mp hx) ((nLtIff _ _).mp hy) e).2

-- This is a double-negative existential, not a choice of a witness code.
-- The only extension primitive is the separately certified PA append law
-- bundled into the unconditional negative export of every scope target.
theorem tableExists (append : AppendLaw) (f : Nat  →  Nat) (n : Nat) :
    NEx fun a => NEx fun b => Table a b n f := by
  induction n with
  | zero =>
    intro no
    apply no 0
    intro no'
    apply no' 0
    intro i hi
    exact False.elim (Nat.not_lt_zero _ ((nLtIff _ _).mp hi))
  | succ n ih =>
    intro no
    apply ih
    intro a ax
    apply ax
    intro b old
    apply append a b n (f n)
    intro c cx
    apply cx
    intro d both
    apply both
    intro last keep
    apply no c
    intro no'
    apply no' d
    intro i hi
    by_cases e : i=n
    · exact e.symm ▸ last
    · have hi' : i<n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ((nLtIff _ _).mp hi)) e
      have live : NLt i n := (nLtIff _ _).mpr hi'
      exact keep i (f i) live (old i live)


end Peanlib.FinTableBase
namespace Peanlib.FinPredicate
open Peanlib.FinTableBase
abbrev CompareLaw := ∀ a b k j : Nat, (∀ i, NLt i k  →  ¬Cell a b i 1)  →  Cell a b j 1  →  NLe k j
abbrev MinimumLaw := ∀ a b n : Nat, NEx (fun i => NPair (NLt i n) (Cell a b i 1))  →  NEx (fun k => NPair (NLt k n) (NPair (Cell a b k 1) (∀ j, NLt j k  →  ¬Cell a b j 1)))
abbrev Cert := NPair AppendLaw (NPair CompareLaw MinimumLaw)
theorem append (cert : Cert) : AppendLaw := fun a b n y no => cert (fun h _ => h a b n y no)
theorem compare (cert : Cert) : CompareLaw := fun a b k j before entry no => cert (fun _ laws => laws (fun law _ => law a b k j before entry no))
theorem minimum (cert : Cert) : MinimumLaw := fun a b n h no => cert (fun _ laws => laws (fun _ law => law a b n h no))
end Peanlib.FinPredicate

namespace Peanlib.NatFindClean
def lbp (p:Nat → Prop) (m n:Nat) := m=n+1 ∧ ∀ k≤n,¬p k
theorem wfLbp (p:Nat → Prop) (h:∃n,p n) : WellFounded (lbp p) := by
  obtain ⟨n,pn⟩ := h
  have bound : ∀ m k, n≤k+m → Acc (lbp p) k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      apply Acc.intro
      intro y ⟨ey,hy⟩
      exact False.elim (hy n (Eq.mp (congrArg (fun z=>n≤z) (Nat.add_zero k)) hk) pn)
    | succ m ih =>
      intro k hk
      apply Acc.intro
      intro y ⟨ey,hy⟩
      subst y
      exact ih (k+1) (Eq.mp (congrArg (fun z=>n≤z) ((Nat.add_succ k m).trans (Nat.succ_add k m).symm)) hk)
  exact ⟨fun k=>bound n k (Nat.le_add_left _ _)⟩
noncomputable def findX (p:Nat → Prop) [DecidablePred p] (H:∃n,p n) : {n // p n ∧ ∀ m<n,¬p m} :=
  @WellFounded.fix _ (fun k=>(∀ n<k,¬p n) → {n // p n ∧ ∀m<n,¬p m}) (lbp p) (wfLbp p H)
    (fun m IH al =>
      if pm:p m then ⟨m,pm,al⟩
      else
        have nh : ∀ n≤m,¬p n := fun n hn =>
          if e:n=m then fun hp=>pm (Eq.mp (congrArg p e) hp) else al n (Nat.lt_of_le_of_ne hn e)
        IH _ ⟨rfl,nh⟩ fun n h=>nh n (Nat.le_of_succ_le_succ h))
    0 fun _ h=>False.elim (Nat.not_lt_zero _ h)
noncomputable def find (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) := (findX p h).1
theorem spec (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) : p (find p h) := (findX p h).2.1
theorem min (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) : ∀ m<find p h,¬p m := (findX p h).2.2
end Peanlib.NatFindClean

namespace Peanlib.NatFindPA
open Peanlib.FinTableBase
open Peanlib.FinPredicate
def indicator (p:Nat → Prop) [DecidablePred p] (i:Nat) : Nat := if p i then 1 else 0
theorem cellIff {n a b:Nat} (p:Nat → Prop) [DecidablePred p] (t:Table a b n (indicator p)) (i:Nat) (hi:i<n) :
    Cell a b i 1 ↔ p i := by
  have hc := t i ((nLtIff _ _).mpr hi)
  constructor
  · intro h
    by_cases hp:p i
    · exact hp
    · exact False.elim (Nat.noConfusion ((cellUnique h hc).trans (if_neg hp)))
  · intro hp
    exact Eq.mp (congrArg (Cell a b i) (if_pos hp)) hc
theorem earliest {n a b:Nat} (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) (t:Table a b n (indicator p)) (hn:NatFindClean.find p h<n) :
    ∀ j, NLt j (NatFindClean.find p h) → ¬Cell a b j 1 := by
  intro j hj hmark
  have hj' := (nLtIff _ _).mp hj
  exact NatFindClean.min p h j hj' ((cellIff p t j (Nat.lt_trans hj' hn)).mp hmark)
theorem boundLeft (a b:Nat) : a<a+b+1 := Nat.lt_succ_of_le (Nat.le_add_right a b)
theorem boundRight (a b:Nat) : b<a+b+1 := Nat.lt_succ_of_le (Nat.le_add_left b a)
theorem spec (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) : p (NatFindClean.find p h) := by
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
theorem leOfPos (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) (j:Nat) (hj:p j) : NatFindClean.find p h≤j := by
  apply Decidable.byContradiction
  intro no
  let m := NatFindClean.find p h
  let n := m+j+1
  apply tableExists (append cert) (indicator p) n
  intro a ha
  apply ha
  intro b t
  exact no ((nLeIff _ _).mp (compare cert a b m j (earliest p h t (boundLeft m j)) ((cellIff p t j (boundRight m j)).mpr hj)))
theorem min (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) (m:Nat) (hm:m<NatFindClean.find p h) : ¬p m :=
  fun hp=>Nat.not_lt_of_ge (leOfPos cert p h m hp) hm
theorem eqIff (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) (m:Nat) :
    NatFindClean.find p h=m ↔ p m ∧ ∀ n<m,¬p n := by
  constructor
  · intro e
    subst m
    exact ⟨spec cert p h,min cert p h⟩
  · intro ⟨hm,hmin⟩
    exact Nat.le_antisymm (leOfPos cert p h m hm) (Nat.le_of_not_gt (fun hl=>hmin _ hl (spec cert p h)))
theorem ltIff (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) (n:Nat) :
    NatFindClean.find p h<n ↔ ∃ m<n,p m := ⟨fun hh=>⟨NatFindClean.find p h,hh,spec cert p h⟩,
      fun ⟨m,hm,hp⟩=>Nat.lt_of_le_of_lt (leOfPos cert p h m hp) hm⟩
theorem leIff (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) (n:Nat) :
    NatFindClean.find p h≤n ↔ ∃ m≤n,p m := ⟨fun hh=>⟨NatFindClean.find p h,hh,spec cert p h⟩,
      fun ⟨m,hm,hp⟩=>Nat.le_trans (leOfPos cert p h m hp) hm⟩
theorem leFindIff (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) (n:Nat) :
    n≤NatFindClean.find p h ↔ ∀ m<n,¬p m :=
  ⟨fun hn m hm=>min cert p h m (Nat.lt_of_lt_of_le hm hn),fun hh=>Nat.le_of_not_gt (fun hn=>hh _ hn (spec cert p h))⟩
theorem ltFindIff (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) (n:Nat) :
    n<NatFindClean.find p h ↔ ∀ m≤n,¬p m :=
  ⟨fun hn m hm=>min cert p h m (Nat.lt_of_le_of_lt hm hn),fun hh=>Nat.lt_of_not_ge (fun hn=>hh _ hn (spec cert p h))⟩
theorem eqZero (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) :
    NatFindClean.find p h=0 ↔ p 0 :=
  ⟨fun e=>Eq.mp (congrArg p e) (spec cert p h),fun hp=>Nat.le_antisymm (leOfPos cert p h 0 hp) (Nat.zero_le _)⟩
theorem pos (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h:∃n,p n) :
    0<NatFindClean.find p h ↔ ¬p 0 :=
  ⟨fun h0 hp=>Nat.not_lt_of_ge (leOfPos cert p h 0 hp) h0,fun hp=>Nat.lt_of_not_ge (fun h0=>hp ((eqZero cert p h).mp (Nat.le_antisymm h0 (Nat.zero_le _))))⟩
theorem monoLe (cert:Cert) (p q:Nat → Prop) [DecidablePred p] [DecidablePred q] (x:Nat)
    (hx:q x) (hpq:∀ n≤x,q n → p n) :
    NatFindClean.find p ⟨x,hpq x (Nat.le_refl x) hx⟩≤NatFindClean.find q ⟨x,hx⟩ :=
  leOfPos cert p _ _ (hpq _ (leOfPos cert q _ x hx) (spec cert q _))
theorem mono (cert:Cert) (p q:Nat → Prop) [DecidablePred p] [DecidablePred q] (h:∀ n,q n → p n)
    (hp:∃n,p n) (hq:∃n,q n) : NatFindClean.find p hp≤NatFindClean.find q hq :=
  leOfPos cert p hp _ (h _ (spec cert q hq))
theorem congrLe (cert:Cert) (p q:Nat → Prop) [DecidablePred p] [DecidablePred q] (x:Nat)
    (hx:p x) (hpq:∀ n≤x,p n↔q n) :
    NatFindClean.find p ⟨x,hx⟩=NatFindClean.find q ⟨x,(hpq x (Nat.le_refl x)).mp hx⟩ :=
  Nat.le_antisymm (monoLe cert p q x ((hpq x (Nat.le_refl x)).mp hx) (fun n hn=>(hpq n hn).mpr))
    (monoLe cert q p x hx (fun n hn=>(hpq n hn).mp))
theorem congrAll (cert:Cert) (p q:Nat → Prop) [DecidablePred p] [DecidablePred q] (hp:∃n,p n) (hq:∃n,q n)
    (h:∀ {n},p n↔q n) : NatFindClean.find p hp=NatFindClean.find q hq :=
  Nat.le_antisymm (mono cert p q (fun _=>h.mpr) hp hq) (mono cert q p (fun _=>h.mp) hq hp)
theorem compSucc (cert:Cert) (p:Nat → Prop) [DecidablePred p] (h₁:∃n,p n) (h₂:∃n,p (n+1)) (h0:¬p 0) :
    NatFindClean.find p h₁=NatFindClean.find (fun n=>p (n+1)) h₂+1 := by
  apply (eqIff cert p h₁ _).mpr
  refine ⟨spec cert (fun n=>p (n+1)) h₂,?_⟩
  intro n hn
  cases n with
  | zero => exact h0
  | succ n => exact min cert (fun n=>p (n+1)) h₂ n (Nat.le_of_succ_le_succ hn)
theorem addShift (cert:Cert) (p:Nat → Prop) [DecidablePred p] (n:Nat) (hm:∃m,p (m+n)) (hn:∃m,p m)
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

namespace Peanlib.ComputationLength
open Computation Peanlib.FinPredicate Peanlib.NatFindClean Peanlib.NatFindPA
universe u
def marked {α:Type u} (s:Computation α) (n:Nat) : Prop := (s.val n).isSome
def markDec {α:Type u} (s:Computation α) (n:Nat) : Decidable (marked s n) := inferInstanceAs (Decidable ((s.val n).isSome=true))
theorem memMarkerCF {α:Type u} (s:Computation α) (a:α) (h:a∈s) : ∃ n,marked s n := by
  obtain ⟨n,e⟩:=h
  exact ⟨n,by change (s.val n).isSome=true;change some a=s.val n at e;rw [←e];rfl⟩
theorem existsMarkerCF {α:Type u} (s:Computation α) (h:Terminates s) : ∃ n,marked s n :=
  let ⟨⟨a,ha⟩⟩:=h; memMarkerCF s a ha
noncomputable def lengthCF {α:Type u} (s:Computation α) (h:Terminates s) : Nat :=
  @Peanlib.NatFindClean.find (marked s) (markDec s) (existsMarkerCF s h)
theorem markerSpecPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : marked s (lengthCF s h) :=
  @Peanlib.NatFindPA.spec c (marked s) (markDec s) (existsMarkerCF s h)
theorem markerMinPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) (n:Nat) (hn:n<lengthCF s h) : ¬marked s n :=
  @Peanlib.NatFindPA.min c (marked s) (markDec s) (existsMarkerCF s h) n hn
theorem markerBoundPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) (n:Nat) (hn:marked s n) : lengthCF s h≤n :=
  @Peanlib.NatFindPA.leOfPos c (marked s) (markDec s) (existsMarkerCF s h) n hn
theorem markerEqPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) (n:Nat) : lengthCF s h=n↔marked s n∧∀ m<n,¬marked s m :=
  @Peanlib.NatFindPA.eqIff c (marked s) (markDec s) (existsMarkerCF s h) n
noncomputable def getCF (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : α := Option.get _ (markerSpecPA c s h)
theorem optionGetCF {α:Type u} (o:Option α) (h:o.isSome) : some (o.get h)=o := by
  cases o with
  | none=>nomatch h
  | some a=>rfl
theorem getAtPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : some (getCF c s h)=s.val (lengthCF s h) :=
  optionGetCF _ (markerSpecPA c s h)
theorem stableCF {α:Type u} (s:Computation α) {m n:Nat} (h:m≤n) {a:α} (e:s.val m=some a) : s.val n=some a := by
  induction h with
  | refl=>exact e
  | step _ ih=>exact s.property ih
theorem getMemPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : getCF c s h∈s := ⟨lengthCF s h,getAtPA c s h⟩
theorem getEqPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) {a:α} (ha:a∈s) : getCF c s h=a := by
  obtain ⟨n,e⟩:=ha
  have en:some a=s.val n:=e
  have hn:marked s n:=by change (s.val n).isSome=true;rw [←en];rfl
  exact Option.some.inj ((stableCF s (markerBoundPA c s h n hn) (getAtPA c s h).symm).symm.trans en.symm)
theorem memUniquePA (c:Cert) {α:Type u} (s:Computation α) {a b:α} (ha:a∈s) (hb:b∈s) : a=b := by
  let h:Terminates s:=⟨⟨a,ha⟩⟩
  exact (getEqPA c s h ha).symm.trans (getEqPA c s h hb)
theorem thinkMemCF {α:Type u} (s:Computation α) {a:α} (h:a∈s) : a∈think s := let ⟨n,e⟩:=h;⟨n+1,e⟩
theorem ofThinkMemCF {α:Type u} (s:Computation α) {a:α} (h:a∈think s) : a∈s := by
  obtain ⟨n,e⟩:=h
  cases n with
  | zero=>nomatch e
  | succ n=>exact ⟨n,e⟩
theorem thinkTermCF {α:Type u} (s:Computation α) (h:Terminates s) : Terminates (think s) :=
  let ⟨⟨a,ha⟩⟩:=h;⟨⟨a,thinkMemCF s ha⟩⟩
theorem pureTermCF {α:Type u} (a:α) : Terminates (Computation.pure a) := ⟨⟨a,0,rfl⟩⟩
theorem lengthPurePA (c:Cert) {α:Type u} (a:α) : lengthCF (Computation.pure a) (pureTermCF a)=0 :=
  (@Peanlib.NatFindPA.eqZero c (marked (Computation.pure a)) (markDec _) (existsMarkerCF _ (pureTermCF a))).mpr rfl
theorem lengthThinkPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : lengthCF (think s) (thinkTermCF s h)=lengthCF s h+1 := by
  apply (markerEqPA c _ _ _).mpr
  refine ⟨markerSpecPA c s h,?_⟩
  intro n hn
  cases n with
  | zero=>intro e;nomatch e
  | succ n=>exact markerMinPA c s h n (Nat.le_of_succ_le_succ hn)
theorem getThinkPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) :getCF c (think s) (thinkTermCF s h)=getCF c s h :=
  getEqPA c _ _ (thinkMemCF s (getMemPA c s h))
theorem getPurePA (c:Cert) {α:Type u} (a:α) : getCF c (Computation.pure a) (pureTermCF a)=a :=
  getEqPA c _ _ (show a∈Computation.pure a from ⟨0,rfl⟩)
end Peanlib.ComputationLength

namespace Peanlib.ComputationResults
open Computation Peanlib.ComputationLength Peanlib.FinPredicate
universe u
def resultsCF {α:Type u} (s:Computation α) (a:α) (n:Nat) : Prop :=
  ∃ h:a∈s,lengthCF s (show Terminates s from ⟨⟨a,h⟩⟩)=n
theorem resultTermCF {α:Type u} {s:Computation α} {a:α} {n:Nat} (h:resultsCF s a n) : Terminates s :=
  let ⟨e,_⟩:=h;⟨⟨a,e⟩⟩
theorem resultGetPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : resultsCF s (getCF c s h) (lengthCF s h) :=
  ⟨getMemPA c s h,rfl⟩
theorem resultPurePA (c:Cert) {α:Type u} (a:α) : resultsCF (Computation.pure a) a 0 :=
  ⟨⟨0,rfl⟩,lengthPurePA c a⟩
theorem resultValUniquePA (c:Cert) {α:Type u} {s:Computation α} {a b:α} {m n:Nat} (ha:resultsCF s a m) (hb:resultsCF s b n) : a=b :=
  by obtain ⟨ha,_⟩:=ha;obtain ⟨hb,_⟩:=hb;exact memUniquePA c s ha hb
theorem resultThinkPA (c:Cert) {α:Type u} {s:Computation α} {a:α} {n:Nat} (h:resultsCF s a n) : resultsCF (think s) a (n+1) := by
  obtain ⟨hm,hl⟩:=h
  let ht:Terminates s:=⟨⟨a,hm⟩⟩
  exact ⟨thinkMemCF s hm,(lengthThinkPA c s ht).trans (congrArg (fun k=>k+1) hl)⟩
theorem ofResultThinkPA (c:Cert) {α:Type u} {s:Computation α} {a:α} {n:Nat} (h:resultsCF (think s) a n) : ∃ m,resultsCF s a m∧n=m+1 := by
  obtain ⟨hm,hl⟩:=h
  let hs:=ofThinkMemCF s hm
  let ht:Terminates s:=⟨⟨a,hs⟩⟩
  exact ⟨lengthCF s ht,⟨hs,rfl⟩,hl.symm.trans (lengthThinkPA c s ht)⟩
theorem resultThinkIffPA (c:Cert) {α:Type u} {s:Computation α} {a:α} {n:Nat} : resultsCF (think s) a (n+1)↔resultsCF s a n := by
  refine ⟨?_,resultThinkPA c⟩
  intro h
  obtain ⟨m,hr,e⟩:=ofResultThinkPA c h
  exact (Nat.succ.inj e).symm ▸ hr
theorem thinkNMemCF {α:Type u} (s:Computation α) (n:Nat) {a:α} (h:a∈s) : a∈thinkN s n := by
  induction n with
  | zero=>exact h
  | succ n ih=>exact thinkMemCF _ ih
theorem thinkNTermCF {α:Type u} (s:Computation α) (h:Terminates s) (n:Nat) : Terminates (thinkN s n) :=
  let ⟨⟨a,ha⟩⟩:=h;⟨⟨a,thinkNMemCF s n ha⟩⟩
theorem lengthThinkNPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) (n:Nat) : lengthCF (thinkN s n) (thinkNTermCF s h n)=lengthCF s h+n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact (lengthThinkPA c (thinkN s n) (thinkNTermCF s h n)).trans (congrArg (fun k=>k+1) ih)
theorem getThinkNPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) (n:Nat) : getCF c (thinkN s n) (thinkNTermCF s h n)=getCF c s h :=
  getEqPA c _ _ (thinkNMemCF s n (getMemPA c s h))
theorem resultThinkNPA (c:Cert) {α:Type u} {s:Computation α} {a:α} {m:Nat} (n:Nat) (h:resultsCF s a m) : resultsCF (thinkN s n) a (m+n) := by
  obtain ⟨hm,hl⟩:=h
  exact ⟨thinkNMemCF s n hm,(lengthThinkNPA c s (show Terminates s from ⟨⟨a,hm⟩⟩) n).trans (congrArg (fun k=>k+n) hl)⟩
theorem resultThinkNPurePA (c:Cert) {α:Type u} (a:α) (n:Nat) : resultsCF (thinkN (Computation.pure a) n) a n :=
  by have h:=resultThinkNPA c n (resultPurePA c a);rw [Nat.zero_add] at h;exact h
end Peanlib.ComputationResults

namespace Peanlib.ComputationBindCore
open Computation Peanlib.ComputationLength
universe u v
def emit {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) := (Computation.Corec.f f o).1
def advance {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) := (Computation.Corec.f f o).2
def trace {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) (n:Nat) := emit f (Stream'.iterate (advance f) o n)
theorem iterShiftCF {α:Type u} (g:α → α) (x:α) (n:Nat) : Stream'.iterate g x (n+1)=Stream'.iterate g (g x) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg g ih
theorem traceShiftCF {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) (n:Nat) :
    trace f o (n+1)=trace f (advance f o) n := congrArg (emit f) (iterShiftCF (advance f) o n)
theorem nextStableCF {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) {a:α} (h:emit f o=some a) : emit f (advance f o)=some a := by
  cases o with
  | inl x=>exact h
  | inr b=>
    cases e:f b with
    | inl x=>
      have hx:some x=some a:=by simpa only [emit,Computation.Corec.f,e] using h
      have he:advance f (Sum.inr b)=Sum.inl x:=e
      rw [he]
      exact hx
    | inr t=>
      have hx:none=some a:=by simpa only [emit,Computation.Corec.f,e] using h
      nomatch hx
theorem traceStableCF {α:Type u} {β:Type v} (f:β → α⊕β) (o:α⊕β) (n:Nat) {a:α}
    (h:trace f o n=some a) : trace f o (n+1)=some a :=
  nextStableCF f (Stream'.iterate (advance f) o n) h
def corecCF {α:Type u} {β:Type v} (f:β → α⊕β) (b:β) : Computation α :=
  ⟨Stream'.corec' (Computation.Corec.f f) (Sum.inr b),fun n _a h=>traceStableCF f (Sum.inr b) n h⟩
def bindCF {α:Type u} {β:Type v} (s:Computation α) (f:α → Computation β) : Computation β :=
  corecCF (Computation.Bind.f f) (Sum.inl s)
theorem traceInlCF {α:Type u} {β:Type v} (f:β → α⊕β) (a:α) (n:Nat) : trace f (Sum.inl a) n=some a := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact (traceShiftCF f _ n).trans ih
theorem traceEqualCF {α:Type u} {β:Type v} (f:β → α⊕β) (x y:α⊕β) (h:Computation.Corec.f f x=Computation.Corec.f f y) (n:Nat) :
    trace f x n=trace f y n := by
  cases n with
  | zero=>exact congrArg Prod.fst h
  | succ n=>rw [traceShiftCF,traceShiftCF,show advance f x=advance f y from congrArg Prod.snd h]
theorem rightReadCF {α:Type u} {β:Type v} (f:α → Computation β) (s:Computation β) (n:Nat) :
    trace (Computation.Bind.f f) (Sum.inr (Sum.inr s)) n=s.val n := by
  induction n generalizing s with
  | zero=>
    change emit (Computation.Bind.f f) (Sum.inr (Sum.inr s))=s.val 0
    cases e:s.val 0 <;> simp only [emit,Computation.Corec.f,Computation.Bind.f,Computation.destruct,Computation.Bind.g,e,-eq_self] <;> rfl
  | succ n ih=>
    rw [traceShiftCF]
    cases e:s.val 0 with
    | none=>
      have he:advance (Computation.Bind.f f) (Sum.inr (Sum.inr s))=Sum.inr (Sum.inr s.tail) := by
        simp only [advance,Computation.Corec.f,Computation.Bind.f,Computation.destruct,Computation.Bind.g,e,-eq_self] <;> rfl
      rw [he,ih]
      rfl
    | some a=>
      have he:advance (Computation.Bind.f f) (Sum.inr (Sum.inr s))=Sum.inl a := by
        simp only [advance,Computation.Corec.f,Computation.Bind.f,Computation.destruct,Computation.Bind.g,e,-eq_self] <;> rfl
      rw [he,traceInlCF]
      exact (stableCF s (Nat.zero_le _) e).symm
theorem bindHeadNoneCF {α:Type u} {β:Type v} (f:α → Computation β) (s:Computation α) (h:s.val 0=none) :
    (bindCF s f).val 0=none := by
  change emit (Computation.Bind.f f) (Sum.inr (Sum.inl s))=none
  simp only [emit,Computation.Corec.f,Computation.Bind.f,Computation.destruct,h,-eq_self] <;> rfl
theorem bindStepNoneCF {α:Type u} {β:Type v} (f:α → Computation β) (s:Computation α) (h:s.val 0=none) (n:Nat) :
    (bindCF s f).val (n+1)=(bindCF s.tail f).val n := by
  change trace (Computation.Bind.f f) (Sum.inr (Sum.inl s)) (n+1)=trace (Computation.Bind.f f) (Sum.inr (Sum.inl s.tail)) n
  rw [traceShiftCF]
  have he:advance (Computation.Bind.f f) (Sum.inr (Sum.inl s))=Sum.inr (Sum.inl s.tail) := by
    simp only [advance,Computation.Corec.f,Computation.Bind.f,Computation.destruct,h,-eq_self] <;> rfl
  rw [he]
theorem bindSomeCF {α:Type u} {β:Type v} (f:α → Computation β) (s:Computation α) {a:α} (h:s.val 0=some a) (n:Nat) :
    (bindCF s f).val n=(f a).val n := by
  change trace (Computation.Bind.f f) (Sum.inr (Sum.inl s)) n=(f a).val n
  refine (traceEqualCF (Computation.Bind.f f) _ (Sum.inr (Sum.inr (f a))) ?_ n).trans (rightReadCF f (f a) n)
  simp only [Computation.Corec.f,Computation.Bind.f,Computation.destruct,Computation.Bind.g,h,-eq_self] <;> rfl
end Peanlib.ComputationBindCore

namespace Peanlib.ComputationBindResults
open Computation Peanlib.ComputationLength Peanlib.ComputationResults Peanlib.ComputationBindCore Peanlib.FinPredicate
universe u v
theorem resultReadPA (c:Cert) {α:Type u} {s:Computation α} {a:α} {n:Nat} (h:resultsCF s a n) :
    s.val n=some a∧∀ m<n,s.val m=none := by
  obtain ⟨hm,hl⟩:=h
  let ht:Terminates s:=⟨⟨a,hm⟩⟩
  have ha:=getEqPA c s ht hm
  have he:=getAtPA c s ht
  change lengthCF s ht=n at hl
  rw [ha,hl] at he
  refine ⟨he.symm,?_⟩
  intro m hm
  have bad:=markerMinPA c s ht m (hl ▸ hm)
  cases e:s.val m with
  | none=>rfl
  | some x=>exact False.elim (bad (by change (s.val m).isSome=true;rw [e];rfl))
theorem resultFromReadPA (c:Cert) {α:Type u} {s:Computation α} {a:α} {n:Nat}
    (h:s.val n=some a) (hpre:∀ m<n,s.val m=none) : resultsCF s a n := by
  let hm:a∈s:=⟨n,h.symm⟩
  let ht:Terminates s:=⟨⟨a,hm⟩⟩
  refine ⟨hm,(markerEqPA c s ht n).mpr ⟨?_,?_⟩⟩
  · change (s.val n).isSome=true;rw [h];rfl
  · intro m hm
    change ¬(s.val m).isSome=true
    rw [hpre m hm]
    intro e;nomatch e
theorem resultTailPA (c:Cert) {α:Type u} {s:Computation α} {a:α} {n:Nat} (h:resultsCF s a (n+1)) : resultsCF s.tail a n := by
  obtain ⟨he,hpre⟩:=resultReadPA c h
  exact resultFromReadPA c he (fun m hm=>hpre (m+1) (Nat.succ_lt_succ hm))
theorem resultStepPA (c:Cert) {α:Type u} {s:Computation α} {a:α} {n:Nat} (h:s.val 0=none) (hr:resultsCF s.tail a n) : resultsCF s a (n+1) := by
  obtain ⟨he,hpre⟩:=resultReadPA c hr
  refine resultFromReadPA c he ?_
  intro m hm
  cases m with
  | zero=>exact h
  | succ m=>exact hpre m (Nat.le_of_succ_le_succ hm)
theorem resultBindPA (c:Cert) {α:Type u} {β:Type v} {s:Computation α} {f:α → Computation β} {a:α} {b:β} {m n:Nat}
    (h1:resultsCF s a m) (h2:resultsCF (f a) b n) : resultsCF (bindCF s f) b (n+m) := by
  induction m generalizing s with
  | zero=>
    obtain ⟨he,_⟩:=resultReadPA c h1
    obtain ⟨hb,hpre⟩:=resultReadPA c h2
    exact resultFromReadPA c ((bindSomeCF f s he n).trans hb) (fun j hj=>(bindSomeCF f s he j).trans (hpre j hj))
  | succ m ih=>
    obtain ⟨_,hpre⟩:=resultReadPA c h1
    have h0:=hpre 0 (Nat.succ_pos _)
    have hr:=ih (resultTailPA c h1)
    obtain ⟨he,hp⟩:=resultReadPA c hr
    exact resultFromReadPA c ((bindStepNoneCF f s h0 (n+m)).trans he) (fun j hj=>by
      cases j with
      | zero=>exact bindHeadNoneCF f s h0
      | succ j=>exact (bindStepNoneCF f s h0 j).trans (hp j (Nat.le_of_succ_le_succ hj)))
theorem ofResultBindPA (c:Cert) {α:Type u} {β:Type v} {s:Computation α} {f:α → Computation β} {b:β} {k:Nat}
    (h:resultsCF (bindCF s f) b k) : ∃ a m n,resultsCF s a m∧resultsCF (f a) b n∧k=n+m := by
  induction k generalizing s with
  | zero=>
    obtain ⟨he,_⟩:=resultReadPA c h
    cases e:s.val 0 with
    | none=>rw [bindHeadNoneCF f s e] at he;nomatch he
    | some a=>
      have hr:resultsCF s a 0:=resultFromReadPA c e (fun j hj=>False.elim (Nat.not_lt_zero j hj))
      have hb:resultsCF (f a) b 0:=resultFromReadPA c ((bindSomeCF f s e 0).symm.trans he) (fun j hj=>False.elim (Nat.not_lt_zero j hj))
      exact ⟨a,0,0,hr,hb,rfl⟩
  | succ k ih=>
    obtain ⟨he,hp⟩:=resultReadPA c h
    cases e:s.val 0 with
    | some a=>
      have hr:resultsCF s a 0:=resultFromReadPA c e (fun j hj=>False.elim (Nat.not_lt_zero j hj))
      have hb:resultsCF (f a) b (k+1):=resultFromReadPA c ((bindSomeCF f s e _).symm.trans he) (fun j hj=>(bindSomeCF f s e _).symm.trans (hp j hj))
      exact ⟨a,0,k+1,hr,hb,rfl⟩
    | none=>
      have ht:resultsCF (bindCF s.tail f) b k:=resultFromReadPA c ((bindStepNoneCF f s e k).symm.trans he) (fun j hj=>(bindStepNoneCF f s e j).symm.trans (hp (j+1) (Nat.succ_lt_succ hj)))
      obtain ⟨a,m,n,ha,hb,ek⟩:=ih ht
      exact ⟨a,m+1,n,resultStepPA c e ha,hb,congrArg Nat.succ ek⟩
theorem memBindPA (c:Cert) {α:Type u} {β:Type v} {s:Computation α} {f:α → Computation β} {a:α} {b:β}
    (ha:a∈s) (hb:b∈f a) : b∈bindCF s f := by
  have hr:=resultBindPA c (show resultsCF s a (lengthCF s ⟨⟨a,ha⟩⟩) from ⟨ha,rfl⟩)
      (show resultsCF (f a) b (lengthCF (f a) ⟨⟨b,hb⟩⟩) from ⟨hb,rfl⟩)
  obtain ⟨hm,_⟩:=hr
  exact hm
theorem memOfBindPA (c:Cert) {α:Type u} {β:Type v} {s:Computation α} {f:α → Computation β} {b:β}
    (h:b∈bindCF s f) : ∃ a∈s,b∈f a := by
  obtain ⟨a,m,n,ha,hb,_⟩:=ofResultBindPA c (show resultsCF (bindCF s f) b (lengthCF (bindCF s f) ⟨⟨b,h⟩⟩) from ⟨h,rfl⟩)
  obtain ⟨hma,_⟩:=ha
  obtain ⟨hmb,_⟩:=hb
  exact ⟨a,hma,hmb⟩
theorem bindTermPA (c:Cert) {α:Type u} {β:Type v} (s:Computation α) (f:α → Computation β) (hs:Terminates s)
    (hf:Terminates (f (getCF c s hs))) : Terminates (bindCF s f) :=
  let ⟨⟨b,hb⟩⟩:=hf;⟨⟨b,memBindPA c (getMemPA c s hs) hb⟩⟩
theorem getBindPA (c:Cert) {α:Type u} {β:Type v} (s:Computation α) (f:α → Computation β) (hs:Terminates s)
    (hf:Terminates (f (getCF c s hs))) : getCF c (bindCF s f) (bindTermPA c s f hs hf)=getCF c (f (getCF c s hs)) hf :=
  getEqPA c _ _ (memBindPA c (getMemPA c s hs) (getMemPA c _ hf))
theorem lengthBindPA (c:Cert) {α:Type u} {β:Type v} (s:Computation α) (f:α → Computation β) (hs:Terminates s)
    (hf:Terminates (f (getCF c s hs))) : lengthCF (bindCF s f) (bindTermPA c s f hs hf)=lengthCF (f (getCF c s hs)) hf+lengthCF s hs := by
  obtain ⟨_,h⟩:=resultBindPA c (resultGetPA c s hs) (resultGetPA c _ hf)
  exact h
end Peanlib.ComputationBindResults

namespace Peanlib.ComputationRelation
open Computation Peanlib.ComputationLength Peanlib.ComputationResults Peanlib.ComputationBindCore Peanlib.ComputationBindResults Peanlib.FinPredicate
universe u v w x
theorem promisesPA (c:Cert) {α:Type u} {s:Computation α} {a:α} (h:a∈s) : Promises s a := fun _ hb=>memUniquePA c s h hb
theorem getPromisesPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) : Promises s (getCF c s h) := fun _ hb=>getEqPA c s h hb
theorem getEqPromisesPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) {a:α} (hp:Promises s a) : getCF c s h=a :=
  (hp (getMemPA c s h)).symm
theorem memOfGetEqPA (c:Cert) {α:Type u} (s:Computation α) (h:Terminates s) {a:α} (e:getCF c s h=a) : a∈s :=
  e ▸ getMemPA c s h
theorem eqPureMemPA (c:Cert) {α:Type u} {a b:α} (h:b∈Computation.pure a) : b=a :=
  memUniquePA c _ h (show a∈Computation.pure a from ⟨0,rfl⟩)
theorem memPureIffPA (c:Cert) {α:Type u} (a b:α) : a∈Computation.pure b↔a=b :=
  ⟨eqPureMemPA c,fun e=>e.symm ▸ (show b∈Computation.pure b from ⟨0,rfl⟩)⟩
theorem equivOfMemPA (c:Cert) {α:Type u} {s t:Computation α} {a:α} (hs:a∈s) (ht:a∈t) : Computation.Equiv s t := by
  intro b
  exact ⟨fun h=>(memUniquePA c s h hs).symm ▸ ht,fun h=>(memUniquePA c t h ht).symm ▸ hs⟩
theorem equivPurePA (c:Cert) {α:Type u} {s:Computation α} {a:α} (h:a∈s) : Computation.Equiv s (Computation.pure a) :=
  equivOfMemPA c h (show a∈Computation.pure a from ⟨0,rfl⟩)
theorem getEquivPA (c:Cert) {α:Type u} {s t:Computation α} (e:Computation.Equiv s t) (hs:Terminates s) (ht:Terminates t) : getCF c s hs=getCF c t ht :=
  getEqPA c s hs ((e _).mpr (getMemPA c t ht))
theorem relOfLiftPA (c:Cert) {α:Type u} {β:Type v} {R:α → β → Prop} {s:Computation α} {t:Computation β} (e:LiftRel R s t) {a:α} {b:β} (ha:a∈s) (hb:b∈t) : R a b := by
  obtain ⟨b',hb',r⟩:=e.1 ha
  exact memUniquePA c t hb' hb ▸ r
theorem liftOfMemPA (c:Cert) {α:Type u} {β:Type v} {R:α → β → Prop} {s:Computation α} {t:Computation β} {a:α} {b:β} (ha:a∈s) (hb:b∈t) (h:R a b) : LiftRel R s t :=
  ⟨fun ha'=>⟨b,hb,memUniquePA c s ha ha' ▸ h⟩,fun hb'=>⟨a,ha,memUniquePA c t hb hb' ▸ h⟩⟩
theorem liftPureLeftPA (c:Cert) {α:Type u} {β:Type v} (R:α → β → Prop) (a:α) (t:Computation β) :
    LiftRel R (Computation.pure a) t↔∃ b,b∈t∧R a b :=
  ⟨fun h=>h.1 (show a∈Computation.pure a from ⟨0,rfl⟩),fun ⟨b,hb,r⟩=>liftOfMemPA c (show a∈Computation.pure a from ⟨0,rfl⟩) hb r⟩
theorem liftPureRightPA (c:Cert) {α:Type u} {β:Type v} (R:α → β → Prop) (s:Computation α) (b:β) :
    LiftRel R s (Computation.pure b)↔∃ a,a∈s∧R a b :=
  ⟨fun h=>h.2 (show b∈Computation.pure b from ⟨0,rfl⟩),fun ⟨a,ha,r⟩=>liftOfMemPA c ha (show b∈Computation.pure b from ⟨0,rfl⟩) r⟩
theorem liftPurePA (c:Cert) {α:Type u} {β:Type v} (R:α → β → Prop) (a:α) (b:β) :
    LiftRel R (Computation.pure a) (Computation.pure b)↔R a b :=
  ⟨fun h=>relOfLiftPA c h (show a∈Computation.pure a from ⟨0,rfl⟩) (show b∈Computation.pure b from ⟨0,rfl⟩),
    fun h=>liftOfMemPA c (show a∈Computation.pure a from ⟨0,rfl⟩) (show b∈Computation.pure b from ⟨0,rfl⟩) h⟩
theorem liftBindPA (c:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type x}
    (R:α → β → Prop) (S:γ → δ → Prop) {s:Computation α} {t:Computation β}
    {f:α → Computation γ} {g:β → Computation δ} (h:LiftRel R s t)
    (hfg:∀ {a b},R a b → LiftRel S (f a) (g b)) : LiftRel S (bindCF s f) (bindCF t g) := by
  constructor
  · intro y hy
    obtain ⟨a,ha,hya⟩:=memOfBindPA c hy
    obtain ⟨b,hb,r⟩:=h.1 ha
    obtain ⟨z,hz,sr⟩:=(hfg r).1 hya
    exact ⟨z,memBindPA c hb hz,sr⟩
  · intro z hz
    obtain ⟨b,hb,hzb⟩:=memOfBindPA c hz
    obtain ⟨a,ha,r⟩:=h.2 hb
    obtain ⟨y,hy,sr⟩:=(hfg r).2 hzb
    exact ⟨y,memBindPA c ha hy,sr⟩
theorem bindCongrPA (c:Cert) {α:Type u} {β:Type v} {s t:Computation α} {f g:α → Computation β}
    (h:Computation.Equiv s t) (hf:∀ a,Computation.Equiv (f a) (g a)) : Computation.Equiv (bindCF s f) (bindCF t g) := by
  intro b
  constructor
  · intro hb
    obtain ⟨a,ha,hab⟩:=memOfBindPA c hb
    exact memBindPA c ((h a).mp ha) ((hf a b).mp hab)
  · intro hb
    obtain ⟨a,ha,hab⟩:=memOfBindPA c hb
    exact memBindPA c ((h a).mpr ha) ((hf a b).mpr hab)
theorem bindPromisesPA (c:Cert) {α:Type u} {β:Type v} {s:Computation α} {f:α → Computation β} {a:α} {b:β}
    (ha:Promises s a) (hb:Promises (f a) b) : Promises (bindCF s f) b := by
  intro b' h
  obtain ⟨a',ha',hb'⟩:=memOfBindPA c h
  exact hb ((ha ha').symm ▸ hb')
end Peanlib.ComputationRelation

universe u v w x
open Computation Peanlib.ComputationLength Peanlib.ComputationResults Peanlib.ComputationBindCore Peanlib.ComputationBindResults Peanlib.ComputationRelation

namespace Peanlib.ScopeListSum
theorem scopeExact_comp_rel_471041e256e4c140 : type_of% @Computation.mem_promises := by
  intro α s a h
  exact promisesPA Replay.exportedNegative h

theorem scopeExact_comp_rel_c9a15ed499518f52 : ∀ {α:Type u} (s:Computation α) [h:Terminates s],Promises s (getCF Replay.exportedNegative s h) := by
  intro α s h
  exact getPromisesPA Replay.exportedNegative s h

theorem scopeExact_comp_rel_8f37a0096a060421 : ∀ {α:Type u} (s:Computation α) [h:Terminates s] {a:α},Promises s a→getCF Replay.exportedNegative s h=a := by
  intro α s h a hp
  exact getEqPromisesPA Replay.exportedNegative s h hp

theorem scopeExact_comp_rel_a0fa419f096eb01b : ∀ {α:Type u} (s:Computation α) [h:Terminates s] {a:α},getCF Replay.exportedNegative s h=a→a∈s := by
  intro α s h a he
  exact memOfGetEqPA Replay.exportedNegative s h he

theorem scopeExact_comp_rel_2163d9c3e7fa2e73 : type_of% @Computation.eq_of_pure_mem := by
  intro α a b h
  exact eqPureMemPA Replay.exportedNegative h

theorem scopeExact_comp_rel_da86b422cc051cda : type_of% @Computation.mem_pure_iff := by
  intro α a b
  exact memPureIffPA Replay.exportedNegative a b

theorem scopeExact_comp_rel_11921f919f6d00bc : type_of% @Computation.equiv_of_mem := by
  intro α s t a hs ht
  exact equivOfMemPA Replay.exportedNegative hs ht

theorem scopeExact_comp_rel_b3f8944945edfa38 : type_of% @Computation.equiv_pure_of_mem := by
  intro α s a h
  exact equivPurePA Replay.exportedNegative h

theorem scopeExact_comp_rel_9efb5214d7fd259e : ∀ {α:Type u} {s t:Computation α} (e:Computation.Equiv s t) [hs:Terminates s] [ht:Terminates t],getCF Replay.exportedNegative s hs=getCF Replay.exportedNegative t ht := by
  intro α s t e hs ht
  exact getEquivPA Replay.exportedNegative e hs ht

theorem scopeExact_comp_rel_c230322668de9519 : type_of% @Computation.rel_of_liftRel := by
  intro α β R s t e a b ha hb
  exact relOfLiftPA Replay.exportedNegative e ha hb

theorem scopeExact_comp_rel_e4c5afe5f33e9ca9 : type_of% @Computation.liftRel_of_mem := by
  intro α β R a b s t ha hb h
  exact liftOfMemPA Replay.exportedNegative ha hb h

theorem scopeExact_comp_rel_91a0887e19e88c71 : type_of% @Computation.liftRel_pure_left := by
  intro α β R a t
  exact liftPureLeftPA Replay.exportedNegative R a t

theorem scopeExact_comp_rel_e49d251edeecd9c6 : type_of% @Computation.liftRel_pure_right := by
  intro α β R s b
  exact liftPureRightPA Replay.exportedNegative R s b

theorem scopeExact_comp_rel_e5c1782994a93895 : type_of% @Computation.liftRel_pure := by
  intro α β R a b
  exact liftPurePA Replay.exportedNegative R a b

theorem scopeExact_comp_rel_5ac00de9a906a43d : ∀ {α:Type u} {β:Type v} {s t:Computation α} {f g:α→Computation β},Computation.Equiv s t→(∀ a,Computation.Equiv (f a) (g a))→Computation.Equiv (bindCF s f) (bindCF t g) := by
  intro α β s t f g h hf
  exact bindCongrPA Replay.exportedNegative h hf

theorem scopeExact_comp_rel_e7fa6904d015b288 : ∀ {α:Type u} {β:Type v} {s:Computation α} {f:α→Computation β} {a:α} {b:β},Promises s a→Promises (f a) b→Promises (bindCF s f) b := by
  intro α β s f a b ha hb
  exact bindPromisesPA Replay.exportedNegative ha hb

theorem scopeExact_comp_rel_4ae1e9e262994b2b : ∀ {α:Type u} {β:Type v} {γ:Type w} {δ:Type x} (R:α→β→Prop) (S:γ→δ→Prop) {s:Computation α} {t:Computation β} {f:α→Computation γ} {g:β→Computation δ},LiftRel R s t→(∀ {a b},R a b→LiftRel S (f a) (g b))→LiftRel S (bindCF s f) (bindCF t g) := by
  intro α β γ δ R S s t f g h hfg
  exact liftBindPA Replay.exportedNegative R S h hfg

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_471041e256e4c140
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_c9a15ed499518f52
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_8f37a0096a060421
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_a0fa419f096eb01b
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_2163d9c3e7fa2e73
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_da86b422cc051cda
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_11921f919f6d00bc
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_b3f8944945edfa38
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_9efb5214d7fd259e
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_c230322668de9519
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_e4c5afe5f33e9ca9
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_91a0887e19e88c71
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_e49d251edeecd9c6
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_e5c1782994a93895
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_5ac00de9a906a43d
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_e7fa6904d015b288
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_4ae1e9e262994b2b

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Computation.mem_promises
  let proof := `Peanlib.ScopeListSum.scopeExact_comp_rel_471041e256e4c140
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_471041e256e4c140

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Computation.get_promises
  let proof := `Peanlib.ScopeListSum.scopeExact_comp_rel_c9a15ed499518f52
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_c9a15ed499518f52

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Computation.get_eq_of_promises
  let proof := `Peanlib.ScopeListSum.scopeExact_comp_rel_8f37a0096a060421
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_8f37a0096a060421

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Computation.mem_of_get_eq
  let proof := `Peanlib.ScopeListSum.scopeExact_comp_rel_a0fa419f096eb01b
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_a0fa419f096eb01b

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Computation.eq_of_pure_mem
  let proof := `Peanlib.ScopeListSum.scopeExact_comp_rel_2163d9c3e7fa2e73
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_2163d9c3e7fa2e73

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Computation.mem_pure_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_comp_rel_da86b422cc051cda
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_da86b422cc051cda

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Computation.equiv_of_mem
  let proof := `Peanlib.ScopeListSum.scopeExact_comp_rel_11921f919f6d00bc
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_11921f919f6d00bc

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Computation.equiv_pure_of_mem
  let proof := `Peanlib.ScopeListSum.scopeExact_comp_rel_b3f8944945edfa38
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_b3f8944945edfa38

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Computation.get_equiv
  let proof := `Peanlib.ScopeListSum.scopeExact_comp_rel_9efb5214d7fd259e
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_9efb5214d7fd259e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Computation.rel_of_liftRel
  let proof := `Peanlib.ScopeListSum.scopeExact_comp_rel_c230322668de9519
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_c230322668de9519

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Computation.liftRel_of_mem
  let proof := `Peanlib.ScopeListSum.scopeExact_comp_rel_e4c5afe5f33e9ca9
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_e4c5afe5f33e9ca9

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Computation.liftRel_pure_left
  let proof := `Peanlib.ScopeListSum.scopeExact_comp_rel_91a0887e19e88c71
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_91a0887e19e88c71

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Computation.liftRel_pure_right
  let proof := `Peanlib.ScopeListSum.scopeExact_comp_rel_e49d251edeecd9c6
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_e49d251edeecd9c6

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Computation.liftRel_pure
  let proof := `Peanlib.ScopeListSum.scopeExact_comp_rel_e5c1782994a93895
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_e5c1782994a93895

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Computation.bind_congr
  let proof := `Peanlib.ScopeListSum.scopeExact_comp_rel_5ac00de9a906a43d
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_5ac00de9a906a43d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Computation.bind_promises
  let proof := `Peanlib.ScopeListSum.scopeExact_comp_rel_e7fa6904d015b288
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_e7fa6904d015b288

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Computation.liftRel_bind
  let proof := `Peanlib.ScopeListSum.scopeExact_comp_rel_4ae1e9e262994b2b
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_comp_rel_4ae1e9e262994b2b
