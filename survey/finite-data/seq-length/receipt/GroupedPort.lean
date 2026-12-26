import Lean.Util.CollectAxioms
import Mathlib.Data.Seq.Basic
import Replay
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

namespace Peanlib.SeqLength
open Stream' Stream'.Seq Peanlib.FinPredicate Peanlib.NatFindClean Peanlib.NatFindPA
universe u v

def termDecCF {α:Type u} (s:Seq α) (n:Nat) : Decidable (s.TerminatedAt n) :=
  decidable_of_iff' ((s.get? n).isNone=true) (by
    change (s.get? n=none)↔((s.get? n).isNone=true)
    cases s.get? n with
    | none=>exact ⟨fun _=>rfl,fun _=>rfl⟩
    | some a=>exact ⟨fun h=>(nomatch h),fun h=>(nomatch h)⟩)

noncomputable def seqLengthCF {α:Type u} (s:Seq α) (h:s.Terminates) : Nat := @Peanlib.NatFindClean.find s.TerminatedAt (termDecCF s) h

theorem lengthSpecPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) : s.TerminatedAt (seqLengthCF s h) :=
  @Peanlib.NatFindPA.spec c s.TerminatedAt (termDecCF s) h

theorem lengthMinPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat) (hn:n<seqLengthCF s h) : ¬s.TerminatedAt n :=
  @Peanlib.NatFindPA.min c s.TerminatedAt (termDecCF s) h n hn

theorem lengthBoundPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat) (hn:s.TerminatedAt n) : seqLengthCF s h≤n :=
  @Peanlib.NatFindPA.leOfPos c s.TerminatedAt (termDecCF s) h n hn

theorem lengthEqPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat) : seqLengthCF s h=n ↔ s.TerminatedAt n ∧ ∀ m<n,¬s.TerminatedAt m :=
  @Peanlib.NatFindPA.eqIff c s.TerminatedAt (termDecCF s) h n

theorem stableCF {α:Type u} (s:Seq α) {m n:Nat} (h:m≤n) (e:s.TerminatedAt m) : s.TerminatedAt n := by
  induction h with
  | refl=>exact e
  | step _ ih=>exact s.2 ih

theorem nilTermCF (α:Type u) : (Stream'.Seq.nil:Seq α).Terminates := ⟨0,rfl⟩

theorem lengthNilPA (c:Cert) (α:Type u) : seqLengthCF (Stream'.Seq.nil:Seq α) (nilTermCF α)=0 :=
  (@Peanlib.NatFindPA.eqZero c (Stream'.Seq.nil:Seq α).TerminatedAt (termDecCF _) (nilTermCF α)).mpr rfl

theorem consTermCF {α:Type u} (a:α) (s:Seq α) (h:s.Terminates) : (Stream'.Seq.cons a s).Terminates :=
  let ⟨n,e⟩:=h;⟨n+1,e⟩

theorem lengthConsPA (c:Cert) {α:Type u} (a:α) (s:Seq α) (h:s.Terminates) : seqLengthCF (Stream'.Seq.cons a s) (consTermCF a s h)=seqLengthCF s h+1 := by
  apply (lengthEqPA c _ _ _).mpr
  refine ⟨lengthSpecPA c s h,?_⟩
  intro n hn
  cases n with
  | zero=>intro g;nomatch g
  | succ n=>exact lengthMinPA c s h n (Nat.le_of_succ_le_succ hn)

theorem termConsIffPA (c:Cert) {α:Type u} (a:α) (s:Seq α) : (Stream'.Seq.cons a s).Terminates↔s.Terminates := by
  constructor
  · intro h
    have e:=lengthSpecPA c (Stream'.Seq.cons a s) h
    cases q:seqLengthCF (Stream'.Seq.cons a s) h with
    | zero=>rw [q] at e;nomatch e
    | succ n=>rw [q] at e;exact ⟨n,e⟩
  · exact consTermCF a s

theorem leLengthTermPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat) : seqLengthCF s h≤n↔s.TerminatedAt n :=
  ⟨fun p=>stableCF s p (lengthSpecPA c s h),lengthBoundPA c s h n⟩

theorem leLengthExistsPA (c:Cert) {α:Type u} (s:Seq α) (n:Nat) : (∃ h:s.Terminates,seqLengthCF s h≤n)↔s.TerminatedAt n :=
  ⟨fun ⟨h,e⟩=>(leLengthTermPA c s h n).mp e,fun t=>⟨⟨n,t⟩,lengthBoundPA c s ⟨n,t⟩ n t⟩⟩

theorem ltLengthPA (c:Cert) {α:Type u} (s:Seq α) (h:s.Terminates) (n:Nat) : n<seqLengthCF s h↔∃ a:α,s.get? n=some a := by
  constructor
  · intro e
    cases hn:s.get? n with
    | none=>exact False.elim (lengthMinPA c s h n e hn)
    | some a=>exact ⟨a,rfl⟩
  · rintro ⟨a,e⟩
    apply Nat.lt_of_not_ge
    intro hb
    have hn: s.get? n=none:=(leLengthTermPA c s h n).mp hb
    rw [e] at hn;nomatch hn

theorem ltLengthAllPA (c:Cert) {α:Type u} (s:Seq α) (n:Nat) : (∀ h:s.Terminates,n<seqLengthCF s h)↔∃ a:α,s.get? n=some a := by
  constructor
  · intro H
    cases e:s.get? n with
    | none=>have h:s.Terminates:=⟨n,e⟩;exact False.elim (lengthMinPA c s h n (H h) e)
    | some a=>exact ⟨a,rfl⟩
  · intro H h;exact (ltLengthPA c s h n).mpr H

theorem nonTermIffPA (c:Cert) {α:Type u} (s:Seq α) : ¬s.Terminates↔∀ n,(s.get? n).isSome := by
  constructor
  · intro h n;cases e:s.get? n with
    | none=>exact False.elim (h ⟨n,e⟩)
    | some a=>rfl
  · intro h ht
    have g:=h (seqLengthCF s ht)
    have e:s.get? (seqLengthCF s ht)=none:=lengthSpecPA c s ht
    rw [e] at g;nomatch g
end Peanlib.SeqLength

universe u
open Stream' Stream'.Seq Peanlib.SeqLength

namespace Peanlib.ScopeListSum
theorem scopeExact_seq_length_9733974ae2feef6f : ∀ {α:Type u},seqLengthCF (Stream'.Seq.nil:Seq α) (nilTermCF α)=0 := by
  intro α
  exact lengthNilPA Replay.exportedNegative α

theorem scopeExact_seq_length_7fab8a743dcd7138 : ∀ {α:Type u} {x:α} {s:Seq α} (h:s.Terminates),seqLengthCF (Stream'.Seq.cons x s) (consTermCF x s h)=seqLengthCF s h+1 := by
  intro α x s h
  exact lengthConsPA Replay.exportedNegative x s h

theorem scopeExact_seq_length_6d73a5b5d46ece33 : type_of% @Stream'.Seq.terminates_cons_iff := by
  intro α x s
  exact termConsIffPA Replay.exportedNegative x s

theorem scopeExact_seq_length_f234b8878255689d : ∀ {α:Type u} {s:Seq α} {n:Nat},(∃ h:s.Terminates,seqLengthCF s h≤n)↔s.TerminatedAt n := by
  intro α s n
  exact leLengthExistsPA Replay.exportedNegative s n

theorem scopeExact_seq_length_45e7358eff220bfe : ∀ {α:Type u} {s:Seq α} {n:Nat} {h:s.Terminates},seqLengthCF s h≤n↔s.TerminatedAt n := by
  intro α s n h
  exact leLengthTermPA Replay.exportedNegative s h n

theorem scopeExact_seq_length_6ba66cbed9107ca2 : ∀ {α:Type u} {s:Seq α} {n:Nat},(∀ h:s.Terminates,n<seqLengthCF s h)↔∃ a:α,s.get? n=some a := by
  intro α s n
  exact ltLengthAllPA Replay.exportedNegative s n

theorem scopeExact_seq_length_f5bc7032e6383659 : ∀ {α:Type u} {s:Seq α} {n:Nat} {h:s.Terminates},n<seqLengthCF s h↔∃ a:α,s.get? n=some a := by
  intro α s n h
  exact ltLengthPA Replay.exportedNegative s h n

theorem scopeExact_seq_length_89ace23c108cd1b0 : type_of% @Stream'.Seq.not_terminates_iff := by
  intro α s
  exact nonTermIffPA Replay.exportedNegative s

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_seq_length_9733974ae2feef6f
#print axioms Peanlib.ScopeListSum.scopeExact_seq_length_7fab8a743dcd7138
#print axioms Peanlib.ScopeListSum.scopeExact_seq_length_6d73a5b5d46ece33
#print axioms Peanlib.ScopeListSum.scopeExact_seq_length_f234b8878255689d
#print axioms Peanlib.ScopeListSum.scopeExact_seq_length_45e7358eff220bfe
#print axioms Peanlib.ScopeListSum.scopeExact_seq_length_6ba66cbed9107ca2
#print axioms Peanlib.ScopeListSum.scopeExact_seq_length_f5bc7032e6383659
#print axioms Peanlib.ScopeListSum.scopeExact_seq_length_89ace23c108cd1b0

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.length_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_length_9733974ae2feef6f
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
#print axioms Peanlib.ScopeListSum.scopeExact_seq_length_9733974ae2feef6f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.length_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_length_7fab8a743dcd7138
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
#print axioms Peanlib.ScopeListSum.scopeExact_seq_length_7fab8a743dcd7138

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.terminates_cons_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_length_6d73a5b5d46ece33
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
#print axioms Peanlib.ScopeListSum.scopeExact_seq_length_6d73a5b5d46ece33

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.length_le_iff'
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_length_f234b8878255689d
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
#print axioms Peanlib.ScopeListSum.scopeExact_seq_length_f234b8878255689d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.length_le_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_length_45e7358eff220bfe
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
#print axioms Peanlib.ScopeListSum.scopeExact_seq_length_45e7358eff220bfe

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.lt_length_iff'
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_length_6ba66cbed9107ca2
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
#print axioms Peanlib.ScopeListSum.scopeExact_seq_length_6ba66cbed9107ca2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.lt_length_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_length_f5bc7032e6383659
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
#print axioms Peanlib.ScopeListSum.scopeExact_seq_length_f5bc7032e6383659

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Stream'.Seq.not_terminates_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_seq_length_89ace23c108cd1b0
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
#print axioms Peanlib.ScopeListSum.scopeExact_seq_length_89ace23c108cd1b0
