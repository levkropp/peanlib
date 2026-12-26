import Lean.Util.CollectAxioms
import Mathlib.Data.Sum.Basic
import Mathlib.Data.Sum.Order
import Replay
namespace Peanlib.FinTableBase

abbrev NEx (P : Nat → Prop) := (∀ x, P x → False) → False
abbrev NPair (P Q : Prop) := (P → Q → False) → False
abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)
abbrev NLt (x y : Nat) := NLe x.succ y
abbrev modulus (b i : Nat) := (i.succ*b).succ
abbrev Cell (a b i x : Nat) := NPair (NLt x (modulus b i)) (NEx fun q => a=q*modulus b i+x)
abbrev Table (a b n : Nat) (f : Nat → Nat) := ∀ i, NLt i n → Cell a b i (f i)
abbrev AppendLaw := ∀ a b n y : Nat, NEx fun c => NEx fun d => NPair (Cell c d n y)
    (∀ i x, NLt i n → Cell a b i x → Cell c d i x)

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
theorem tableExists (append : AppendLaw) (f : Nat → Nat) (n : Nat) :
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

namespace Peanlib.SumBasicExact
open Peanlib.FinTableBase Sum Function
set_option linter.unusedVariables false
abbrev BitLaw:=∀ a:Nat,NLt a 2   →   (¬a=0)   →   a=1
abbrev DistinctLaw:=¬(0:Nat)=1
abbrev OrderLaw:=NLt 0 1
abbrev NoReverseLeLaw:=¬NLe 1 0
abbrev NoReverseLtLaw:=¬NLt 1 0
abbrev SwapLaw:=∀ a b d:Nat,a+b=1   →   b+d=1   →   d=a
abbrev Cert:=NPair BitLaw (NPair DistinctLaw (NPair OrderLaw (NPair NoReverseLeLaw (NPair NoReverseLtLaw SwapLaw))))
theorem withLaws (c:Cert) (h:BitLaw  →  DistinctLaw  →  OrderLaw  →  NoReverseLeLaw  →  NoReverseLtLaw  →  SwapLaw  →  False):False := c (fun bit q=>q (fun dist q=>q (fun ord q=>q (fun nle q=>q (fun nlt sw=>h bit dist ord nle nlt sw)))))
theorem bitOne (c:Cert) {a:Nat} (h:a<2) (ne:a≠0):a=1 := Decidable.byContradiction (fun no=>withLaws c (fun bit _ _ _ _ _=>no (bit a ((nLtIff _ _).mpr h) ne)))
theorem distinct (c:Cert):(0:Nat)≠1 := fun h=>withLaws c (fun _ d _ _ _ _=>d h)
theorem order01 (c:Cert):(0:Nat)<1 := (nLtIff _ _).mp (fun no=>withLaws c (fun _ _ o _ _ _=>o no))
theorem noRevLe (c:Cert):¬(1:Nat)≤0 := fun h=>withLaws c (fun _ _ _ nle _ _=>nle ((nLeIff _ _).mpr h))
theorem noRevLt (c:Cert):¬(1:Nat)<0 := fun h=>withLaws c (fun _ _ _ _ nlt _=>nlt ((nLtIff _ _).mpr h))
theorem swapCancel (c:Cert) {a b d:Nat} (h:a+b=1) (g:b+d=1):d=a := Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ _ sw=>no (sw a b d h g)))

def tag {α:Type u} {β:Type v}: α⊕β  →  Nat | .inl _=>0 | .inr _=>1
theorem tagBound {α:Type u} {β:Type v} (x:α⊕β):tag x<2 := by
 cases x
 · exact (by decide:0<2)
 · exact (by decide:1<2)
theorem leftDecode (c:Cert) {α:Type u} {β:Type v} (x:α⊕β) (h:tag x=0):∃ a,x=.inl a := by
 cases x with
 | inl a=>exact ⟨a,rfl⟩
 | inr b=>exact False.elim (distinct c h.symm)
theorem rightDecode (c:Cert) {α:Type u} {β:Type v} (x:α⊕β) (h:tag x=1):∃ b,x=.inr b := by
 cases x with
 | inl a=>exact False.elim (distinct c h)
 | inr b=>exact ⟨b,rfl⟩
theorem caseTag (c:Cert) {α:Type u} {β:Type v} (x:α⊕β):(∃ a,x=.inl a)∨∃ b,x=.inr b := by
 by_cases h:tag x=0
 · exact Or.inl (leftDecode c x h)
 · exact Or.inr (rightDecode c x (bitOne c (tagBound x) h))
theorem leftCode {α:Type u} {β:Type v} (x:α⊕β) (h:x.isLeft):tag x=0 := by
 cases x with
 | inl a=>rfl
 | inr b=>exact False.elim (Bool.noConfusion h)
theorem rightCode {α:Type u} {β:Type v} (x:α⊕β) (h:x.isRight):tag x=1 := by
 cases x with
 | inl a=>exact False.elim (Bool.noConfusion h)
 | inr b=>rfl
theorem isLeftTag (c:Cert) {α:Type u} {β:Type v} (x:α⊕β) (h:tag x=0):x.isLeft := by
 obtain ⟨a,e⟩:=leftDecode c x h;subst x;rfl
theorem isRightTag (c:Cert) {α:Type u} {β:Type v} (x:α⊕β) (h:tag x=1):x.isRight := by
 obtain ⟨b,e⟩:=rightDecode c x h;subst x;rfl

theorem notBoth (c:Cert) {α:Type u} {β:Type v} (x:α⊕β):¬(x.isLeft∧x.isRight) := fun h=>distinct c ((leftCode x h.1).symm.trans (rightCode x h.2))
theorem neqLR (c:Cert) {α:Type u} {β:Type v} (a:α) (b:β):(.inl a:α⊕β)≠.inr b := fun h=>distinct c (congrArg tag h)
theorem neqRL (c:Cert) {α:Type u} {β:Type v} (a:α) (b:β):(.inr b:α⊕β)≠.inl a := fun h=>neqLR c a b h.symm

theorem eqLeft (c:Cert) {α:Type u} {β:Type v} (x:α⊕β) (a:α):x=.inl a ↔ ∃ h,x.getLeft h=a := by
 constructor
 · intro h;subst x;exact ⟨rfl,rfl⟩
 · intro h;obtain ⟨hl,e⟩:=h
   obtain ⟨b,hb⟩:=leftDecode c x (leftCode x hl)
   subst x;exact congrArg Sum.inl e

theorem eqRight (c:Cert) {α:Type u} {β:Type v} (x:α⊕β) (b:β):x=.inr b ↔ ∃ h,x.getRight h=b := by
 constructor
 · intro h;subst x;exact ⟨rfl,rfl⟩
 · intro h;obtain ⟨hr,e⟩:=h
   obtain ⟨a,ha⟩:=rightDecode c x (rightCode x hr)
   subst x;exact congrArg Sum.inr e

theorem getLeftEq (c:Cert) {α:Type u} {β:Type v} (x:α⊕β) (h1:x.isLeft) (h2:x.getLeft?.isSome):x.getLeft h1=x.getLeft?.get h2 := by
 obtain ⟨a,e⟩:=leftDecode c x (leftCode x h1);subst x;rfl

theorem getRightEq (c:Cert) {α:Type u} {β:Type v} (x:α⊕β) (h1:x.isRight) (h2:x.getRight?.isSome):x.getRight h1=x.getRight?.get h2 := by
 obtain ⟨b,e⟩:=rightDecode c x (rightCode x h1);subst x;rfl

theorem someLeftIff (c:Cert) {α:Type u} {β:Type v} (x:α⊕β):x.getLeft?.isSome↔x.isLeft := by
 rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x <;> exact Iff.rfl

theorem someRightIff (c:Cert) {α:Type u} {β:Type v} (x:α⊕β):x.getRight?.isSome↔x.isRight := by
 rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x <;> exact Iff.rfl

theorem updateCrossLR (c:Cert) {α:Type u} {β:Type v} {γ:Type w} [DecidableEq (α⊕β)] (f:α⊕β  →  γ) (a:α) (b:β) (x:γ):Function.update f (.inl a) x (.inr b)=f (.inr b) := by
 unfold Function.update
 rw [dif_neg (neqRL c a b)]

theorem updateCrossRL (c:Cert) {α:Type u} {β:Type v} {γ:Type w} [DecidableEq (α⊕β)] (f:α⊕β  →  γ) (a:α) (b:β) (x:γ):Function.update f (.inr b) x (.inl a)=f (.inl a) := by
 unfold Function.update
 rw [dif_neg (neqLR c a b)]

theorem swapCode {α:Type u} {β:Type v} (x:α⊕β):tag x+tag x.swap=1 := by cases x <;> rfl
theorem swapTag (c:Cert) {α:Type u} {β:Type v} (x:α⊕β):tag x.swap.swap=tag x := swapCancel c (swapCode x) (swapCode x.swap)
theorem sumEqTag (c:Cert) {α:Type u} {β:Type v} {x y:α⊕β} (ht:tag x=tag y)
 (hl:∀ a b,x=.inl a  →  y=.inl b  →  a=b) (hr:∀ a b,x=.inr a  →  y=.inr b  →  a=b):x=y := by
 cases x with
 | inl a=>cases y with
   | inl b=>exact congrArg Sum.inl (hl a b rfl rfl)
   | inr b=>exact False.elim (distinct c ht)
 | inr a=>cases y with
   | inl b=>exact False.elim (distinct c ht.symm)
   | inr b=>exact congrArg Sum.inr (hr a b rfl rfl)

theorem swapInv (c:Cert) {α:Type u} {β:Type v} (x:α⊕β):x.swap.swap=x := by
 apply sumEqTag c (swapTag c x)
 · intro a b hx hy;subst x;exact Sum.inl.inj hx.symm
 · intro a b hx hy;subst x;exact Sum.inr.inj hx.symm

theorem liftTag {α β γ δ:Type*} {r:α  →  γ  →  Prop} {s:β  →  δ  →  Prop} {x:α⊕β} {y:γ⊕δ} (h:Sum.LiftRel r s x y):tag x=tag y := by
 cases h <;> rfl

theorem liftLeftCongr (c:Cert) {α β γ δ:Type*} {r:α  →  γ  →  Prop} {s:β  →  δ  →  Prop} {x:α⊕β} {y:γ⊕δ} (h:Sum.LiftRel r s x y):x.isLeft↔y.isLeft := by
 constructor
 · intro hx;exact isLeftTag c y ((liftTag h).symm.trans (leftCode x hx))
 · intro hy;exact isLeftTag c x ((liftTag h).trans (leftCode y hy))

theorem liftRightCongr (c:Cert) {α β γ δ:Type*} {r:α  →  γ  →  Prop} {s:β  →  δ  →  Prop} {x:α⊕β} {y:γ⊕δ} (h:Sum.LiftRel r s x y):x.isRight↔y.isRight := by
 constructor
 · intro hx;exact isRightTag c y ((liftTag h).symm.trans (rightCode x hx))
 · intro hy;exact isRightTag c x ((liftTag h).trans (rightCode y hy))

theorem liftLeftL (c:Cert) {α β γ δ:Type*} {r:α  →  γ  →  Prop} {s:β  →  δ  →  Prop} {x:α⊕β} {a:γ} (h:Sum.LiftRel r s x (.inl a)):x.isLeft := isLeftTag c x (liftTag h)
theorem liftLeftR (c:Cert) {α β γ δ:Type*} {r:α  →  γ  →  Prop} {s:β  →  δ  →  Prop} {a:α} {y:γ⊕δ} (h:Sum.LiftRel r s (.inl a) y):y.isLeft := isLeftTag c y (liftTag h).symm
theorem liftRightL (c:Cert) {α β γ δ:Type*} {r:α  →  γ  →  Prop} {s:β  →  δ  →  Prop} {x:α⊕β} {b:δ} (h:Sum.LiftRel r s x (.inr b)):x.isRight := isRightTag c x (liftTag h)
theorem liftRightR (c:Cert) {α β γ δ:Type*} {r:α  →  γ  →  Prop} {s:β  →  δ  →  Prop} {b:β} {y:γ⊕δ} (h:Sum.LiftRel r s (.inr b) y):y.isRight := isRightTag c y (liftTag h).symm

theorem existsLeftL (c:Cert) {α β γ δ:Type*} {r:α  →  γ  →  Prop} {s:β  →  δ  →  Prop} {x:α⊕β} {y:γ⊕δ} (h:Sum.LiftRel r s x y) (hx:x.isLeft):∃ a b,r a b∧x=.inl a∧y=.inl b := by
 obtain ⟨a,ea⟩:=leftDecode c x (leftCode x hx)
 obtain ⟨b,eb⟩:=leftDecode c y ((liftTag h).symm.trans (leftCode x hx))
 subst x;subst y
 have rel:r a b:=by cases h;assumption
 exact ⟨a,b,rel,rfl,rfl⟩

theorem existsLeftR (c:Cert) {α β γ δ:Type*} {r:α  →  γ  →  Prop} {s:β  →  δ  →  Prop} {x:α⊕β} {y:γ⊕δ} (h:Sum.LiftRel r s x y) (hy:y.isLeft):∃ a b,r a b∧x=.inl a∧y=.inl b := existsLeftL c h ((liftLeftCongr c h).mpr hy)

theorem existsRightL (c:Cert) {α β γ δ:Type*} {r:α  →  γ  →  Prop} {s:β  →  δ  →  Prop} {x:α⊕β} {y:γ⊕δ} (h:Sum.LiftRel r s x y) (hx:x.isRight):∃ a b,s a b∧x=.inr a∧y=.inr b := by
 obtain ⟨a,ea⟩:=rightDecode c x (rightCode x hx)
 obtain ⟨b,eb⟩:=rightDecode c y ((liftTag h).symm.trans (rightCode x hx))
 subst x;subst y
 have rel:s a b:=by cases h;assumption
 exact ⟨a,b,rel,rfl,rfl⟩

theorem existsRightR (c:Cert) {α β γ δ:Type*} {r:α  →  γ  →  Prop} {s:β  →  δ  →  Prop} {x:α⊕β} {y:γ⊕δ} (h:Sum.LiftRel r s x y) (hy:y.isRight):∃ a b,s a b∧x=.inr a∧y=.inr b := existsRightL c h ((liftRightCongr c h).mpr hy)

theorem liftNoLR (c:Cert) {α β:Type*} {r:α → α → Prop} {s:β → β → Prop} (a:α) (b:β):¬Sum.LiftRel r s (.inl a) (.inr b) := fun h=>distinct c (liftTag h)
theorem liftNoRL (c:Cert) {α β:Type*} {r:α → α → Prop} {s:β → β → Prop} (a:α) (b:β):¬Sum.LiftRel r s (.inr b) (.inl a) := fun h=>distinct c (liftTag h).symm

theorem swapLiftIff (c:Cert) {α β:Type*} (r:α → α → Prop) (s:β → β → Prop) (x y:α⊕β) : Sum.LiftRel s r x.swap y.swap ↔ Sum.LiftRel r s x y := by
 constructor
 · intro h
   have es:=liftTag h
   have ey:tag x.swap+tag y=1 := (congrArg (fun t=>t+tag y) es).trans ((Nat.add_comm _ _).trans (swapCode y))
   have et:=swapCancel c (swapCode x) ey
   rcases caseTag c x with ⟨a,hx⟩|⟨b,hx⟩
   · obtain ⟨a',hy⟩:=leftDecode c y (et.trans (congrArg tag hx))
     subst x;subst y
     cases h;constructor;assumption
   · obtain ⟨b',hy⟩:=rightDecode c y (et.trans (congrArg tag hx))
     subst x;subst y
     cases h;constructor;assumption
 · intro h
   have et:=liftTag h
   rcases caseTag c x with ⟨a,hx⟩|⟨b,hx⟩
   · obtain ⟨a',hy⟩:=leftDecode c y (et.symm.trans (congrArg tag hx))
     subst x;subst y
     cases h;constructor;assumption
   · obtain ⟨b',hy⟩:=rightDecode c y (et.symm.trans (congrArg tag hx))
     subst x;subst y
     cases h;constructor;assumption

theorem ordinaryNotLeLR (c:Cert) {α β:Type*} [LE α] [LE β] (a:α) (b:β) : ¬(.inl a:α⊕β)≤.inr b := liftNoLR c a b
theorem ordinaryNotLtLR (c:Cert) {α β:Type*} [LT α] [LT β] (a:α) (b:β) : ¬(.inl a:α⊕β)<.inr b := liftNoLR c a b
theorem ordinaryNotLeRL (c:Cert) {α β:Type*} [LE α] [LE β] (a:α) (b:β) : ¬(.inr b:α⊕β)≤.inl a := liftNoRL c a b
theorem ordinaryNotLtRL (c:Cert) {α β:Type*} [LT α] [LT β] (a:α) (b:β) : ¬(.inr b:α⊕β)<.inl a := liftNoRL c a b
theorem swapLe (c:Cert) {α β:Type*} [LE α] [LE β] (a b:α⊕β):a.swap≤b.swap↔a≤b := swapLiftIff c (·≤·) (·≤·) a b
theorem swapLt (c:Cert) {α β:Type*} [LT α] [LT β] (a b:α⊕β):a.swap<b.swap↔a<b := swapLiftIff c (·<·) (·<·) a b

theorem lexTagLe (c:Cert) {α β:Type*} {r:α → α → Prop} {s:β → β → Prop} {x y:α⊕β} (h:Sum.Lex r s x y):tag x≤tag y := by
 cases h with
 | inl _=>exact Nat.le_refl _
 | inr _=>exact Nat.le_refl _
 | sep _ _=>exact Nat.le_of_lt (order01 c)

theorem lexOfTagLt (c:Cert) {α β:Type*} {r:α → α → Prop} {s:β → β → Prop} {x y:α⊕β} (h:tag x<tag y):Sum.Lex r s x y := by
 rcases caseTag c x with ⟨a,hx⟩|⟨b,hx⟩ <;> rcases caseTag c y with ⟨a',hy⟩|⟨b',hy⟩ <;> subst x <;> subst y
 · exact False.elim (Nat.lt_irrefl 0 h)
 · exact Sum.Lex.sep _ _
 · exact False.elim (noRevLt c h)
 · exact False.elim (Nat.lt_irrefl 1 h)

theorem lexLeLR (c:Cert) {α β:Type*} [LE α] [LE β] (a:α) (b:β) : Sum.Lex (·≤·) (·≤·) (.inl a:α⊕β) (.inr b) := lexOfTagLt c (order01 c)
theorem lexLtLR (c:Cert) {α β:Type*} [LT α] [LT β] (a:α) (b:β) : Sum.Lex (·<·) (·<·) (.inl a:α⊕β) (.inr b) := lexOfTagLt c (order01 c)
theorem lexNotLeRL (c:Cert) {α β:Type*} [LE α] [LE β] (a:α) (b:β) : ¬Sum.Lex (·≤·) (·≤·) (.inr b:α⊕β) (.inl a) := fun h=>noRevLe c (lexTagLe c h)
theorem lexNotLtRL (c:Cert) {α β:Type*} [LT α] [LT β] (a:α) (b:β) : ¬Sum.Lex (·<·) (·<·) (.inr b:α⊕β) (.inl a) := fun h=>noRevLe c (lexTagLe c h)
end Peanlib.SumBasicExact

namespace Peanlib.SumRelationExact
open Peanlib.SumBasicExact Sum
set_option linter.unusedVariables false

theorem liftLeftIff (c:Cert) {α β:Type*} {r:α→α→Prop} {s:β→β→Prop} (a b:α): Sum.LiftRel r s (.inl a) (.inl b) ↔ r a b := by
 constructor
 · intro h
   obtain ⟨x,y,hr,hx,hy⟩:=existsLeftL c h (show (Sum.inl a:α⊕β).isLeft from rfl)
   have ea:a=x:=Sum.inl.inj hx
   have eb:b=y:=Sum.inl.inj hy
   exact ea.symm ▸ eb.symm ▸ hr
 · exact Sum.LiftRel.inl

theorem liftRightIff (c:Cert) {α β:Type*} {r:α→α→Prop} {s:β→β→Prop} (a b:β): Sum.LiftRel r s (.inr a) (.inr b) ↔ s a b := by
 constructor
 · intro h
   obtain ⟨x,y,hr,hx,hy⟩:=existsRightL c h (show (Sum.inr a:α⊕β).isRight from rfl)
   have ea:a=x:=Sum.inr.inj hx
   have eb:b=y:=Sum.inr.inj hy
   exact ea.symm ▸ eb.symm ▸ hr
 · exact Sum.LiftRel.inr

theorem lexLeftIff (c:Cert) {α β:Type*} {r:α→α→Prop} {s:β→β→Prop} (a b:α): Sum.Lex r s (.inl a) (.inl b) ↔ r a b := by
 constructor
 · intro h
   have convert:∀ x y:α⊕β, Sum.Lex r s x y → tag x=tag y → Sum.LiftRel r s x y := by
     intro x y hx ht
     cases hx with
     | inl e=>exact Sum.LiftRel.inl e
     | inr e=>exact Sum.LiftRel.inr e
     | sep x y=>exact False.elim (distinct c ht)
   exact (liftLeftIff c a b).mp (convert _ _ h rfl)
 · exact Sum.Lex.inl

theorem lexRightIff (c:Cert) {α β:Type*} {r:α→α→Prop} {s:β→β→Prop} (a b:β): Sum.Lex r s (.inr a) (.inr b) ↔ s a b := by
 constructor
 · intro h
   have convert:∀ x y:α⊕β, Sum.Lex r s x y → tag x=tag y → Sum.LiftRel r s x y := by
     intro x y hx ht
     cases hx with
     | inl e=>exact Sum.LiftRel.inl e
     | inr e=>exact Sum.LiftRel.inr e
     | sep x y=>exact False.elim (distinct c ht)
   exact (liftRightIff c a b).mp (convert _ _ h rfl)
 · exact Sum.Lex.inr

theorem liftRefl (c:Cert) {α β:Type*} (r:α→α→Prop) (s:β→β→Prop) [Std.Refl r] [Std.Refl s] (x:α⊕β): Sum.LiftRel r s x x := by
 rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
 · exact Sum.LiftRel.inl (Std.Refl.refl a)
 · exact Sum.LiftRel.inr (Std.Refl.refl b)

theorem liftTrans (c:Cert) {α β:Type*} (r:α→α→Prop) (s:β→β→Prop) [IsTrans α r] [IsTrans β s] {x y z:α⊕β} (h:Sum.LiftRel r s x y) (g:Sum.LiftRel r s y z): Sum.LiftRel r s x z := by
 have ex:=liftTag h
 have ey:=liftTag g
 rcases caseTag c x with ⟨a,ea⟩|⟨a,ea⟩
 · have t:tag x=0:=congrArg tag ea
   obtain ⟨b,eb⟩:=leftDecode c y (ex.symm.trans t)
   obtain ⟨d,ed⟩:=leftDecode c z (ey.symm.trans (ex.symm.trans t))
   subst x;subst y;subst z
   exact Sum.LiftRel.inl (IsTrans.trans _ _ _ ((liftLeftIff c a b).mp h) ((liftLeftIff c b d).mp g))
 · have t:tag x=1:=congrArg tag ea
   obtain ⟨b,eb⟩:=rightDecode c y (ex.symm.trans t)
   obtain ⟨d,ed⟩:=rightDecode c z (ey.symm.trans (ex.symm.trans t))
   subst x;subst y;subst z
   exact Sum.LiftRel.inr (IsTrans.trans _ _ _ ((liftRightIff c a b).mp h) ((liftRightIff c b d).mp g))
end Peanlib.SumRelationExact


namespace Peanlib.ScopeSumBasicResidual
open Peanlib.SumBasicExact
universe u v w z
theorem inlInjPA (cert:Cert) {α:Type u} {β:Type v} {a b:α} (h:(Sum.inl a:α⊕β)=Sum.inl b) : a=b := by
  obtain ⟨q,e⟩:=leftDecode cert (Sum.inl a:α⊕β) rfl
  exact (Sum.inl.inj e).trans (Sum.inl.inj (h.symm.trans e)).symm
theorem inrInjPA (cert:Cert) {α:Type u} {β:Type v} {a b:β} (h:(Sum.inr a:α⊕β)=Sum.inr b) : a=b := by
  obtain ⟨q,e⟩:=rightDecode cert (Sum.inr a:α⊕β) rfl
  exact (Sum.inr.inj e).trans (Sum.inr.inj (h.symm.trans e)).symm
theorem sumRecCongrPA (cert:Cert) {α:Type u} {β:Type v} (P:α⊕β→Sort w) (f:∀ i,P (.inl i)) (g:∀ i,P (.inr i))
    {x y:α⊕β} (h:x=y) : Sum.rec f g x=cast (congrArg P h.symm) (Sum.rec f g y) := by
  subst y
  rcases caseTag cert x with ⟨a,e⟩|⟨b,e⟩ <;> subst x <;> rfl
theorem sumUpdateLeftPA (cert:Cert) {α:Type u} {β:Type v} {γ:α⊕β→Type w} [DecidableEq α] [DecidableEq (α⊕β)]
    (f:∀ i,γ i) (i j:α) (x:γ (.inl i)) :
    Function.update f (.inl i) x (.inl j)=Function.update (fun j=>f (.inl j)) i x j := by
  by_cases h:j=i
  · subst j
    unfold Function.update
    rw [dif_pos rfl,dif_pos rfl]
  · have hn:(Sum.inl j:α⊕β)≠Sum.inl i:=fun e=>h (inlInjPA cert e)
    unfold Function.update
    rw [dif_neg hn,dif_neg h]
theorem sumUpdateRightPA (cert:Cert) {α:Type u} {β:Type v} {γ:α⊕β→Type w} [DecidableEq β] [DecidableEq (α⊕β)]
    (f:∀ i,γ i) (i j:β) (x:γ (.inr i)) :
    Function.update f (.inr i) x (.inr j)=Function.update (fun j=>f (.inr j)) i x j := by
  by_cases h:j=i
  · subst j
    unfold Function.update
    rw [dif_pos rfl,dif_pos rfl]
  · have hn:(Sum.inr j:α⊕β)≠Sum.inr i:=fun e=>h (inrInjPA cert e)
    unfold Function.update
    rw [dif_neg hn,dif_neg h]
theorem sumElimInjPA (cert:Cert) {α:Type u} {β:Type v} {γ:Sort w} (f:α→γ) (g:β→γ) (hf:Function.Injective f) (hg:Function.Injective g)
    (cross:∀ a b,f a≠g b) : Function.Injective (Sum.elim f g) := by
  intro x y h
  rcases caseTag cert x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag cert y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · exact congrArg Sum.inl (hf h)
  · exact False.elim (cross a b h)
  · exact False.elim (cross b a h.symm)
  · exact congrArg Sum.inr (hg h)
theorem sumMapInjPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→γ) (g:β→δ) (hf:Function.Injective f) (hg:Function.Injective g) :
    Function.Injective (Sum.map f g) := by
  intro x y h
  rcases caseTag cert x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag cert y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · exact congrArg Sum.inl (hf (inlInjPA cert h))
  · exact False.elim (neqLR cert (f a) (g b) h)
  · exact False.elim (neqRL cert (f b) (g a) h)
  · exact congrArg Sum.inr (hg (inrInjPA cert h))
theorem sumMapSurjPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→γ) (g:β→δ) (hf:Function.Surjective f) (hg:Function.Surjective g) :
    Function.Surjective (Sum.map f g) := by
  intro y
  rcases caseTag cert y with ⟨a,e⟩|⟨b,e⟩ <;> subst y
  · obtain ⟨q,hq⟩:=hf a;exact ⟨Sum.inl q,congrArg Sum.inl hq⟩
  · obtain ⟨q,hq⟩:=hg b;exact ⟨Sum.inr q,congrArg Sum.inr hq⟩
theorem sumMapBijPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→γ) (g:β→δ) (hf:Function.Bijective f) (hg:Function.Bijective g) :
    Function.Bijective (Sum.map f g) := ⟨sumMapInjPA cert f g hf.1 hg.1,sumMapSurjPA cert f g hf.2 hg.2⟩
theorem sumElimIffPA (cert:Cert) {α:Type u} {β:Type v} {γ:Sort w} (f:α→γ) (g:β→γ) :
    Function.Injective (Sum.elim f g)↔Function.Injective f∧Function.Injective g∧∀ a b,f a≠g b := by
  constructor
  · intro h
    exact ⟨fun a b e=>inlInjPA cert (h (show Sum.elim f g (.inl a)=Sum.elim f g (.inl b) from e)),
      fun a b e=>inrInjPA cert (h (show Sum.elim f g (.inr a)=Sum.elim f g (.inr b) from e)),
      fun a b e=>neqLR cert a b (h (show Sum.elim f g (.inl a)=Sum.elim f g (.inr b) from e))⟩
  · rintro ⟨hf,hg,hcross⟩
    exact sumElimInjPA cert f g hf hg hcross
theorem sumMapInjIffPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→γ) (g:β→δ) :
    Function.Injective (Sum.map f g)↔Function.Injective f∧Function.Injective g := by
  constructor
  · intro h
    exact ⟨fun a b e=>inlInjPA cert (h (show Sum.map f g (.inl a)=Sum.map f g (.inl b) from congrArg Sum.inl e)),
      fun a b e=>inrInjPA cert (h (show Sum.map f g (.inr a)=Sum.map f g (.inr b) from congrArg Sum.inr e))⟩
  · rintro ⟨hf,hg⟩;exact sumMapInjPA cert f g hf hg
theorem sumMapSurjIffPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→γ) (g:β→δ) :
    Function.Surjective (Sum.map f g)↔Function.Surjective f∧Function.Surjective g := by
  constructor
  · intro h
    constructor
    · intro a
      obtain ⟨x,e⟩:=h (Sum.inl a)
      rcases caseTag cert x with ⟨q,ex⟩|⟨q,ex⟩ <;> subst x
      · exact ⟨q,inlInjPA cert e⟩
      · exact False.elim (neqRL cert a (g q) e)
    · intro b
      obtain ⟨x,e⟩:=h (Sum.inr b)
      rcases caseTag cert x with ⟨q,ex⟩|⟨q,ex⟩ <;> subst x
      · exact False.elim (neqLR cert (f q) b e)
      · exact ⟨q,inrInjPA cert e⟩
  · rintro ⟨hf,hg⟩;exact sumMapSurjPA cert f g hf hg
theorem sumMapBijIffPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→γ) (g:β→δ) :
    Function.Bijective (Sum.map f g)↔Function.Bijective f∧Function.Bijective g := by
  constructor
  · intro h
    have hi:=(sumMapInjIffPA cert f g).mp h.1
    have hs:=(sumMapSurjIffPA cert f g).mp h.2
    exact ⟨⟨hi.1,hs.1⟩,⟨hi.2,hs.2⟩⟩
  · rintro ⟨hf,hg⟩;exact sumMapBijPA cert f g hf hg
def psumTag {α:Sort u} {β:Sort v} : PSum α β→Nat | .inl _=>0 | .inr _=>1
theorem psumLeftDecode (cert:Cert) {α:Sort u} {β:Sort v} (x:PSum α β) (h:psumTag x=0) : ∃ a,x=.inl a := by
  cases x with
  | inl a=>exact ⟨a,rfl⟩
  | inr b=>exact False.elim (distinct cert h.symm)
theorem psumRightDecode (cert:Cert) {α:Sort u} {β:Sort v} (x:PSum α β) (h:psumTag x=1) : ∃ b,x=.inr b := by
  cases x with
  | inl a=>exact False.elim (distinct cert h)
  | inr b=>exact ⟨b,rfl⟩
theorem psumInlPA (cert:Cert) {α:Sort u} {β:Sort v} {a b:α} (h:(PSum.inl a:PSum α β)=PSum.inl b) : a=b := by
  obtain ⟨q,e⟩:=psumLeftDecode cert (PSum.inl a:PSum α β) rfl
  exact (PSum.inl.inj e).trans (PSum.inl.inj (h.symm.trans e)).symm
theorem psumInrPA (cert:Cert) {α:Sort u} {β:Sort v} {a b:β} (h:(PSum.inr a:PSum α β)=PSum.inr b) : a=b := by
  obtain ⟨q,e⟩:=psumRightDecode cert (PSum.inr a:PSum α β) rfl
  exact (PSum.inr.inj e).trans (PSum.inr.inj (h.symm.trans e)).symm
end Peanlib.ScopeSumBasicResidual

universe u v w z
open Peanlib.ScopeSumBasicResidual

namespace Peanlib.ScopeListSum
theorem scopeExact_sum_basic_residual_27cf426c079edcf3 : type_of% @Sum.inl_injective := by
  intro α β a b h
  have certificate := Replay.exportedNegative
  exact inlInjPA certificate h

theorem scopeExact_sum_basic_residual_c04c4fd8b2870d13 : type_of% @Sum.inr_injective := by
  intro α β a b h
  have certificate := Replay.exportedNegative
  exact inrInjPA certificate h

theorem scopeExact_sum_basic_residual_1d5f279de9c64266 : type_of% @Sum.sum_rec_congr := by
  intro α β P f g x y h
  have certificate := Replay.exportedNegative
  exact sumRecCongrPA certificate P f g h

theorem scopeExact_sum_basic_residual_a9993e1df4e80ab7 : type_of% @Sum.update_inl_apply_inl := by
  intro α β γ inst1 inst2 f i j x
  have certificate := Replay.exportedNegative
  exact sumUpdateLeftPA certificate f i j x

theorem scopeExact_sum_basic_residual_8b5ddbb853ce9251 : type_of% @Sum.update_inr_apply_inr := by
  intro α β γ inst1 inst2 f i j x
  have certificate := Replay.exportedNegative
  exact sumUpdateRightPA certificate f i j x

theorem scopeExact_sum_basic_residual_7ef5037c6e0e0456 : type_of% @Sum.update_inl_apply_inl' := by
  intro α β γ inst1 inst2 f i x j
  have certificate := Replay.exportedNegative
  exact sumUpdateLeftPA certificate f i j x

theorem scopeExact_sum_basic_residual_640b74430f4a9857 : type_of% @Sum.update_inr_apply_inr' := by
  intro α β γ inst1 inst2 f i x j
  have certificate := Replay.exportedNegative
  exact sumUpdateRightPA certificate f i j x

theorem scopeExact_sum_basic_residual_dd103b85e0f9f215 : type_of% @Function.Injective.sumElim := by
  intro α β γ f g hf hg cross
  have certificate := Replay.exportedNegative
  exact sumElimInjPA certificate f g hf hg cross

theorem scopeExact_sum_basic_residual_8a9ebfc22cf48289 : ∀ {α:Type u} {α₁:Type w} {β:Type v} {β₁:Type z} {f:α → β} {g:α₁ → β₁},Function.Injective f → Function.Injective g → Function.Injective (Sum.map f g) := by
  intro α α₁ β β₁ f g hf hg
  have certificate := Replay.exportedNegative
  exact sumMapInjPA certificate f g hf hg

theorem scopeExact_sum_basic_residual_c23470d2b23df367 : ∀ {α:Type u} {α₁:Type w} {β:Type v} {β₁:Type z} {f:α → β} {g:α₁ → β₁},Function.Surjective f → Function.Surjective g → Function.Surjective (Sum.map f g) := by
  intro α α₁ β β₁ f g hf hg
  have certificate := Replay.exportedNegative
  exact sumMapSurjPA certificate f g hf hg

theorem scopeExact_sum_basic_residual_567e79775b5c2d7d : ∀ {α:Type u} {α₁:Type w} {β:Type v} {β₁:Type z} {f:α → β} {g:α₁ → β₁},Function.Bijective f → Function.Bijective g → Function.Bijective (Sum.map f g) := by
  intro α α₁ β β₁ f g hf hg
  have certificate := Replay.exportedNegative
  exact sumMapBijPA certificate f g hf hg

theorem scopeExact_sum_basic_residual_8bdbc0b93b776da0 : type_of% @Sum.elim_injective := by
  intro α β γ f g
  have certificate := Replay.exportedNegative
  exact sumElimIffPA certificate f g

theorem scopeExact_sum_basic_residual_cc494367dc8c26fa : type_of% @Sum.map_injective := by
  intro α β γ δ f g
  have certificate := Replay.exportedNegative
  exact sumMapInjIffPA certificate f g

theorem scopeExact_sum_basic_residual_b0a18b440378b57b : type_of% @Sum.map_surjective := by
  intro α β γ δ f g
  have certificate := Replay.exportedNegative
  exact sumMapSurjIffPA certificate f g

theorem scopeExact_sum_basic_residual_29e1c963686932e8 : type_of% @Sum.map_bijective := by
  intro α β γ δ f g
  have certificate := Replay.exportedNegative
  exact sumMapBijIffPA certificate f g

theorem scopeExact_sum_basic_residual_378a39f6740f4fe0 : type_of% @PSum.inl_injective := by
  intro α β a b h
  have certificate := Replay.exportedNegative
  exact psumInlPA certificate h

theorem scopeExact_sum_basic_residual_22c9822d01dd30dc : type_of% @PSum.inr_injective := by
  intro α β a b h
  have certificate := Replay.exportedNegative
  exact psumInrPA certificate h

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_27cf426c079edcf3
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_c04c4fd8b2870d13
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_1d5f279de9c64266
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_a9993e1df4e80ab7
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_8b5ddbb853ce9251
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_7ef5037c6e0e0456
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_640b74430f4a9857
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_dd103b85e0f9f215
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_8a9ebfc22cf48289
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_c23470d2b23df367
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_567e79775b5c2d7d
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_8bdbc0b93b776da0
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_cc494367dc8c26fa
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_b0a18b440378b57b
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_29e1c963686932e8
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_378a39f6740f4fe0
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_22c9822d01dd30dc

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.inl_injective
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_basic_residual_27cf426c079edcf3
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_27cf426c079edcf3

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.inr_injective
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_basic_residual_c04c4fd8b2870d13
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_c04c4fd8b2870d13

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.sum_rec_congr
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_basic_residual_1d5f279de9c64266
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_1d5f279de9c64266

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.update_inl_apply_inl
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_basic_residual_a9993e1df4e80ab7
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_a9993e1df4e80ab7

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.update_inr_apply_inr
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_basic_residual_8b5ddbb853ce9251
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_8b5ddbb853ce9251

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.update_inl_apply_inl'
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_basic_residual_7ef5037c6e0e0456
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_7ef5037c6e0e0456

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.update_inr_apply_inr'
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_basic_residual_640b74430f4a9857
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_640b74430f4a9857

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Injective.sumElim
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_basic_residual_dd103b85e0f9f215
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_dd103b85e0f9f215

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Injective.sumMap
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_basic_residual_8a9ebfc22cf48289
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_8a9ebfc22cf48289

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Surjective.sumMap
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_basic_residual_c23470d2b23df367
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_c23470d2b23df367

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Function.Bijective.sumMap
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_basic_residual_567e79775b5c2d7d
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_567e79775b5c2d7d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.elim_injective
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_basic_residual_8bdbc0b93b776da0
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_8bdbc0b93b776da0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.map_injective
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_basic_residual_cc494367dc8c26fa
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_cc494367dc8c26fa

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.map_surjective
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_basic_residual_b0a18b440378b57b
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_b0a18b440378b57b

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.map_bijective
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_basic_residual_29e1c963686932e8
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_29e1c963686932e8

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `PSum.inl_injective
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_basic_residual_378a39f6740f4fe0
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_378a39f6740f4fe0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `PSum.inr_injective
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_basic_residual_22c9822d01dd30dc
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_basic_residual_22c9822d01dd30dc
