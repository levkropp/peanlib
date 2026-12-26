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


namespace Peanlib.ScopeSumOrder
open Peanlib.SumBasicExact Peanlib.SumRelationExact
universe u v
theorem liftCrossLR (c:Cert) {α:Type u} {β:Type v} {r:α→α→Prop} {s:β→β→Prop} (a:α) (b:β) :
    ¬Sum.LiftRel r s (Sum.inl a) (Sum.inr b) := fun h=>distinct c (liftTag h)
theorem liftCrossRL (c:Cert) {α:Type u} {β:Type v} {r:α→α→Prop} {s:β→β→Prop} (a:α) (b:β) :
    ¬Sum.LiftRel r s (Sum.inr b) (Sum.inl a) := fun h=>distinct c (liftTag h).symm
theorem lexTagLe (c:Cert) {α:Type u} {β:Type v} {r:α→α→Prop} {s:β→β→Prop} {x y:α⊕β} (h:Sum.Lex r s x y) :
    tag x≤tag y := by
  cases h with
  | inl _=>exact Nat.le_refl _
  | inr _=>exact Nat.le_refl _
  | sep a b=>exact Nat.le_of_lt (order01 c)
theorem lexNoRev (c:Cert) {α:Type u} {β:Type v} {r:α→α→Prop} {s:β→β→Prop} (a:α) (b:β) :
    ¬Sum.Lex r s (Sum.inr b) (Sum.inl a):=fun h=>noRevLe c (lexTagLe c h)
theorem liftRebuild (c:Cert) {α:Type u} {β:Type v} {r:α→α→Prop} {s:β→β→Prop} {x y:α⊕β} (h:Sum.LiftRel r s x y) :
    Sum.LiftRel r s x y := by
  have eq:=liftTag h
  cases caseTag c x with
  | inl h0=>
    obtain ⟨a,ea⟩:=h0
    obtain ⟨b,eb⟩:=leftDecode c y (eq.symm.trans (congrArg tag ea))
    subst x;subst y
    exact (liftLeftIff c a b).mpr ((liftLeftIff c a b).mp h)
  | inr h0=>
    obtain ⟨a,ea⟩:=h0
    obtain ⟨b,eb⟩:=rightDecode c y (eq.symm.trans (congrArg tag ea))
    subst x;subst y
    exact (liftRightIff c a b).mpr ((liftRightIff c a b).mp h)
theorem orderLiftRefl (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [Std.Refl r] [Std.Refl s] :
    Std.Refl (Sum.LiftRel r s) := ⟨liftRefl c r s⟩
theorem orderLiftIrrefl (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [Std.Irrefl r] [Std.Irrefl s] :
    Std.Irrefl (Sum.LiftRel r s) := by
  constructor
  intro x h
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · exact Std.Irrefl.irrefl a ((liftLeftIff c a a).mp h)
  · exact Std.Irrefl.irrefl b ((liftRightIff c b b).mp h)
theorem orderLiftTrans (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [IsTrans α r] [IsTrans β s] :
    IsTrans (α⊕β) (Sum.LiftRel r s) := ⟨fun _ _ _=>liftTrans c r s⟩
theorem orderLiftAnti (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [Std.Antisymm r] [Std.Antisymm s] :
    Std.Antisymm (Sum.LiftRel r s) := by
  constructor
  intro x y h g
  rcases caseTag c x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag c y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · exact congrArg Sum.inl (Std.Antisymm.antisymm a b ((liftLeftIff c a b).mp h) ((liftLeftIff c b a).mp g))
  · exact False.elim (liftCrossLR c a b h)
  · exact False.elim (liftCrossRL c b a h)
  · exact congrArg Sum.inr (Std.Antisymm.antisymm a b ((liftRightIff c a b).mp h) ((liftRightIff c b a).mp g))
theorem orderLexRefl (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [Std.Refl r] [Std.Refl s] :
    Std.Refl (Sum.Lex r s) := by
  constructor
  intro x
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · exact .inl (Std.Refl.refl a)
  · exact .inr (Std.Refl.refl b)
theorem orderLexIrrefl (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [Std.Irrefl r] [Std.Irrefl s] :
    Std.Irrefl (Sum.Lex r s) := by
  constructor
  intro x h
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · exact Std.Irrefl.irrefl a ((lexLeftIff c a a).mp h)
  · exact Std.Irrefl.irrefl b ((lexRightIff c b b).mp h)
theorem orderLexTrans (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [IsTrans α r] [IsTrans β s] :
    IsTrans (α⊕β) (Sum.Lex r s) := by
  constructor
  intro x y z h g
  rcases caseTag c x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag c y with ⟨b,eb⟩|⟨b,eb⟩ <;> rcases caseTag c z with ⟨d,ed⟩|⟨d,ed⟩ <;> subst x <;> subst y <;> subst z
  · exact .inl (IsTrans.trans a b d ((lexLeftIff c a b).mp h) ((lexLeftIff c b d).mp g))
  · exact .sep _ _
  · exact False.elim (lexNoRev c d b g)
  · exact .sep _ _
  · exact False.elim (lexNoRev c b a h)
  · exact False.elim (lexNoRev c b a h)
  · exact False.elim (lexNoRev c d b g)
  · exact .inr (IsTrans.trans a b d ((lexRightIff c a b).mp h) ((lexRightIff c b d).mp g))
theorem orderLexAnti (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [Std.Antisymm r] [Std.Antisymm s] :
    Std.Antisymm (Sum.Lex r s) := by
  constructor
  intro x y h g
  rcases caseTag c x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag c y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · exact congrArg Sum.inl (Std.Antisymm.antisymm a b ((lexLeftIff c a b).mp h) ((lexLeftIff c b a).mp g))
  · exact False.elim (lexNoRev c a b g)
  · exact False.elim (lexNoRev c b a h)
  · exact congrArg Sum.inr (Std.Antisymm.antisymm a b ((lexRightIff c a b).mp h) ((lexRightIff c b a).mp g))
theorem orderLexTotal (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [Std.Total r] [Std.Total s] :
    Std.Total (Sum.Lex r s) := by
  constructor
  intro x y
  rcases caseTag c x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag c y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · exact (Std.Total.total (r:=r) a b).imp Sum.Lex.inl Sum.Lex.inl
  · exact Or.inl (.sep _ _)
  · exact Or.inr (.sep _ _)
  · exact (Std.Total.total (r:=s) a b).imp Sum.Lex.inr Sum.Lex.inr
theorem orderLexTrichot (c:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) [Std.Trichotomous r] [Std.Trichotomous s] :
    Std.Trichotomous (Sum.Lex r s) := by
  constructor
  intro x y h g
  rcases caseTag c x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag c y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · exact congrArg Sum.inl (Std.Trichotomous.trichotomous a b (fun h0=>h (.inl h0)) (fun h0=>g (.inl h0)))
  · exact False.elim (h (.sep _ _))
  · exact False.elim (g (.sep _ _))
  · exact congrArg Sum.inr (Std.Trichotomous.trichotomous a b (fun h0=>h (.inr h0)) (fun h0=>g (.inr h0)))
theorem orderNoMin (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [NoMinOrder α] [NoMinOrder β] :
    NoMinOrder (α⊕β) := by
  constructor
  intro x
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · obtain ⟨a',ha⟩:=NoMinOrder.exists_lt a
    exact ⟨Sum.inl a', (liftLeftIff c a' a).mpr ha⟩
  · obtain ⟨b',hb⟩:=NoMinOrder.exists_lt b
    exact ⟨Sum.inr b', (liftRightIff c b' b).mpr hb⟩
theorem orderNoMax (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [NoMaxOrder α] [NoMaxOrder β] :
    NoMaxOrder (α⊕β) := by
  constructor
  intro x
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · obtain ⟨a',ha⟩:=NoMaxOrder.exists_gt a
    exact ⟨Sum.inl a', (liftLeftIff c a a').mpr ha⟩
  · obtain ⟨b',hb⟩:=NoMaxOrder.exists_gt b
    exact ⟨Sum.inr b', (liftRightIff c b b').mpr hb⟩
theorem orderNoMinIff (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] :
    NoMinOrder (α⊕β)↔NoMinOrder α∧NoMinOrder β := by
  constructor
  · intro inst
    let _ : NoMinOrder (α⊕β):=inst
    refine ⟨⟨?_⟩,⟨?_⟩⟩
    · intro a
      obtain ⟨x,h⟩:=NoMinOrder.exists_lt (Sum.inl a:α⊕β)
      obtain ⟨a',e⟩:=leftDecode c x (liftTag h)
      subst x
      exact ⟨a',(liftLeftIff c a' a).mp h⟩
    · intro b
      obtain ⟨x,h⟩:=NoMinOrder.exists_lt (Sum.inr b:α⊕β)
      obtain ⟨b',e⟩:=rightDecode c x (liftTag h)
      subst x
      exact ⟨b',(liftRightIff c b' b).mp h⟩
  · intro h;exact @orderNoMin c α β _ _ h.1 h.2
theorem orderNoMaxIff (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] :
    NoMaxOrder (α⊕β)↔NoMaxOrder α∧NoMaxOrder β := by
  constructor
  · intro inst
    let _ : NoMaxOrder (α⊕β):=inst
    refine ⟨⟨?_⟩,⟨?_⟩⟩
    · intro a
      obtain ⟨x,h⟩:=NoMaxOrder.exists_gt (Sum.inl a:α⊕β)
      obtain ⟨a',e⟩:=leftDecode c x (liftTag h).symm
      subst x
      exact ⟨a',(liftLeftIff c a a').mp h⟩
    · intro b
      obtain ⟨x,h⟩:=NoMaxOrder.exists_gt (Sum.inr b:α⊕β)
      obtain ⟨b',e⟩:=rightDecode c x (liftTag h).symm
      subst x
      exact ⟨b',(liftRightIff c b b').mp h⟩
  · intro h;exact @orderNoMax c α β _ _ h.1 h.2
theorem orderDense (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [DenselyOrdered α] [DenselyOrdered β] :
    DenselyOrdered (α⊕β) := by
  constructor
  intro x y h
  have eq:=liftTag h
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩
  · obtain ⟨a',ea⟩:=leftDecode c y (eq.symm.trans (congrArg tag e))
    subst x;subst y
    obtain ⟨q,h1,h2⟩:=DenselyOrdered.dense a a' ((liftLeftIff c a a').mp h)
    exact ⟨Sum.inl q,.inl h1,.inl h2⟩
  · obtain ⟨b',eb⟩:=rightDecode c y (eq.symm.trans (congrArg tag e))
    subst x;subst y
    obtain ⟨q,h1,h2⟩:=DenselyOrdered.dense b b' ((liftRightIff c b b').mp h)
    exact ⟨Sum.inr q,.inr h1,.inr h2⟩
theorem orderDenseIff (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] :
    DenselyOrdered (α⊕β)↔DenselyOrdered α∧DenselyOrdered β := by
  constructor
  · intro inst
    let _ : DenselyOrdered (α⊕β):=inst
    refine ⟨⟨?_⟩,⟨?_⟩⟩
    · intro a b h
      obtain ⟨x,h1,h2⟩:=DenselyOrdered.dense (Sum.inl a:α⊕β) (Sum.inl b) (Sum.LiftRel.inl h)
      obtain ⟨q,e⟩:=leftDecode c x (liftTag h1).symm
      subst x
      exact ⟨q,(liftLeftIff c a q).mp h1,(liftLeftIff c q b).mp h2⟩
    · intro a b h
      obtain ⟨x,h1,h2⟩:=DenselyOrdered.dense (Sum.inr a:α⊕β) (Sum.inr b) (Sum.LiftRel.inr h)
      obtain ⟨q,e⟩:=rightDecode c x (liftTag h1).symm
      subst x
      exact ⟨q,(liftRightIff c a q).mp h1,(liftRightIff c q b).mp h2⟩
  · intro h;exact @orderDense c α β _ _ h.1 h.2
end Peanlib.ScopeSumOrder


namespace Peanlib.ScopeSumLexOrder
open Peanlib.SumBasicExact Peanlib.SumRelationExact Peanlib.ScopeSumOrder
universe u v
theorem lexRebuild (c:Cert) {α:Type u} {β:Type v} {r:α→α→Prop} {s:β→β→Prop} {x y:α⊕β} (h:Sum.Lex r s x y) :
    Sum.Lex r s x y := by
  rcases caseTag c x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag c y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · exact (lexLeftIff c a b).mpr ((lexLeftIff c a b).mp h)
  · exact .sep _ _
  · exact False.elim (lexNoRev c b a h)
  · exact (lexRightIff c a b).mpr ((lexRightIff c a b).mp h)
theorem liftToLexPA (c:Cert) {α:Type u} {β:Type v} {r:α→α→Prop} {s:β→β→Prop} {x y:α⊕β} (h:Sum.LiftRel r s x y) :
    Sum.Lex r s x y := by
  have eq:=liftTag h
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩
  · obtain ⟨q,eqy⟩:=leftDecode c y (eq.symm.trans (congrArg tag e))
    subst x;subst y
    exact .inl ((liftLeftIff c a q).mp h)
  · obtain ⟨q,eqy⟩:=rightDecode c y (eq.symm.trans (congrArg tag e))
    subst x;subst y
    exact .inr ((liftRightIff c b q).mp h)
theorem lexNoMin (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [NoMinOrder α] [NoMinOrder β] :
    NoMinOrder (Lex (α⊕β)) := by
  constructor
  intro x
  change ∃ b:α⊕β,Sum.Lex (·<·) (·<·) b x
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · obtain ⟨a',ha⟩:=NoMinOrder.exists_lt a
    exact ⟨Sum.inl a', (lexLeftIff c a' a).mpr ha⟩
  · obtain ⟨b',hb⟩:=NoMinOrder.exists_lt b
    exact ⟨Sum.inr b', (lexRightIff c b' b).mpr hb⟩
theorem lexNoMax (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [NoMaxOrder α] [NoMaxOrder β] :
    NoMaxOrder (Lex (α⊕β)) := by
  constructor
  intro x
  change ∃ b:α⊕β,Sum.Lex (·<·) (·<·) x b
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · obtain ⟨a',ha⟩:=NoMaxOrder.exists_gt a
    exact ⟨Sum.inl a', (lexLeftIff c a a').mpr ha⟩
  · obtain ⟨b',hb⟩:=NoMaxOrder.exists_gt b
    exact ⟨Sum.inr b', (lexRightIff c b b').mpr hb⟩
theorem lexNoMinNonempty (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [NoMinOrder α] [Nonempty α] :
    NoMinOrder (Lex (α⊕β)) := by
  constructor
  intro x
  change ∃ b:α⊕β,Sum.Lex (·<·) (·<·) b x
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · obtain ⟨a',ha⟩:=NoMinOrder.exists_lt a
    exact ⟨Sum.inl a', (lexLeftIff c a' a).mpr ha⟩
  · obtain ⟨a⟩:=show Nonempty α from inferInstance
    exact ⟨Sum.inl a,.sep _ _⟩
theorem lexNoMaxNonempty (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [NoMaxOrder β] [Nonempty β] :
    NoMaxOrder (Lex (α⊕β)) := by
  constructor
  intro x
  change ∃ b:α⊕β,Sum.Lex (·<·) (·<·) x b
  rcases caseTag c x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · obtain ⟨b⟩:=show Nonempty β from inferInstance
    exact ⟨Sum.inr b,.sep _ _⟩
  · obtain ⟨b',hb⟩:=NoMaxOrder.exists_gt b
    exact ⟨Sum.inr b', (lexRightIff c b b').mpr hb⟩
theorem lexDenseMax (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [DenselyOrdered α] [DenselyOrdered β] [NoMaxOrder α] :
    DenselyOrdered (Lex (α⊕β)) := by
  constructor
  intro x y h
  change ∃ z:α⊕β,Sum.Lex (·<·) (·<·) x z∧Sum.Lex (·<·) (·<·) z y
  rcases caseTag c x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag c y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · obtain ⟨q,h1,h2⟩:=DenselyOrdered.dense a b ((lexLeftIff c a b).mp h)
    exact ⟨Sum.inl q,.inl h1,.inl h2⟩
  · obtain ⟨q,hq⟩:=NoMaxOrder.exists_gt a
    exact ⟨Sum.inl q,.inl hq,.sep _ _⟩
  · exact False.elim (lexNoRev c b a h)
  · obtain ⟨q,h1,h2⟩:=DenselyOrdered.dense a b ((lexRightIff c a b).mp h)
    exact ⟨Sum.inr q,.inr h1,.inr h2⟩
theorem lexDenseMin (c:Cert) {α:Type u} {β:Type v} [LT α] [LT β] [DenselyOrdered α] [DenselyOrdered β] [NoMinOrder β] :
    DenselyOrdered (Lex (α⊕β)) := by
  constructor
  intro x y h
  change ∃ z:α⊕β,Sum.Lex (·<·) (·<·) x z∧Sum.Lex (·<·) (·<·) z y
  rcases caseTag c x with ⟨a,ea⟩|⟨a,ea⟩ <;> rcases caseTag c y with ⟨b,eb⟩|⟨b,eb⟩ <;> subst x <;> subst y
  · obtain ⟨q,h1,h2⟩:=DenselyOrdered.dense a b ((lexLeftIff c a b).mp h)
    exact ⟨Sum.inl q,.inl h1,.inl h2⟩
  · obtain ⟨q,hq⟩:=NoMinOrder.exists_lt b
    exact ⟨Sum.inr q,.sep _ _,.inr hq⟩
  · exact False.elim (lexNoRev c b a h)
  · obtain ⟨q,h1,h2⟩:=DenselyOrdered.dense a b ((lexRightIff c a b).mp h)
    exact ⟨Sum.inr q,.inr h1,.inr h2⟩
theorem lexLeftView (c:Cert) {α:Type u} {β:Type v} (a:α) : (Sum.inl a:α⊕β)=Sum.inl a := by
  obtain ⟨q,e⟩:=leftDecode c (Sum.inl a:α⊕β) rfl
  exact e.trans (congrArg Sum.inl (Sum.inl.inj e).symm)
theorem lexRightView (c:Cert) {α:Type u} {β:Type v} (b:β) : (Sum.inr b:α⊕β)=Sum.inr b := by
  obtain ⟨q,e⟩:=rightDecode c (Sum.inr b:α⊕β) rfl
  exact e.trans (congrArg Sum.inr (Sum.inr.inj e).symm)
end Peanlib.ScopeSumLexOrder

universe u v w

namespace Peanlib.ScopeListSum
theorem scopeExact_sum_lex_order_d973dedf57e61730 : ∀ {α:Type u} {β:Type v} [LE α] [LE β] {a b:α⊕β},Sum.Lex (·≤·) (·≤·) a b↔Sum.Lex (·≤·) (·≤·) a b := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact ⟨Peanlib.ScopeSumLexOrder.lexRebuild certificate,Peanlib.ScopeSumLexOrder.lexRebuild certificate⟩

theorem scopeExact_sum_lex_order_c65d0788c73c7b0c : ∀ {α:Type u} {β:Type v} [LT α] [LT β] {a b:α⊕β},Sum.Lex (·<·) (·<·) a b↔Sum.Lex (·<·) (·<·) a b := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact ⟨Peanlib.ScopeSumLexOrder.lexRebuild certificate,Peanlib.ScopeSumLexOrder.lexRebuild certificate⟩

theorem scopeExact_sum_lex_order_89b2d91d3ace80b9 : ∀ {α:Type u} {β:Type v} [LE α] [LE β] {a b:α⊕β},Sum.Lex (·≤·) (·≤·) a b↔Sum.Lex (·≤·) (·≤·) a b := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact ⟨Peanlib.ScopeSumLexOrder.lexRebuild certificate,Peanlib.ScopeSumLexOrder.lexRebuild certificate⟩

theorem scopeExact_sum_lex_order_481a47601669910d : ∀ {α:Type u} {β:Type v} [LT α] [LT β] {a b:α⊕β},Sum.Lex (·<·) (·<·) a b↔Sum.Lex (·<·) (·<·) a b := by
  intro α β inst1 inst2 a b
  have certificate := Replay.exportedNegative
  exact ⟨Peanlib.ScopeSumLexOrder.lexRebuild certificate,Peanlib.ScopeSumLexOrder.lexRebuild certificate⟩

theorem scopeExact_sum_lex_order_92478a284d42602b : ∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {a b:α⊕β},Sum.LiftRel (·≤·) (·≤·) a b → Sum.Lex (·≤·) (·≤·) a b := by
  intro α β inst1 inst2 a b h
  have certificate := Replay.exportedNegative
  exact Peanlib.ScopeSumLexOrder.liftToLexPA certificate h

theorem scopeExact_sum_lex_order_124556baf08d6611 : ∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {a b:α⊕β},Sum.LiftRel (·<·) (·<·) a b → Sum.Lex (·<·) (·<·) a b := by
  intro α β inst1 inst2 a b h
  have certificate := Replay.exportedNegative
  exact Peanlib.ScopeSumLexOrder.liftToLexPA certificate h

theorem scopeExact_sum_lex_order_6459e4a69bfc2878 : ∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {a b:α},a≤b → Sum.Lex (·≤·) (·≤·) (Sum.inl a:α⊕β) (Sum.inl b) := by
  intro α β inst1 inst2 a b h
  have certificate := Replay.exportedNegative
  exact (Peanlib.SumRelationExact.lexLeftIff certificate a b).mpr h

theorem scopeExact_sum_lex_order_bce108434018b125 : ∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {a b:β},a≤b → Sum.Lex (·≤·) (·≤·) (Sum.inr a:α⊕β) (Sum.inr b) := by
  intro α β inst1 inst2 a b h
  have certificate := Replay.exportedNegative
  exact (Peanlib.SumRelationExact.lexRightIff certificate a b).mpr h

theorem scopeExact_sum_lex_order_a19c04db421e42d2 : ∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {a b:α},a<b → Sum.Lex (·<·) (·<·) (Sum.inl a:α⊕β) (Sum.inl b) := by
  intro α β inst1 inst2 a b h
  have certificate := Replay.exportedNegative
  exact (Peanlib.SumRelationExact.lexLeftIff certificate a b).mpr h

theorem scopeExact_sum_lex_order_fc9ced9293ccfdae : ∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {a b:β},a<b → Sum.Lex (·<·) (·<·) (Sum.inr a:α⊕β) (Sum.inr b) := by
  intro α β inst1 inst2 a b h
  have certificate := Replay.exportedNegative
  exact (Peanlib.SumRelationExact.lexRightIff certificate a b).mpr h

theorem scopeExact_sum_lex_order_c24f867a408f404f : ∀ {α:Type u} {β:Type v} [LE α] [OrderBot α] [LE β],(Sum.inl (⊥:α):α⊕β)=Sum.inl ⊥ := by
  intro α β inst1 bot1 inst2
  have certificate := Replay.exportedNegative
  exact Peanlib.ScopeSumLexOrder.lexLeftView certificate ⊥

theorem scopeExact_sum_lex_order_4da43b9c3870a7c1 : ∀ {α:Type u} {β:Type v} [LE α] [LE β] [OrderTop β],(Sum.inr (⊤:β):α⊕β)=Sum.inr ⊤ := by
  intro α β inst1 inst2 top1
  have certificate := Replay.exportedNegative
  exact Peanlib.ScopeSumLexOrder.lexRightView certificate ⊤

theorem scopeExact_sum_lex_order_2e9f2c648a23fd13 : ∀ {α:Type u} {β:Type v} [LT α] [LT β] [NoMinOrder α] [NoMinOrder β],NoMinOrder (Lex (α⊕β)) := by
  intro α β inst1 inst2 min1 min2
  have certificate := Replay.exportedNegative
  exact Peanlib.ScopeSumLexOrder.lexNoMin certificate

theorem scopeExact_sum_lex_order_1d18fd753ceb9938 : ∀ {α:Type u} {β:Type v} [LT α] [LT β] [NoMaxOrder α] [NoMaxOrder β],NoMaxOrder (Lex (α⊕β)) := by
  intro α β inst1 inst2 max1 max2
  have certificate := Replay.exportedNegative
  exact Peanlib.ScopeSumLexOrder.lexNoMax certificate

theorem scopeExact_sum_lex_order_c5e8fb57c90fce6b : ∀ {α:Type u} {β:Type v} [LT α] [LT β] [NoMinOrder α] [Nonempty α],NoMinOrder (Lex (α⊕β)) := by
  intro α β inst1 inst2 min1 ne1
  have certificate := Replay.exportedNegative
  exact Peanlib.ScopeSumLexOrder.lexNoMinNonempty certificate

theorem scopeExact_sum_lex_order_00509327db90715d : ∀ {α:Type u} {β:Type v} [LT α] [LT β] [NoMaxOrder β] [Nonempty β],NoMaxOrder (Lex (α⊕β)) := by
  intro α β inst1 inst2 max1 ne1
  have certificate := Replay.exportedNegative
  exact Peanlib.ScopeSumLexOrder.lexNoMaxNonempty certificate

theorem scopeExact_sum_lex_order_c7d8cdea43ed4157 : ∀ {α:Type u} {β:Type v} [LT α] [LT β] [DenselyOrdered α] [DenselyOrdered β] [NoMaxOrder α],DenselyOrdered (Lex (α⊕β)) := by
  intro α β inst1 inst2 d1 d2 max1
  have certificate := Replay.exportedNegative
  exact Peanlib.ScopeSumLexOrder.lexDenseMax certificate

theorem scopeExact_sum_lex_order_14ce9358b7a87b4c : ∀ {α:Type u} {β:Type v} [LT α] [LT β] [DenselyOrdered α] [DenselyOrdered β] [NoMinOrder β],DenselyOrdered (Lex (α⊕β)) := by
  intro α β inst1 inst2 d1 d2 min1
  have certificate := Replay.exportedNegative
  exact Peanlib.ScopeSumLexOrder.lexDenseMin certificate

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_d973dedf57e61730
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_c65d0788c73c7b0c
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_89b2d91d3ace80b9
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_481a47601669910d
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_92478a284d42602b
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_124556baf08d6611
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_6459e4a69bfc2878
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_bce108434018b125
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_a19c04db421e42d2
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_fc9ced9293ccfdae
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_c24f867a408f404f
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_4da43b9c3870a7c1
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_2e9f2c648a23fd13
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_1d18fd753ceb9938
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_c5e8fb57c90fce6b
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_00509327db90715d
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_c7d8cdea43ed4157
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_14ce9358b7a87b4c

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.toLex_le_toLex
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_d973dedf57e61730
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_d973dedf57e61730

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.toLex_lt_toLex
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_c65d0788c73c7b0c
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_c65d0788c73c7b0c

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.le_def
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_89b2d91d3ace80b9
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_89b2d91d3ace80b9

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.lt_def
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_481a47601669910d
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_481a47601669910d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.toLex_mono
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_92478a284d42602b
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_92478a284d42602b

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.toLex_strictMono
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_124556baf08d6611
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_124556baf08d6611

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.inl_mono
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_6459e4a69bfc2878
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_6459e4a69bfc2878

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.inr_mono
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_bce108434018b125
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_bce108434018b125

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.inl_strictMono
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_a19c04db421e42d2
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_a19c04db421e42d2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.inr_strictMono
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_fc9ced9293ccfdae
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_fc9ced9293ccfdae

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.inl_bot
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_c24f867a408f404f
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_c24f867a408f404f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.inr_top
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_4da43b9c3870a7c1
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_4da43b9c3870a7c1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.noMinOrder
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_2e9f2c648a23fd13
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_2e9f2c648a23fd13

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.noMaxOrder
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_1d18fd753ceb9938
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_1d18fd753ceb9938

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.noMinOrder_of_nonempty
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_c5e8fb57c90fce6b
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_c5e8fb57c90fce6b

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.noMaxOrder_of_nonempty
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_00509327db90715d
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_00509327db90715d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.denselyOrdered_of_noMaxOrder
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_c7d8cdea43ed4157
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_c7d8cdea43ed4157

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sum.Lex.denselyOrdered_of_noMinOrder
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_lex_order_14ce9358b7a87b4c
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_lex_order_14ce9358b7a87b4c
