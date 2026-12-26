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


namespace Peanlib.ScopeSumProjection
open Peanlib.SumBasicExact
universe u v w
def assocCF {α:Type u} {β:Type v} {γ:Type w} : (α⊕β)⊕γ→α⊕(β⊕γ)
  | .inl (.inl a)=>.inl a
  | .inl (.inr b)=>.inr (.inl b)
  | .inr d=>.inr (.inr d)
def assocInvCF {α:Type u} {β:Type v} {γ:Type w} : α⊕(β⊕γ)→(α⊕β)⊕γ
  | .inl a=>.inl (.inl a)
  | .inr (.inl b)=>.inl (.inr b)
  | .inr (.inr d)=>.inr d
inductive AssocGraph (α:Type u) (β:Type v) (γ:Type w) : ((α⊕β)⊕γ)→(α⊕(β⊕γ))→Prop
  | left (a:α) : AssocGraph α β γ (.inl (.inl a)) (.inl a)
  | middle (b:β) : AssocGraph α β γ (.inl (.inr b)) (.inr (.inl b))
  | right (d:γ) : AssocGraph α β γ (.inr d) (.inr (.inr d))
theorem assocGraphPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} (x:(α⊕β)⊕γ) :
    AssocGraph α β γ x (assocCF x) := by
  rcases caseTag cert x with ⟨p,e⟩|⟨d,e⟩ <;> subst x
  · rcases caseTag cert p with ⟨a,e⟩|⟨b,e⟩ <;> subst p
    · exact .left _
    · exact .middle _
  · exact .right _
theorem assocInvGraphPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} (y:α⊕(β⊕γ)) :
    AssocGraph α β γ (assocInvCF y) y := by
  rcases caseTag cert y with ⟨a,e⟩|⟨p,e⟩ <;> subst y
  · exact .left _
  · rcases caseTag cert p with ⟨b,e⟩|⟨d,e⟩ <;> subst p
    · exact .middle _
    · exact .right _
theorem assocGraphUnique {α:Type u} {β:Type v} {γ:Type w} {x:(α⊕β)⊕γ} {y z:α⊕(β⊕γ)}
    (h:AssocGraph α β γ x y) (g:AssocGraph α β γ x z) : y=z := by cases h <;> cases g <;> rfl
theorem assocInvGraphUnique {α:Type u} {β:Type v} {γ:Type w} {x z:(α⊕β)⊕γ} {y:α⊕(β⊕γ)}
    (h:AssocGraph α β γ x y) (g:AssocGraph α β γ z y) : x=z := by cases h <;> cases g <;> rfl
theorem assocApplyPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {x:(α⊕β)⊕γ} {y:α⊕(β⊕γ)}
    (h:AssocGraph α β γ x y) : assocCF x=y := assocGraphUnique (assocGraphPA cert x) h
theorem assocInvApplyPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {x:(α⊕β)⊕γ} {y:α⊕(β⊕γ)}
    (h:AssocGraph α β γ x y) : assocInvCF y=x := assocInvGraphUnique (assocInvGraphPA cert y) h

def sumIdCF {α:Type u} {β:Type v} : α⊕β→α⊕β | .inl a=>.inl a | .inr b=>.inr b
theorem sumIdGraphPA (cert:Cert) {α:Type u} {β:Type v} (x:α⊕β) : Sum.LiftRel Eq Eq x (sumIdCF x) := by
  rcases caseTag cert x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · exact .inl rfl
  · exact .inr rfl
theorem sumIdApplyPA (cert:Cert) {α:Type u} {β:Type v} (x:α⊕β) : sumIdCF x=x := by
  have h:=sumIdGraphPA cert x
  cases h with
  | inl e=>exact congrArg Sum.inl e.symm
  | inr e=>exact congrArg Sum.inr e.symm
inductive SwapGraph (α:Type u) (β:Type v) : (α⊕β)→(β⊕α)→Prop
  | left (a:α) : SwapGraph α β (.inl a) (.inr a)
  | right (b:β) : SwapGraph α β (.inr b) (.inl b)
def sumSwapCF {α:Type u} {β:Type v} : α⊕β→β⊕α | .inl a=>.inr a | .inr b=>.inl b
theorem sumSwapGraphPA (cert:Cert) {α:Type u} {β:Type v} (x:α⊕β) : SwapGraph α β x (sumSwapCF x) := by
  rcases caseTag cert x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · exact .left _
  · exact .right _
theorem sumSwapUnique {α:Type u} {β:Type v} {x:α⊕β} {y z:β⊕α} (h:SwapGraph α β x y) (g:SwapGraph α β x z) : y=z := by cases h <;> cases g <;> rfl
theorem sumSwapApplyPA (cert:Cert) {α:Type u} {β:Type v} {x:α⊕β} {y:β⊕α} (h:SwapGraph α β x y) : sumSwapCF x=y :=
  sumSwapUnique (sumSwapGraphPA cert x) h
def sumEmptyCF {α:Type u} {β:Type v} [IsEmpty β] : α⊕β→α | .inl a=>a | .inr b=>False.elim (IsEmpty.false b)
def emptySumCF {α:Type u} {β:Type v} [IsEmpty β] : β⊕α→α | .inr a=>a | .inl b=>False.elim (IsEmpty.false b)
theorem sumEmptyGraphPA (cert:Cert) {α:Type u} {β:Type v} [IsEmpty β] (x:α⊕β) : Sum.inl (sumEmptyCF x)=x := by
  rcases caseTag cert x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · rfl
  · exact False.elim (IsEmpty.false b)
theorem emptySumGraphPA (cert:Cert) {α:Type u} {β:Type v} [IsEmpty β] (x:β⊕α) : Sum.inr (emptySumCF x)=x := by
  rcases caseTag cert x with ⟨b,e⟩|⟨a,e⟩ <;> subst x
  · exact False.elim (IsEmpty.false b)
  · rfl

def botCF {α:Type u} : Option α→PUnit.{v+1}⊕α | none=>.inl PUnit.unit | some a=>.inr a
def botInvCF {α:Type u} : PUnit.{v+1}⊕α→Option α | .inl _=>none | .inr a=>some a
inductive BotGraph (α:Type u) : Option α→(PUnit.{v+1}⊕α)→Prop
  | bot (x:PUnit.{v+1}) : BotGraph α none (.inl x)
  | val (a:α) : BotGraph α (some a) (.inr a)
theorem botGraphPA (cert:Cert) {α:Type u} (x:Option α) : BotGraph.{u,v} α x (botCF x) := by
  rcases caseTag cert (botCF.{u,v} x) with ⟨p,e⟩|⟨a,e⟩
  · cases x with
    | none=>exact .bot _
    | some b=>exact False.elim (neqRL cert p b e)
  · cases x with
    | none=>exact False.elim (neqLR cert PUnit.unit a e)
    | some b=>exact .val _
theorem botInvGraphPA (cert:Cert) {α:Type u} (x:PUnit.{v+1}⊕α) : BotGraph α (botInvCF x) x := by
  rcases caseTag cert x with ⟨p,e⟩|⟨a,e⟩ <;> subst x
  · exact .bot _
  · exact .val _
theorem botUnique {α:Type u} {x:Option α} {y z:PUnit.{v+1}⊕α} (h:BotGraph α x y) (g:BotGraph α x z) : y=z := by
  cases h with
  | bot p=>cases g with | bot q=>cases p;cases q;rfl
  | val a=>cases g;rfl
theorem botInvUnique {α:Type u} {x z:Option α} {y:PUnit.{v+1}⊕α} (h:BotGraph α x y) (g:BotGraph α z y) : x=z := by cases h <;> cases g <;> rfl
theorem botApplyPA (cert:Cert) {α:Type u} {x:Option α} {y:PUnit.{v+1}⊕α} (h:BotGraph α x y) : botCF x=y := botUnique (botGraphPA cert x) h
theorem botInvApplyPA (cert:Cert) {α:Type u} {x:Option α} {y:PUnit.{v+1}⊕α} (h:BotGraph α x y) : botInvCF y=x := botInvUnique (botInvGraphPA cert y) h
def topCF {α:Type u} : Option α→α⊕PUnit.{v+1} | none=>.inr PUnit.unit | some a=>.inl a
def topInvCF {α:Type u} : α⊕PUnit.{v+1}→Option α | .inr _=>none | .inl a=>some a
inductive TopGraph (α:Type u) : Option α→(α⊕PUnit.{v+1})→Prop
  | top (x:PUnit.{v+1}) : TopGraph α none (.inr x)
  | val (a:α) : TopGraph α (some a) (.inl a)
theorem topGraphPA (cert:Cert) {α:Type u} (x:Option α) : TopGraph.{u,v} α x (topCF x) := by
  rcases caseTag cert (topCF.{u,v} x) with ⟨a,e⟩|⟨p,e⟩
  · cases x with
    | none=>exact False.elim (neqRL cert a PUnit.unit e)
    | some b=>exact .val _
  · cases x with
    | none=>exact .top _
    | some b=>exact False.elim (neqLR cert b p e)
theorem topInvGraphPA (cert:Cert) {α:Type u} (x:α⊕PUnit.{v+1}) : TopGraph α (topInvCF x) x := by
  rcases caseTag cert x with ⟨a,e⟩|⟨p,e⟩ <;> subst x
  · exact .val _
  · exact .top _
theorem topUnique {α:Type u} {x:Option α} {y z:α⊕PUnit.{v+1}} (h:TopGraph α x y) (g:TopGraph α x z) : y=z := by
  cases h with
  | top p=>cases g with | top q=>cases p;cases q;rfl
  | val a=>cases g;rfl
theorem topInvUnique {α:Type u} {x z:Option α} {y:α⊕PUnit.{v+1}} (h:TopGraph α x y) (g:TopGraph α z y) : x=z := by cases h <;> cases g <;> rfl
theorem topApplyPA (cert:Cert) {α:Type u} {x:Option α} {y:α⊕PUnit.{v+1}} (h:TopGraph α x y) : topCF x=y := topUnique (topGraphPA cert x) h
theorem topInvApplyPA (cert:Cert) {α:Type u} {x:Option α} {y:α⊕PUnit.{v+1}} (h:TopGraph α x y) : topInvCF y=x := topInvUnique (topInvGraphPA cert y) h
end Peanlib.ScopeSumProjection

universe u v w
open Peanlib.ScopeSumProjection

namespace Peanlib.ScopeListSum
theorem scopeExact_sum_projection_graph_2ac1b08224d753b1 : ∀ {α:Type u} {β:Type v} {γ:Type w} [LE α] [LE β] [LE γ] (a:α),assocCF (Sum.inl (Sum.inl a): (α⊕β)⊕γ)=Sum.inl a := by
  intro α β γ inst1 inst2 inst3 a
  have certificate := Replay.exportedNegative
  exact assocApplyPA certificate (.left a)

theorem scopeExact_sum_projection_graph_e5ce735e2543eed0 : ∀ {α:Type u} {β:Type v} {γ:Type w} [LE α] [LE β] [LE γ] (b:β),assocCF (Sum.inl (Sum.inr b): (α⊕β)⊕γ)=Sum.inr (Sum.inl b) := by
  intro α β γ inst1 inst2 inst3 b
  have certificate := Replay.exportedNegative
  exact assocApplyPA certificate (.middle b)

theorem scopeExact_sum_projection_graph_1b320ffa12986b59 : ∀ {α:Type u} {β:Type v} {γ:Type w} [LE α] [LE β] [LE γ] (d:γ),assocCF (Sum.inr d: (α⊕β)⊕γ)=Sum.inr (Sum.inr d) := by
  intro α β γ inst1 inst2 inst3 d
  have certificate := Replay.exportedNegative
  exact assocApplyPA certificate (.right d)

theorem scopeExact_sum_projection_graph_7eaed0a249dfce94 : ∀ {α:Type u} {β:Type v} {γ:Type w} [LE α] [LE β] [LE γ] (a:α),assocInvCF (Sum.inl a:α⊕(β⊕γ))=Sum.inl (Sum.inl a) := by
  intro α β γ inst1 inst2 inst3 a
  have certificate := Replay.exportedNegative
  exact assocInvApplyPA certificate (.left a)

theorem scopeExact_sum_projection_graph_c681b169f488e12f : ∀ {α:Type u} {β:Type v} {γ:Type w} [LE α] [LE β] [LE γ] (b:β),assocInvCF (Sum.inr (Sum.inl b):α⊕(β⊕γ))=Sum.inl (Sum.inr b) := by
  intro α β γ inst1 inst2 inst3 b
  have certificate := Replay.exportedNegative
  exact assocInvApplyPA certificate (.middle b)

theorem scopeExact_sum_projection_graph_3f4ba79b51022b98 : ∀ {α:Type u} {β:Type v} {γ:Type w} [LE α] [LE β] [LE γ] (d:γ),assocInvCF (Sum.inr (Sum.inr d):α⊕(β⊕γ))=Sum.inr d := by
  intro α β γ inst1 inst2 inst3 d
  have certificate := Replay.exportedNegative
  exact assocInvApplyPA certificate (.right d)

theorem scopeExact_sum_projection_graph_8558cc8d3a00faa2 : ∀ {α:Type u} {β:Type v} {γ:Type w} [LE α] [LE β] [LE γ] (a:α),assocCF (Sum.inl (Sum.inl a): (α⊕β)⊕γ)=Sum.inl a := by
  intro α β γ inst1 inst2 inst3 a
  have certificate := Replay.exportedNegative
  exact assocApplyPA certificate (.left a)

theorem scopeExact_sum_projection_graph_872b292201521687 : ∀ {α:Type u} {β:Type v} {γ:Type w} [LE α] [LE β] [LE γ] (b:β),assocCF (Sum.inl (Sum.inr b): (α⊕β)⊕γ)=Sum.inr (Sum.inl b) := by
  intro α β γ inst1 inst2 inst3 b
  have certificate := Replay.exportedNegative
  exact assocApplyPA certificate (.middle b)

theorem scopeExact_sum_projection_graph_dbbc3e92b15ebbf5 : ∀ {α:Type u} {β:Type v} {γ:Type w} [LE α] [LE β] [LE γ] (d:γ),assocCF (Sum.inr d: (α⊕β)⊕γ)=Sum.inr (Sum.inr d) := by
  intro α β γ inst1 inst2 inst3 d
  have certificate := Replay.exportedNegative
  exact assocApplyPA certificate (.right d)

theorem scopeExact_sum_projection_graph_2f9b3553c4cc940b : ∀ {α:Type u} {β:Type v} {γ:Type w} [LE α] [LE β] [LE γ] (a:α),assocInvCF (Sum.inl a:α⊕(β⊕γ))=Sum.inl (Sum.inl a) := by
  intro α β γ inst1 inst2 inst3 a
  have certificate := Replay.exportedNegative
  exact assocInvApplyPA certificate (.left a)

theorem scopeExact_sum_projection_graph_2aed3ef3389629a9 : ∀ {α:Type u} {β:Type v} {γ:Type w} [LE α] [LE β] [LE γ] (b:β),assocInvCF (Sum.inr (Sum.inl b):α⊕(β⊕γ))=Sum.inl (Sum.inr b) := by
  intro α β γ inst1 inst2 inst3 b
  have certificate := Replay.exportedNegative
  exact assocInvApplyPA certificate (.middle b)

theorem scopeExact_sum_projection_graph_63a2cc282bf39cb0 : ∀ {α:Type u} {β:Type v} {γ:Type w} [LE α] [LE β] [LE γ] (d:γ),assocInvCF (Sum.inr (Sum.inr d):α⊕(β⊕γ))=Sum.inr d := by
  intro α β γ inst1 inst2 inst3 d
  have certificate := Replay.exportedNegative
  exact assocInvApplyPA certificate (.right d)

theorem scopeExact_sum_projection_graph_8d27efdac0496145 : ∀ {α:Type u} {β:Type v} [LE α] [LE β] (a:α),sumIdCF (Sum.inl a:α⊕β)=Sum.inl a := by
  intro α β inst1 inst2 a
  have certificate := Replay.exportedNegative
  exact sumIdApplyPA certificate (Sum.inl a:α⊕β)

theorem scopeExact_sum_projection_graph_cf0d0626b0faf410 : ∀ {α:Type u} {β:Type v} [LE α] [LE β] (a:α),sumIdCF (Sum.inl a:α⊕β)=Sum.inl a := by
  intro α β inst1 inst2 a
  have certificate := Replay.exportedNegative
  exact sumIdApplyPA certificate (Sum.inl a:α⊕β)

theorem scopeExact_sum_projection_graph_8c8a861447e76dc1 : ∀ {α:Type u} {β:Type v} [LE α] [LE β] (b:β),sumIdCF (Sum.inr b:α⊕β)=Sum.inr b := by
  intro α β inst1 inst2 b
  have certificate := Replay.exportedNegative
  exact sumIdApplyPA certificate (Sum.inr b:α⊕β)

theorem scopeExact_sum_projection_graph_bc4a2faed9806d50 : ∀ {α:Type u} {β:Type v} [LE α] [LE β] (b:β),sumIdCF (Sum.inr b:α⊕β)=Sum.inr b := by
  intro α β inst1 inst2 b
  have certificate := Replay.exportedNegative
  exact sumIdApplyPA certificate (Sum.inr b:α⊕β)

theorem scopeExact_sum_projection_graph_0eb0f024583c42ee : ∀ {α:Type u} {β:Type v} [LE α] [LE β] (a:α),sumSwapCF (Sum.inl a:α⊕β)=Sum.inr a := by
  intro α β inst1 inst2 a
  have certificate := Replay.exportedNegative
  exact sumSwapApplyPA certificate (.left a)

theorem scopeExact_sum_projection_graph_9402da653a27fc75 : ∀ {α:Type u} {β:Type v} [LE α] [LE β] (b:β),sumSwapCF (Sum.inr b:α⊕β)=Sum.inl b := by
  intro α β inst1 inst2 b
  have certificate := Replay.exportedNegative
  exact sumSwapApplyPA certificate (.right b)

theorem scopeExact_sum_projection_graph_cac9af6970d99f41 : ∀ {α:Type u} {β:Type v} [LE α] [LE β] (b:β),sumSwapCF (Sum.inl b:β⊕α)=Sum.inr b := by
  intro α β inst1 inst2 b
  have certificate := Replay.exportedNegative
  exact sumSwapApplyPA certificate (.left b)

theorem scopeExact_sum_projection_graph_97aa5a128e465771 : ∀ {α:Type u} {β:Type v} [LE α] [LE β] (a:α),sumSwapCF (Sum.inr a:β⊕α)=Sum.inl a := by
  intro α β inst1 inst2 a
  have certificate := Replay.exportedNegative
  exact sumSwapApplyPA certificate (.right a)

theorem scopeExact_sum_projection_graph_22506830cad5cc2d : ∀ {α:Type u} {β:Type v} [LE α] [LE β] [IsEmpty β] (a:α),sumEmptyCF (Sum.inl a:α⊕β)=a := by
  intro α β inst1 inst2 empty a
  have certificate := Replay.exportedNegative
  exact Sum.inl.inj (sumEmptyGraphPA certificate (Sum.inl a:α⊕β))

theorem scopeExact_sum_projection_graph_28277e96546fca66 : ∀ {α:Type u} {β:Type v} [LE α] [LE β] [IsEmpty β] (a:α),emptySumCF (Sum.inr a:β⊕α)=a := by
  intro α β inst1 inst2 empty a
  have certificate := Replay.exportedNegative
  exact Sum.inr.inj (emptySumGraphPA certificate (Sum.inr a:β⊕α))

theorem scopeExact_sum_projection_graph_104c2a2be4326023 : ∀ {α:Type u} [LE α],botCF.{u,v} (none:Option α)=Sum.inl PUnit.unit := by
  intro α inst
  have certificate := Replay.exportedNegative
  exact botApplyPA certificate (.bot PUnit.unit)

theorem scopeExact_sum_projection_graph_34ce994961e15b07 : ∀ {α:Type u} [LE α] (a:α),botCF.{u,v} (some a)=Sum.inr a := by
  intro α inst a
  have certificate := Replay.exportedNegative
  exact botApplyPA certificate (.val a)

theorem scopeExact_sum_projection_graph_796c4b2320382350 : ∀ {α:Type u} [LE α] (x:PUnit.{v+1}),botInvCF (Sum.inl x:PUnit.{v+1}⊕α)=none := by
  intro α inst x
  have certificate := Replay.exportedNegative
  exact botInvApplyPA certificate (.bot x)

theorem scopeExact_sum_projection_graph_c4545d35dd070f00 : ∀ {α:Type u} [LE α] (a:α),botInvCF (Sum.inr a:PUnit.{v+1}⊕α)=some a := by
  intro α inst a
  have certificate := Replay.exportedNegative
  exact botInvApplyPA certificate (.val a)

theorem scopeExact_sum_projection_graph_24e3e692d4c81843 : ∀ {α:Type u} [LE α],topCF.{u,v} (none:Option α)=Sum.inr PUnit.unit := by
  intro α inst
  have certificate := Replay.exportedNegative
  exact topApplyPA certificate (.top PUnit.unit)

theorem scopeExact_sum_projection_graph_548fef67824034b5 : ∀ {α:Type u} [LE α] (a:α),topCF.{u,v} (some a)=Sum.inl a := by
  intro α inst a
  have certificate := Replay.exportedNegative
  exact topApplyPA certificate (.val a)

theorem scopeExact_sum_projection_graph_b2c853e22eb871fb : ∀ {α:Type u} [LE α] (x:PUnit.{v+1}),topInvCF (Sum.inr x:α⊕PUnit.{v+1})=none := by
  intro α inst x
  have certificate := Replay.exportedNegative
  exact topInvApplyPA certificate (.top x)

theorem scopeExact_sum_projection_graph_67246aa36d2fcd4a : ∀ {α:Type u} [LE α] (a:α),topInvCF (Sum.inl a:α⊕PUnit.{v+1})=some a := by
  intro α inst a
  have certificate := Replay.exportedNegative
  exact topInvApplyPA certificate (.val a)

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_2ac1b08224d753b1
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_e5ce735e2543eed0
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_1b320ffa12986b59
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_7eaed0a249dfce94
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_c681b169f488e12f
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_3f4ba79b51022b98
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_8558cc8d3a00faa2
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_872b292201521687
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_dbbc3e92b15ebbf5
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_2f9b3553c4cc940b
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_2aed3ef3389629a9
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_63a2cc282bf39cb0
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_8d27efdac0496145
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_cf0d0626b0faf410
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_8c8a861447e76dc1
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_bc4a2faed9806d50
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_0eb0f024583c42ee
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_9402da653a27fc75
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_cac9af6970d99f41
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_97aa5a128e465771
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_22506830cad5cc2d
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_28277e96546fca66
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_104c2a2be4326023
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_34ce994961e15b07
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_796c4b2320382350
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_c4545d35dd070f00
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_24e3e692d4c81843
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_548fef67824034b5
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_b2c853e22eb871fb
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_67246aa36d2fcd4a

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumAssoc_apply_inl_inl
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_2ac1b08224d753b1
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_2ac1b08224d753b1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumAssoc_apply_inl_inr
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_e5ce735e2543eed0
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_e5ce735e2543eed0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumAssoc_apply_inr
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_1b320ffa12986b59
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_1b320ffa12986b59

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumAssoc_symm_apply_inl
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_7eaed0a249dfce94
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_7eaed0a249dfce94

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumAssoc_symm_apply_inr_inl
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_c681b169f488e12f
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_c681b169f488e12f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumAssoc_symm_apply_inr_inr
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_3f4ba79b51022b98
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_3f4ba79b51022b98

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumLexAssoc_apply_inl_inl
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_8558cc8d3a00faa2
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_8558cc8d3a00faa2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumLexAssoc_apply_inl_inr
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_872b292201521687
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_872b292201521687

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumLexAssoc_apply_inr
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_dbbc3e92b15ebbf5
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_dbbc3e92b15ebbf5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumLexAssoc_symm_apply_inl
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_2f9b3553c4cc940b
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_2f9b3553c4cc940b

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumLexAssoc_symm_apply_inr_inl
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_2aed3ef3389629a9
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_2aed3ef3389629a9

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumLexAssoc_symm_apply_inr_inr
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_63a2cc282bf39cb0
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_63a2cc282bf39cb0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumDualDistrib_inl
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_8d27efdac0496145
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_8d27efdac0496145

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumDualDistrib_symm_inl
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_cf0d0626b0faf410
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_cf0d0626b0faf410

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumDualDistrib_inr
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_8c8a861447e76dc1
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_8c8a861447e76dc1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumDualDistrib_symm_inr
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_bc4a2faed9806d50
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_bc4a2faed9806d50

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumLexDualAntidistrib_inl
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_0eb0f024583c42ee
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_0eb0f024583c42ee

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumLexDualAntidistrib_inr
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_9402da653a27fc75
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_9402da653a27fc75

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumLexDualAntidistrib_symm_inl
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_cac9af6970d99f41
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_cac9af6970d99f41

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumLexDualAntidistrib_symm_inr
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_97aa5a128e465771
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_97aa5a128e465771

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.sumLexEmpty_apply_inl
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_22506830cad5cc2d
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_22506830cad5cc2d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `OrderIso.emptySumLex_apply_inr
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_28277e96546fca66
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_28277e96546fca66

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `WithBot.orderIsoPUnitSumLex_bot
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_104c2a2be4326023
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_104c2a2be4326023

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `WithBot.orderIsoPUnitSumLex_toLex
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_34ce994961e15b07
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_34ce994961e15b07

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `WithBot.orderIsoPUnitSumLex_symm_inl
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_796c4b2320382350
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_796c4b2320382350

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `WithBot.orderIsoPUnitSumLex_symm_inr
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_c4545d35dd070f00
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_c4545d35dd070f00

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `WithTop.orderIsoSumLexPUnit_top
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_24e3e692d4c81843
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_24e3e692d4c81843

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `WithTop.orderIsoSumLexPUnit_toLex
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_548fef67824034b5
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_548fef67824034b5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `WithTop.orderIsoSumLexPUnit_symm_inr
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_b2c853e22eb871fb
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_b2c853e22eb871fb

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `WithTop.orderIsoSumLexPUnit_symm_inl
  let proof := `Peanlib.ScopeListSum.scopeExact_sum_projection_graph_67246aa36d2fcd4a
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
#print axioms Peanlib.ScopeListSum.scopeExact_sum_projection_graph_67246aa36d2fcd4a
