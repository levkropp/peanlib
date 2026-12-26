import Lean.Util.CollectAxioms
import Mathlib.Data.Sum.Basic
import Mathlib.Data.Sum.Order
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Prod.Lex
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

namespace Peanlib.ScopeListSum
theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)

theorem addSub {x y : Nat} (h : x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩ := Nat.le.dest h
  exact (congrArg (fun v => x+v) (readSub e)).symm.trans e

theorem splitFuel (m : Nat) (hm : 0<m) (fuel n : Nat) (hn : n<fuel) :
    m * Nat.div.go m hm fuel n hn + Nat.modCore.go m hm fuel n hn = n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h : m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_ * _),Nat.add_assoc]
      exact (congrArg (fun r => m+r) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h,dif_neg h]; exact Nat.zero_add _

theorem splitCore {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact splitFuel m hm _ n _

theorem remSmall {m n : Nat} (h : n<m) : Nat.modCore n m=n := by
  have hm : 0<m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]

theorem splitNat {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+n%m=n := by
  have e : n%m=Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h : m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (fun r => m*(n/m)+r) e).trans (splitCore hm n)

theorem digitDecrease {b n : Nat} (hb : 2 ≤ b) (hn : 0<n) : n/b<n := by
  apply Nat.lt_of_not_ge
  intro h
  have bp : 0<b := Nat.lt_of_lt_of_le (by decide : 0<2) hb
  have split := splitNat bp n
  have qle : n+n ≤ n/b+n/b := Nat.add_le_add h h
  have dle : n/b+n/b ≤ b*(n/b) := by
    have a := Nat.mul_le_mul_right (n/b) hb
    rw [show 2*(n/b)=(n/b)+(n/b) from (Nat.succ_mul 1 _).trans (congrArg (fun x=>x+n/b) (Nat.one_mul _))] at a
    exact a
  have rle : b*(n/b) ≤ n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq split)
  have bad := Nat.le_trans (Nat.le_trans qle dle) rle
  exact Nat.not_lt_of_ge bad ((Nat.add_zero n) ▸ Nat.add_lt_add_left hn n)

end Peanlib.ScopeListSum
namespace Peanlib.ScopeListSum

abbrev NatPS := PSigma (fun _ : Nat => Nat)

def bitPairMeasure (p : NatPS) : Nat := PSigma.casesOn p (fun n _=>n)

def cleanBitwiseStep (f : Bool→Bool→Bool) (p : NatPS)
    (rec : (q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat) : Nat :=
  PSigma.casesOn (motive := fun p : NatPS => ((q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat)→Nat) p
    (fun n m r =>
      if h : n=0 then
        if _h' : f false true=true then m else 0
      else if _h' : m=0 then
        if _h'' : f true false=true then n else 0
      else
        let n' := n/2
        let m' := m/2
        let b1 := n%2=1
        let b2 := m%2=1
        let val := r ⟨n',m'⟩ (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero h))
        if _h'' : f (decide b1) (decide b2)=true then val+val+1 else val+val) rec

def cleanNatBitwise (f : Bool→Bool→Bool) (n m : Nat) : Nat :=
  WellFounded.Nat.fix bitPairMeasure (cleanBitwiseStep f) ⟨n,m⟩

def cleanLand (n m : Nat) : Nat := cleanNatBitwise and n m

end Peanlib.ScopeListSum


namespace Peanlib.ScopeProdCompare
open Peanlib.SumBasicExact
universe u v
def ordCode : Ordering→Unit⊕(Unit⊕Unit)
  | .lt=>.inl ()
  | .eq=>.inr (.inl ())
  | .gt=>.inr (.inr ())
theorem ordCasesPA (cert:Cert) (o:Ordering) : o=.lt∨o=.eq∨o=.gt := by
  rcases caseTag cert (ordCode o) with ⟨p,e⟩|⟨p,e⟩
  · left
    cases o with
    | lt=>rfl
    | eq=>cases e
    | gt=>cases e
  · rcases caseTag cert p with ⟨q,hq⟩|⟨q,hq⟩ <;> subst p
    · right;left
      cases o with
      | lt=>cases e
      | eq=>rfl
      | gt=>cases e
    · right;right
      cases o with
      | lt=>cases e
      | eq=>cases e
      | gt=>rfl
def ordHasNotBit (m n:Nat) : Prop := Peanlib.ScopeListSum.cleanLand 1 (Nat.shiftRight m n)≠1
noncomputable def ordThenSparseCF {motive:Ordering→Sort u} (t:Ordering) (eq:motive Ordering.eq)
    (other:ordHasNotBit 2 t.ctorIdx→motive t) : motive t :=
  @Ordering.rec (fun t=>(ordHasNotBit 2 t.ctorIdx→motive t)→motive t)
    (fun o=>o (show ordHasNotBit 2 0 from by unfold ordHasNotBit;decide))
    (fun _=>eq)
    (fun o=>o (show ordHasNotBit 2 2 from by unfold ordHasNotBit;decide)) t other
noncomputable def ordThenCF (a b:Ordering) : Ordering := ordThenSparseCF (motive:=fun _=>Ordering) a b (fun _=>a)
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst ``Ordering.then) (mkConst ``ordThenCF) | throwError "native Ordering.then sparse matcher defeq failed"
theorem ordThenSwapPA (cert:Cert) (a b:Ordering) : (ordThenCF a b).swap=ordThenCF a.swap b.swap := by
  rcases ordCasesPA cert a with e|e|e <;> subst a <;> rfl
noncomputable def prodLexCmp {α:Type u} {β:Type v} (f:α→α→Ordering) (g:β→β→Ordering) (p q:α×β) : Ordering :=
  ordThenCF (f p.1 q.1) (g p.2 q.2)
theorem cmpLexOrientedPA (cert:Cert) {α:Type u} {β:Type v} (f:α→α→Ordering) (g:β→β→Ordering)
    [Std.OrientedCmp f] [Std.OrientedCmp g] : Std.OrientedCmp (prodLexCmp f g) := by
  constructor
  intro p q
  have h1:f p.1 q.1=(f q.1 p.1).swap:=Std.OrientedCmp.eq_swap
  have h2:g p.2 q.2=(g q.2 p.2).swap:=Std.OrientedCmp.eq_swap
  unfold prodLexCmp
  rw [h1,h2,ordThenSwapPA cert]
end Peanlib.ScopeProdCompare

universe u v w z
open Peanlib.ScopeProdCompare

namespace Peanlib.ScopeListSum
theorem scopeExact_prod_compare_graph_cffe319caedff088 : ∀ {α:Type u} {β:Type v} [Ord α] [Ord β] [Std.OrientedOrd α] [Std.OrientedOrd β],Std.OrientedCmp (prodLexCmp (@compare α _) (@compare β _)) := by
  intro α β inst1 inst2 ord1 ord2
  have certificate := Replay.exportedNegative
  exact cmpLexOrientedPA certificate (@compare α _) (@compare β _)

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_prod_compare_graph_cffe319caedff088

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.instOrientedOrdLex
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_compare_graph_cffe319caedff088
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_compare_graph_cffe319caedff088
