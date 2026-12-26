import Lean.Util.CollectAxioms
import Mathlib.Data.Sum.Basic
import Mathlib.Data.Sum.Order
import Mathlib.Data.Prod.Basic
import Mathlib.Data.Sigma.Basic
import Mathlib.Data.Sigma.Lex
import Mathlib.Data.Sigma.Order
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


namespace Peanlib.ScopeProdPair
open Peanlib.SumBasicExact
universe u v w z
def pairCell {α:Type u} {β:Type v} (p:α×β) (i:Nat) : α⊕β :=
  if i=0 then .inl p.1 else .inr p.2
theorem pairCellEqPA (cert:Cert) {α:Type u} {β:Type v} (p q:α×β) (h1:p.1=q.1) (h2:p.2=q.2)
    (i:Nat) (hi:i<2) : pairCell p i=pairCell q i := by
  by_cases e:i=0
  · subst i;exact congrArg Sum.inl h1
  · have h:=bitOne cert hi e
    subst i;exact congrArg Sum.inr h2
theorem pairFromGraphPA (cert:Cert) {α:Type u} {β:Type v} (p q:α×β)
    (h:∀ i:Nat,i<2→pairCell p i=pairCell q i) : p=q := by
  have e0:=h 0 (Nat.lt_trans (order01 cert) (Nat.lt_succ_self 1))
  have e1:=h 1 (Nat.lt_succ_self 1)
  exact Prod.ext (Sum.inl.inj e0) (Sum.inr.inj e1)
theorem pairFromComponentsPA (cert:Cert) {α:Type u} {β:Type v} (p q:α×β) (h1:p.1=q.1) (h2:p.2=q.2) : p=q :=
  pairFromGraphPA cert p q (pairCellEqPA cert p q h1 h2)
theorem pairEqPA (cert:Cert) {α:Type u} {β:Type v} (p q:α×β) : p=q↔p.1=q.1∧p.2=q.2 := by
  constructor
  · intro h
    have he:∀ i:Nat,pairCell p i=pairCell q i:=fun i=>congrArg (fun t=>pairCell t i) h
    exact ⟨Sum.inl.inj (he 0),Sum.inr.inj (he 1)⟩
  · intro h;exact pairFromComponentsPA cert p q h.1 h.2
theorem pairEtaPA (cert:Cert) {α:Type u} {β:Type v} (p:α×β) : (p.1,p.2)=p :=
  pairFromComponentsPA cert _ _ rfl rfl
theorem pairForallPA (cert:Cert) {α:Type u} {β:Type v} (p:α→β→Prop) :
    (∀ x:α×β,p x.1 x.2)↔∀ a b,p a b := by
  constructor
  · intro h a b
    exact h (a,b)
  · intro h x
    have e:=pairEtaPA cert x
    exact e ▸ h x.1 x.2
theorem pairExistsPA (cert:Cert) {α:Type u} {β:Type v} (p:α→β→Prop) :
    (∃ x:α×β,p x.1 x.2)↔∃ a b,p a b := by
  constructor
  · rintro ⟨x,h⟩
    exact ⟨x.1,x.2,h⟩
  · rintro ⟨a,b,h⟩
    exact ⟨(a,b),pairEtaPA cert (a,b) ▸ h⟩
theorem pairMapPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (f:α→γ) (g:β→δ) (p:α×β) :
    Prod.map f g p=(f p.1,g p.2) := pairFromComponentsPA cert _ _ rfl rfl
theorem pairSwapInvPA (cert:Cert) {α:Type u} {β:Type v} (p:α×β) : p.swap.swap=p := pairFromComponentsPA cert _ _ rfl rfl
theorem pairSwapIffPA (cert:Cert) {α:Type u} {β:Type v} (p:α×β) (q:β×α) :
    p.swap=q↔p=q.swap := by
  constructor
  · intro h;exact (pairSwapInvPA cert p).symm.trans (congrArg Prod.swap h)
  · intro h;exact (congrArg Prod.swap h).trans (pairSwapInvPA cert q)
theorem pairSwapInjPA (cert:Cert) {α:Type u} {β:Type v} : Function.Injective (@Prod.swap α β) := by
  intro p q h
  exact (pairSwapInvPA cert p).symm.trans ((congrArg Prod.swap h).trans (pairSwapInvPA cert q))
theorem pairSwapSurjPA (cert:Cert) {α:Type u} {β:Type v} : Function.Surjective (@Prod.swap α β) :=
  fun q=>⟨q.swap,pairSwapInvPA cert q⟩
theorem pairFstSurjPA (cert:Cert) {α:Type u} {β:Type v} [Nonempty β] : Function.Surjective (@Prod.fst α β) := by
  intro a
  obtain ⟨b⟩:=show Nonempty β from inferInstance
  exact ⟨(a,b),congrArg Prod.fst (pairEtaPA cert (a,b))⟩
theorem pairSndSurjPA (cert:Cert) {α:Type u} {β:Type v} [Nonempty α] : Function.Surjective (@Prod.snd α β) := by
  intro b
  obtain ⟨a⟩:=show Nonempty α from inferInstance
  exact ⟨(a,b),congrArg Prod.snd (pairEtaPA cert (a,b))⟩
theorem pairFstInjPA (cert:Cert) {α:Type u} {β:Type v} [Subsingleton β] :
    Function.Injective (@Prod.fst α β) := fun p q h=>pairFromComponentsPA cert p q h (Subsingleton.elim _ _)
theorem pairSndInjPA (cert:Cert) {α:Type u} {β:Type v} [Subsingleton α] :
    Function.Injective (@Prod.snd α β) := fun p q h=>pairFromComponentsPA cert p q (Subsingleton.elim _ _) h
theorem pairFstEqIffPA (cert:Cert) {α:Type u} {β:Type v} (p:α×β) (a:α) : p.1=a↔p=(a,p.2) := by
  constructor
  · intro h;exact pairFromComponentsPA cert _ _ h rfl
  · intro h;exact (pairEqPA cert p (a,p.2)).mp h |>.1
theorem pairSndEqIffPA (cert:Cert) {α:Type u} {β:Type v} (p:α×β) (b:β) : p.2=b↔p=(p.1,b) := by
  constructor
  · intro h;exact pairFromComponentsPA cert _ _ rfl h
  · intro h;exact (pairEqPA cert p (p.1,b)).mp h |>.2
theorem pairSwapSemiconjPA (cert:Cert) {α:Type u} {β:Type v} (f:α→α) (g:β→β) :
    Function.Semiconj Prod.swap (Prod.map f g) (Prod.map g f) := by
  intro p
  exact pairFromComponentsPA cert _ _ rfl rfl
end Peanlib.ScopeProdPair


namespace Peanlib.ScopeSigmaPair
open Peanlib.SumBasicExact Peanlib.ScopeProdPair
universe u v w z
def sigmaCell {α:Type u} {β:α→Type v} (p q:Sigma β) (i:Nat) : Prop :=
  if i=0 then p.fst=q.fst else HEq p.snd q.snd
theorem sigmaCellPA (cert:Cert) {α:Type u} {β:α→Type v} (p q:Sigma β)
    (h1:p.fst=q.fst) (h2:HEq p.snd q.snd) (i:Nat) (hi:i<2) : sigmaCell p q i := by
  by_cases e:i=0
  · subst i;exact h1
  · have e1:=bitOne cert hi e;subst i;exact h2
theorem sigmaFromGraphPA (cert:Cert) {α:Type u} {β:α→Type v} (p q:Sigma β) (h:∀ i:Nat,i<2→sigmaCell p q i) : p=q := by
  have h1:p.fst=q.fst:=h 0 (Nat.lt_trans (order01 cert) (Nat.lt_succ_self 1))
  have h2:HEq p.snd q.snd:=h 1 (Nat.lt_succ_self 1)
  cases p with
  | mk a x=>
    cases q with
    | mk b y=>
      change a=b at h1
      subst b
      have e:x=y:=eq_of_heq h2
      subst y;rfl
theorem sigmaFromComponentsPA (cert:Cert) {α:Type u} {β:α→Type v} (p q:Sigma β)
    (h1:p.fst=q.fst) (h2:HEq p.snd q.snd) : p=q :=
  sigmaFromGraphPA cert p q (sigmaCellPA cert p q h1 h2)
theorem sigmaEqIffPA (cert:Cert) {α:Type u} {β:α→Type v} (p q:Sigma β) : p=q↔p.fst=q.fst∧HEq p.snd q.snd := by
  constructor
  · intro h;cases h;exact ⟨rfl,HEq.rfl⟩
  · rintro ⟨h1,h2⟩;exact sigmaFromComponentsPA cert p q h1 h2
theorem sigmaEtaPA (cert:Cert) {α:Type u} {β:α→Type v} (p:Sigma β) : Sigma.mk p.fst p.snd=p :=
  sigmaFromComponentsPA cert _ _ rfl HEq.rfl
theorem sigmaTransportPA (cert:Cert) {α:Type u} {β:α→Type v} {p q:Sigma β} (h:p.fst=q.fst)
    (e:(Eq.recOn h p.snd:β q.fst)=q.snd) : p=q := by
  have he:HEq p.snd q.snd:=by
    cases p with
    | mk a x=>
      cases q with
      | mk b y=>
        change a=b at h
        subst b
        exact heq_of_eq e
  exact sigmaFromComponentsPA cert p q h he
theorem sigmaMkInjPA (cert:Cert) {α:Type u} {β:α→Type v} {a:α} {x y:β a}
    (h:Sigma.mk a x=Sigma.mk a y) : x=y := eq_of_heq ((sigmaEqIffPA cert (Sigma.mk a x) (Sigma.mk a y)).mp h).2
theorem sigmaFunctionEqPA (cert:Cert) {α:Type u} {β:α→Type v} {γ:Type w} [Nonempty γ] {a b:α}
    {f:γ→β a} {g:γ→β b} (h:Sigma.mk a∘f=Sigma.mk b∘g) : a=b∧HEq f g := by
  obtain ⟨i⟩:=show Nonempty γ from inferInstance
  have e:a=b:=(sigmaEqIffPA cert (Sigma.mk a (f i)) (Sigma.mk b (g i))).mp (congrFun h i) |>.1
  subst b
  refine ⟨rfl,?_⟩
  let r:{k:γ→Sigma β // ∀ j,(k j).fst=a}:=⟨Sigma.mk a∘f,fun _=>rfl⟩
  let s:{k:γ→Sigma β // ∀ j,(k j).fst=a}:=⟨Sigma.mk a∘g,fun _=>rfl⟩
  have eq:r=s:=Subtype.ext h
  have ef:=congrArg (fun (t:{k:γ→Sigma β // ∀ j,(k j).fst=a}) (j:γ)=>
    cast (congrArg β (t.property j)) (t.val j).snd) eq
  exact heq_of_eq ef
theorem sigmaSubtypePA (cert:Cert) {α:Type u} {β:Type v} {p:α→β→Prop}
    {x y:Sigma fun a=>Subtype (p a)} (h1:x.fst=y.fst) (h2:(x.snd:β)=(y.snd:β)) : x=y := by
  cases x with
  | mk a x=>
    cases y with
    | mk b y=>
      change a=b at h1
      subst b
      have e:x=y:=Subtype.ext h2
      exact sigmaFromComponentsPA cert _ _ rfl (heq_of_eq e)
theorem sigmaForallPA (cert:Cert) {α:Type u} {β:α→Type v} (p:∀ a,β a→Prop) :
    (∀ a b,p a b)↔∀ x:Sigma β,p x.fst x.snd := by
  constructor
  · intro h x
    exact Eq.mp (congrArg (fun t:Sigma β=>p t.fst t.snd) (sigmaEtaPA cert x)) (h x.fst x.snd)
  · intro h a b;exact h (Sigma.mk a b)
theorem sigmaExistsPA (cert:Cert) {α:Type u} {β:α→Type v} (p:∀ a,β a→Prop) :
    (∃ a b,p a b)↔∃ x:Sigma β,p x.fst x.snd := by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨Sigma.mk a b,Eq.mp (congrArg (fun t:Sigma β=>p t.fst t.snd) (sigmaEtaPA cert (Sigma.mk a b))) h⟩
  · rintro ⟨x,h⟩;exact ⟨x.fst,x.snd,h⟩
theorem sigmaFstSurjPA (cert:Cert) {α:Type u} {β:α→Type v} (h:∀ a,Nonempty (β a)) :
    Function.Surjective (@Sigma.fst α β) := by
  intro a
  obtain ⟨b⟩:=h a
  exact ⟨Sigma.mk a b,congrArg Sigma.fst (sigmaEtaPA cert (Sigma.mk a b))⟩
theorem sigmaFstSurjIffPA (cert:Cert) {α:Type u} {β:α→Type v} :
    Function.Surjective (@Sigma.fst α β)↔∀ a,Nonempty (β a) := by
  constructor
  · intro h a
    obtain ⟨x,e⟩:=h a
    exact e ▸ Nonempty.intro x.snd
  · exact sigmaFstSurjPA cert
theorem sigmaFstInjPA (cert:Cert) {α:Type u} {β:α→Type v} (h:∀ a,Subsingleton (β a)) :
    Function.Injective (@Sigma.fst α β) := by
  intro p q e
  cases p with
  | mk a x=>
    cases q with
    | mk b y=>
      change a=b at e
      subst b
      exact sigmaFromComponentsPA cert _ _ rfl (heq_of_eq (@Subsingleton.elim _ (h a) x y))
theorem sigmaFstInjIffPA (cert:Cert) {α:Type u} {β:α→Type v} :
    Function.Injective (@Sigma.fst α β)↔∀ a,Subsingleton (β a) := by
  constructor
  · intro h a
    exact ⟨fun x y=>sigmaMkInjPA cert (h (show Sigma.fst (Sigma.mk a x)=Sigma.fst (Sigma.mk a y) from rfl))⟩
  · exact sigmaFstInjPA cert
theorem sigmaMapMkPA (cert:Cert) {α:Type u} {β:α→Type v} {γ:Type w} {δ:γ→Type z} (f:α→γ) (g:∀ a,β a→δ (f a)) (a:α) (b:β a) :
    Sigma.map f g (Sigma.mk a b)=Sigma.mk (f a) (g a b) := sigmaFromComponentsPA cert _ _ rfl HEq.rfl
theorem sigmaMapInjPA (cert:Cert) {α:Type u} {β:α→Type v} {γ:Type w} {δ:γ→Type z}
    (f:α→γ) (g:∀ a,β a→δ (f a)) (hf:Function.Injective f) (hg:∀ a,Function.Injective (g a)) :
    Function.Injective (Sigma.map f g) := by
  intro p q h
  cases p with
  | mk a x=>
    cases q with
    | mk b y=>
      have e:a=b:=hf ((sigmaEqIffPA cert (Sigma.map f g (Sigma.mk a x)) (Sigma.map f g (Sigma.mk b y))).mp h).1
      subst b
      have ex: x=y:=hg a (sigmaMkInjPA cert h)
      exact sigmaFromComponentsPA cert _ _ rfl (heq_of_eq ex)
theorem sigmaMapFiberInjPA (cert:Cert) {α:Type u} {β:α→Type v} {γ:Type w} {δ:γ→Type z}
    (f:α→γ) (g:∀ a,β a→δ (f a)) (h:Function.Injective (Sigma.map f g)) (a:α) : Function.Injective (g a) := by
  intro x y e
  have he:Sigma.map f g (Sigma.mk a x)=Sigma.map f g (Sigma.mk a y):=
    sigmaFromComponentsPA cert _ _ rfl (heq_of_eq e)
  exact sigmaMkInjPA cert (h he)
theorem sigmaMapInjIffPA (cert:Cert) {α:Type u} {β:α→Type v} {γ:Type w} {δ:γ→Type z}
    (f:α→γ) (g:∀ a,β a→δ (f a)) (hf:Function.Injective f) :
    Function.Injective (Sigma.map f g)↔∀ a,Function.Injective (g a) :=
  ⟨fun h=>sigmaMapFiberInjPA cert f g h,sigmaMapInjPA cert f g hf⟩
theorem sigmaMapSurjPA (cert:Cert) {α:Type u} {β:α→Type v} {γ:Type w} {δ:γ→Type z}
    (f:α→γ) (g:∀ a,β a→δ (f a)) (hf:Function.Surjective f) (hg:∀ a,Function.Surjective (g a)) :
    Function.Surjective (Sigma.map f g) := by
  intro q
  cases q with
  | mk a b=>
    obtain ⟨x,e⟩:=hf a
    subst a
    obtain ⟨y,ey⟩:=hg x b
    exact ⟨Sigma.mk x y,sigmaFromComponentsPA cert _ _ rfl (heq_of_eq ey)⟩
theorem prodToSigmaInjPA (cert:Cert) {α:Type u} {β:Type v} :
    Function.Injective (@Prod.toSigma α β) := by
  intro p q e
  have he:=(sigmaEqIffPA cert p.toSigma q.toSigma).mp e
  exact pairFromComponentsPA cert p q he.1 (eq_of_heq he.2)
theorem prodToSigmaFstPA (cert:Cert) {α:Type u} {β:Type v} (p:α×β) : p.toSigma.fst=p.fst :=
  congrArg Prod.fst (pairEtaPA cert p)
theorem prodToSigmaSndPA (cert:Cert) {α:Type u} {β:Type v} (p:α×β) : p.toSigma.snd=p.snd :=
  congrArg Prod.snd (pairEtaPA cert p)
theorem prodToSigmaMkPA (cert:Cert) {α:Type u} {β:Type v} (a:α) (b:β) :
    (a,b).toSigma=Sigma.mk (β:=fun _=>β) a b := sigmaFromComponentsPA cert _ _ rfl HEq.rfl
def psigmaCell {α:Sort u} {β:α→Sort v} (p q:PSigma β) (i:Nat) : Prop :=
  if i=0 then p.fst=q.fst else HEq p.snd q.snd
theorem psigmaCellPA (cert:Cert) {α:Sort u} {β:α→Sort v} (p q:PSigma β)
    (h1:p.fst=q.fst) (h2:HEq p.snd q.snd) (i:Nat) (hi:i<2) : psigmaCell p q i := by
  by_cases e:i=0
  · subst i;exact h1
  · have e1:=bitOne cert hi e;subst i;exact h2
theorem psigmaFromGraphPA (cert:Cert) {α:Sort u} {β:α→Sort v} (p q:PSigma β) (h:∀ i:Nat,i<2→psigmaCell p q i) : p=q := by
  have h1:p.fst=q.fst:=h 0 (Nat.lt_trans (order01 cert) (Nat.lt_succ_self 1))
  have h2:HEq p.snd q.snd:=h 1 (Nat.lt_succ_self 1)
  cases p with
  | mk a x=>
    cases q with
    | mk b y=>
      change a=b at h1
      subst b
      have e:x=y:=eq_of_heq h2
      subst y;rfl
theorem psigmaFromComponentsPA (cert:Cert) {α:Sort u} {β:α→Sort v} (p q:PSigma β)
    (h1:p.fst=q.fst) (h2:HEq p.snd q.snd) : p=q :=
  psigmaFromGraphPA cert p q (psigmaCellPA cert p q h1 h2)
theorem psigmaEqIffPA (cert:Cert) {α:Sort u} {β:α→Sort v} (p q:PSigma β) : p=q↔p.fst=q.fst∧HEq p.snd q.snd := by
  constructor
  · intro h;cases h;exact ⟨rfl,HEq.rfl⟩
  · rintro ⟨h1,h2⟩;exact psigmaFromComponentsPA cert p q h1 h2
theorem psigmaEtaPA (cert:Cert) {α:Sort u} {β:α→Sort v} (p:PSigma β) : PSigma.mk p.fst p.snd=p :=
  psigmaFromComponentsPA cert _ _ rfl HEq.rfl
theorem psigmaElimPA (cert:Cert) {α:Sort u} {β:α→Sort v} {γ:Sort w} (f:∀ a,β a→γ) (a:α) (b:β a) :
    PSigma.elim f (PSigma.mk a b)=f a b :=
  congrArg (PSigma.elim f) (psigmaEtaPA cert (PSigma.mk a b))
theorem psigmaSubtypePA (cert:Cert) {α:Sort u} {β:Sort v} {p:α→β→Prop}
    {x y:PSigma fun a=>Subtype (p a)} (h1:x.fst=y.fst) (h2:(x.snd:β)=(y.snd:β)) : x=y := by
  cases x with
  | mk a x=>
    cases y with
    | mk b y=>
      change a=b at h1
      subst b
      have e:x=y:=Subtype.ext h2
      exact psigmaFromComponentsPA cert _ _ rfl (heq_of_eq e)
end Peanlib.ScopeSigmaPair

namespace Peanlib.ScopeSigmaLex
open Peanlib.SumBasicExact Peanlib.ScopeSigmaPair
universe u v
def tagged {α:Type u} {β:α→Type v} (r:α→α→Prop) (s:∀ i,β i→β i→Prop) (p q:Sigma β) : Prop :=
  ∃ k:Nat,k<2 ∧ (k=0 → r p.1 q.1) ∧ (k=1 → ∃ e:p.1=q.1,s q.1 (e.rec p.2) q.2)
theorem lexToTag (c:Cert) {α:Type u} {β:α→Type v} {r:α→α→Prop} {s:∀ i,β i→β i→Prop} {p q:Sigma β} (h:Sigma.Lex r s p q) : tagged r s p q := by
  cases h with
  | left _ _ h=>exact ⟨0,Nat.lt_trans (order01 c) (Nat.lt_succ_self 1),fun _=>h,fun e=>False.elim (distinct c e)⟩
  | right _ _ h=>exact ⟨1,Nat.lt_succ_self 1,fun e=>False.elim (distinct c e.symm),fun _=>⟨rfl,h⟩⟩
theorem lexDecode {α:Type u} {β:α→Type v} {r:α→α→Prop} {s:∀ i,β i→β i→Prop} {p q:Sigma β}
    (h:r p.1 q.1 ∨ ∃ e:p.1=q.1,s q.1 (e.rec p.2) q.2) : Sigma.Lex r s p q := by
  cases p with
  | mk i a=>
    cases q with
    | mk j b=>
      cases h with
      | inl h=>exact .left a b h
      | inr h=>obtain ⟨e,h⟩:=h;change i=j at e;subst j;exact .right a b h
theorem lexIffPA (c:Cert) {α:Type u} {β:α→Type v} (r:α→α→Prop) (s:∀ i,β i→β i→Prop) (p q:Sigma β) :
    Sigma.Lex r s p q ↔ r p.1 q.1 ∨ ∃ e:p.1=q.1,s q.1 (e.rec p.2) q.2 := by
  constructor
  · intro h
    obtain ⟨k,hk,h0,h1⟩:=lexToTag c h
    by_cases e:k=0
    · exact Or.inl (h0 e)
    · exact Or.inr (h1 (bitOne c hk e))
  · intro h
    have ht:tagged r s p q:=by
      cases h with
      | inl h=>exact ⟨0,Nat.lt_trans (order01 c) (Nat.lt_succ_self 1),fun _=>h,fun e=>False.elim (distinct c e)⟩
      | inr h=>exact ⟨1,Nat.lt_succ_self 1,fun e=>False.elim (distinct c e.symm),fun _=>h⟩
    obtain ⟨k,hk,h0,h1⟩:=ht
    by_cases e:k=0
    · exact lexDecode (Or.inl (h0 e))
    · exact lexDecode (Or.inr (h1 (bitOne c hk e)))
theorem rebuilt (c:Cert) {α:Type u} {β:α→Type v} {r:α→α→Prop} {s:∀ i,β i→β i→Prop} {p q:Sigma β} (h:Sigma.Lex r s p q) : Sigma.Lex r s p q := (lexIffPA c r s p q).mpr ((lexIffPA c r s p q).mp h)
def ptagged {α:Sort u} {β:α→Sort v} (r:α→α→Prop) (s:∀ i,β i→β i→Prop) (p q:PSigma β) : Prop :=
  ∃ k:Nat,k<2 ∧ (k=0 → r p.1 q.1) ∧ (k=1 → ∃ e:p.1=q.1,s q.1 (e.rec p.2) q.2)
theorem pLexToTag (c:Cert) {α:Sort u} {β:α→Sort v} {r:α→α→Prop} {s:∀ i,β i→β i→Prop} {p q:PSigma β} (h:PSigma.Lex r s p q) : ptagged r s p q := by
  cases h with
  | left _ _ h=>exact ⟨0,Nat.lt_trans (order01 c) (Nat.lt_succ_self 1),fun _=>h,fun e=>False.elim (distinct c e)⟩
  | right _ h=>exact ⟨1,Nat.lt_succ_self 1,fun e=>False.elim (distinct c e.symm),fun _=>⟨rfl,h⟩⟩
theorem pLexDecode {α:Sort u} {β:α→Sort v} {r:α→α→Prop} {s:∀ i,β i→β i→Prop} {p q:PSigma β}
    (h:r p.1 q.1 ∨ ∃ e:p.1=q.1,s q.1 (e.rec p.2) q.2) : PSigma.Lex r s p q := by
  cases p with
  | mk i a=>
    cases q with
    | mk j b=>
      cases h with
      | inl h=>exact .left a b h
      | inr h=>obtain ⟨e,h⟩:=h;change i=j at e;subst j;exact .right _ h
theorem pLexIffPA (c:Cert) {α:Sort u} {β:α→Sort v} (r:α→α→Prop) (s:∀ i,β i→β i→Prop) (p q:PSigma β) :
    PSigma.Lex r s p q ↔ r p.1 q.1 ∨ ∃ e:p.1=q.1,s q.1 (e.rec p.2) q.2 := by
  constructor
  · intro h
    obtain ⟨k,hk,h0,h1⟩:=pLexToTag c h
    by_cases e:k=0
    · exact Or.inl (h0 e)
    · exact Or.inr (h1 (bitOne c hk e))
  · intro h
    have ht:ptagged r s p q:=by
      cases h with
      | inl h=>exact ⟨0,Nat.lt_trans (order01 c) (Nat.lt_succ_self 1),fun _=>h,fun e=>False.elim (distinct c e)⟩
      | inr h=>exact ⟨1,Nat.lt_succ_self 1,fun e=>False.elim (distinct c e.symm),fun _=>h⟩
    obtain ⟨k,hk,h0,h1⟩:=ht
    by_cases e:k=0
    · exact pLexDecode (Or.inl (h0 e))
    · exact pLexDecode (Or.inr (h1 (bitOne c hk e)))
theorem pRebuilt (c:Cert) {α:Sort u} {β:α→Sort v} {r:α→α→Prop} {s:∀ i,β i→β i→Prop} {p q:PSigma β} (h:PSigma.Lex r s p q) : PSigma.Lex r s p q := (pLexIffPA c r s p q).mpr ((pLexIffPA c r s p q).mp h)
end Peanlib.ScopeSigmaLex

namespace Peanlib.ScopeSigmaOrder
open Peanlib.SumBasicExact Peanlib.ScopeSigmaLex
universe u v
theorem fiberLePA (c:Cert) {α:Type u} {β:α→Type v} [∀ i, LE (β i)] (p q:Sigma β) :
    Sigma.LE p q ↔ ∃ e:p.1=q.1,e.rec p.2 ≤ q.2 := by
  constructor
  · intro h
    have hl:Sigma.Lex (fun _ _=>False) (fun _=>(·≤·)) p q:=by cases h;exact .right _ _ ‹_›
    cases (lexIffPA c _ _ p q).mp hl with
    | inl h=>exact False.elim h
    | inr h=>exact h
  · intro h
    have hl:Sigma.Lex (fun _ _=>False) (fun _=>(·≤·)) p q:=(lexIffPA c _ _ p q).mpr (Or.inr h)
    cases hl with
    | left _ _ k=>exact False.elim k
    | right _ _ k=>exact .fiber _ _ _ k
theorem fiberLtPA (c:Cert) {α:Type u} {β:α→Type v} [∀ i, LT (β i)] (p q:Sigma β) :
    Sigma.LT p q ↔ ∃ e:p.1=q.1,e.rec p.2 < q.2 := by
  constructor
  · intro h
    have hl:Sigma.Lex (fun _ _=>False) (fun _=>(·<·)) p q:=by cases h;exact .right _ _ ‹_›
    cases (lexIffPA c _ _ p q).mp hl with
    | inl h=>exact False.elim h
    | inr h=>exact h
  · intro h
    have hl:Sigma.Lex (fun _ _=>False) (fun _=>(·<·)) p q:=(lexIffPA c _ _ p q).mpr (Or.inr h)
    cases hl with
    | left _ _ k=>exact False.elim k
    | right _ _ k=>exact .fiber _ _ _ k
end Peanlib.ScopeSigmaOrder

universe u v w z
open Peanlib.ScopeProdPair Peanlib.ScopeSigmaPair Peanlib.ScopeSigmaLex Peanlib.ScopeSigmaOrder

namespace Peanlib.ScopeListSum
theorem scopeExact_sigma_order_graph_e10fe2723ac285d7 : type_of% @Sigma.mk_le_mk_iff := by
  intro α β inst i a b
  have certificate := Replay.exportedNegative
  constructor
  · intro h
    obtain ⟨e,k⟩:=(fiberLePA certificate (Sigma.mk i a) (Sigma.mk i b)).mp h
    change a≤b at k
    exact k
  · intro h
    exact (fiberLePA certificate (Sigma.mk i a) (Sigma.mk i b)).mpr ⟨rfl,h⟩

theorem scopeExact_sigma_order_graph_19566e53f1afdad5 : type_of% @Sigma.mk_lt_mk_iff := by
  intro α β inst i a b
  have certificate := Replay.exportedNegative
  constructor
  · intro h
    obtain ⟨e,k⟩:=(fiberLtPA certificate (Sigma.mk i a) (Sigma.mk i b)).mp h
    change a<b at k
    exact k
  · intro h
    exact (fiberLtPA certificate (Sigma.mk i a) (Sigma.mk i b)).mpr ⟨rfl,h⟩

theorem scopeExact_sigma_order_graph_16f15e9a3e3bf591 : type_of% @Sigma.le_def := by
  intro α β inst p q
  have certificate := Replay.exportedNegative
  exact fiberLePA certificate p q

theorem scopeExact_sigma_order_graph_c1727cbb9d3cc8d5 : type_of% @Sigma.lt_def := by
  intro α β inst p q
  have certificate := Replay.exportedNegative
  exact fiberLtPA certificate p q

theorem scopeExact_sigma_order_graph_4d456100fcebf8b3 : type_of% @Sigma.instDenselyOrdered := by
  intro α β inst1 inst2
  have certificate := Replay.exportedNegative
  constructor
  intro p q h
  obtain ⟨e,k⟩:=(fiberLtPA certificate p q).mp h
  cases p with
  | mk i a=>
    cases q with
    | mk j b=>
      change i=j at e
      subst j
      obtain ⟨d,h1,h2⟩:=DenselyOrdered.dense _ _ k
      exact ⟨Sigma.mk i d,(fiberLtPA certificate _ _).mpr ⟨rfl,h1⟩,(fiberLtPA certificate _ _).mpr ⟨rfl,h2⟩⟩

theorem scopeExact_sigma_order_graph_a436e988e5976694 : ∀ {α:Type u} {β:α → Type v} [LT α] [∀ i, LE (β i)] {p q:Sigma β}, Sigma.Lex (·<·) (fun _=>(·≤·)) p q ↔ p.1<q.1 ∨ ∃ e:p.1=q.1,e.rec p.2≤q.2 := by
  intro α β inst1 inst2 p q
  have certificate := Replay.exportedNegative
  exact lexIffPA certificate _ _ p q

theorem scopeExact_sigma_order_graph_caaf044be58f5563 : ∀ {α:Type u} {β:α → Type v} [LT α] [∀ i, LT (β i)] {p q:Sigma β}, Sigma.Lex (·<·) (fun _=>(·<·)) p q ↔ p.1<q.1 ∨ ∃ e:p.1=q.1,e.rec p.2<q.2 := by
  intro α β inst1 inst2 p q
  have certificate := Replay.exportedNegative
  exact lexIffPA certificate _ _ p q

theorem scopeExact_sigma_order_graph_128de814396660d3 : type_of% @Sigma.Lex.denselyOrdered := by
  intro α β inst1 inst2 inst3 inst4 inst5
  have certificate := Replay.exportedNegative
  constructor
  intro p q h
  change ∃ z:Sigma β,Sigma.Lex (·<·) (fun _=>(·<·)) p z ∧ Sigma.Lex (·<·) (fun _=>(·<·)) z q
  have h:=rebuilt certificate (show Sigma.Lex (·<·) (fun _=>(·<·)) p q from h)
  cases h with
  | left a b k=>
    obtain ⟨j,h1,h2⟩:=DenselyOrdered.dense _ _ k
    obtain ⟨d⟩:Nonempty (β j):=inferInstance
    exact ⟨Sigma.mk j d,(lexIffPA certificate _ _ _ _).mpr (Or.inl h1),(lexIffPA certificate _ _ _ _).mpr (Or.inl h2)⟩
  | right a b k=>
    obtain ⟨d,h1,h2⟩:=DenselyOrdered.dense _ _ k
    exact ⟨Sigma.mk _ d,(lexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h1⟩),(lexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h2⟩)⟩

theorem scopeExact_sigma_order_graph_db9e1d016dc07425 : type_of% @Sigma.Lex.denselyOrdered_of_noMaxOrder := by
  intro α β inst1 inst2 inst3 inst4
  have certificate := Replay.exportedNegative
  constructor
  intro p q h
  change ∃ z:Sigma β,Sigma.Lex (·<·) (fun _=>(·<·)) p z ∧ Sigma.Lex (·<·) (fun _=>(·<·)) z q
  have h:=rebuilt certificate (show Sigma.Lex (·<·) (fun _=>(·<·)) p q from h)
  cases h with
  | left a b k=>
    obtain ⟨d,h1⟩:=NoMaxOrder.exists_gt a
    exact ⟨Sigma.mk _ d,(lexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h1⟩),(lexIffPA certificate _ _ _ _).mpr (Or.inl k)⟩
  | right a b k=>
    obtain ⟨d,h1,h2⟩:=DenselyOrdered.dense _ _ k
    exact ⟨Sigma.mk _ d,(lexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h1⟩),(lexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h2⟩)⟩

theorem scopeExact_sigma_order_graph_7a88932e73fecea8 : type_of% @Sigma.Lex.denselyOrdered_of_noMinOrder := by
  intro α β inst1 inst2 inst3 inst4
  have certificate := Replay.exportedNegative
  constructor
  intro p q h
  change ∃ z:Sigma β,Sigma.Lex (·<·) (fun _=>(·<·)) p z ∧ Sigma.Lex (·<·) (fun _=>(·<·)) z q
  have h:=rebuilt certificate (show Sigma.Lex (·<·) (fun _=>(·<·)) p q from h)
  cases h with
  | left a b k=>
    obtain ⟨d,h2⟩:=NoMinOrder.exists_lt b
    exact ⟨Sigma.mk _ d,(lexIffPA certificate _ _ _ _).mpr (Or.inl k),(lexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h2⟩)⟩
  | right a b k=>
    obtain ⟨d,h1,h2⟩:=DenselyOrdered.dense _ _ k
    exact ⟨Sigma.mk _ d,(lexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h1⟩),(lexIffPA certificate _ _ _ _).mpr (Or.inr ⟨rfl,h2⟩)⟩

theorem scopeExact_sigma_order_graph_3c0033fbf62dda6c : type_of% @Sigma.Lex.noMaxOrder_of_nonempty := by
  intro α β inst1 inst2 inst3 inst4
  have certificate := Replay.exportedNegative
  constructor
  intro p
  change ∃ z:Sigma β,Sigma.Lex (·<·) (fun _=>(·<·)) p z
  obtain ⟨j,h⟩:=NoMaxOrder.exists_gt p.1
  obtain ⟨d⟩:Nonempty (β j):=inferInstance
  exact ⟨Sigma.mk j d,(lexIffPA certificate _ _ _ _).mpr (Or.inl h)⟩

theorem scopeExact_sigma_order_graph_f7a17b1e8c05cf21 : type_of% @Sigma.Lex.noMinOrder_of_nonempty := by
  intro α β inst1 inst2 inst3 inst4
  have certificate := Replay.exportedNegative
  constructor
  intro p
  change ∃ z:Sigma β,Sigma.Lex (·<·) (fun _=>(·<·)) z p
  obtain ⟨j,h⟩:=NoMinOrder.exists_lt p.1
  obtain ⟨d⟩:Nonempty (β j):=inferInstance
  exact ⟨Sigma.mk j d,(lexIffPA certificate _ _ _ _).mpr (Or.inl h)⟩

theorem scopeExact_sigma_order_graph_8ed184b1c5e151c6 : type_of% @Sigma.Lex.noMaxOrder := by
  intro α β inst1 inst2 inst3
  have certificate := Replay.exportedNegative
  constructor
  intro p
  change ∃ z:Sigma β,Sigma.Lex (·<·) (fun _=>(·<·)) p z
  obtain ⟨d,h⟩:=NoMaxOrder.exists_gt p.2
  exact ⟨Sigma.mk _ d,(lexIffPA certificate _ _ p _).mpr (Or.inr ⟨rfl,h⟩)⟩

theorem scopeExact_sigma_order_graph_dd6a1e803868cc7a : type_of% @Sigma.Lex.noMinOrder := by
  intro α β inst1 inst2 inst3
  have certificate := Replay.exportedNegative
  constructor
  intro p
  change ∃ z:Sigma β,Sigma.Lex (·<·) (fun _=>(·<·)) z p
  obtain ⟨d,h⟩:=NoMinOrder.exists_lt p.2
  exact ⟨Sigma.mk _ d,(lexIffPA certificate _ _ _ p).mpr (Or.inr ⟨rfl,h⟩)⟩

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_e10fe2723ac285d7
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_19566e53f1afdad5
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_16f15e9a3e3bf591
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_c1727cbb9d3cc8d5
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_4d456100fcebf8b3
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_a436e988e5976694
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_caaf044be58f5563
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_128de814396660d3
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_db9e1d016dc07425
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_7a88932e73fecea8
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_3c0033fbf62dda6c
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_f7a17b1e8c05cf21
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_8ed184b1c5e151c6
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_dd6a1e803868cc7a

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sigma.mk_le_mk_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_order_graph_e10fe2723ac285d7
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_e10fe2723ac285d7

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sigma.mk_lt_mk_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_order_graph_19566e53f1afdad5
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_19566e53f1afdad5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sigma.le_def
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_order_graph_16f15e9a3e3bf591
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_16f15e9a3e3bf591

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sigma.lt_def
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_order_graph_c1727cbb9d3cc8d5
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_c1727cbb9d3cc8d5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sigma.instDenselyOrdered
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_order_graph_4d456100fcebf8b3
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_4d456100fcebf8b3

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sigma.Lex.le_def
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_order_graph_a436e988e5976694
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_a436e988e5976694

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sigma.Lex.lt_def
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_order_graph_caaf044be58f5563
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_caaf044be58f5563

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sigma.Lex.denselyOrdered
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_order_graph_128de814396660d3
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_128de814396660d3

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sigma.Lex.denselyOrdered_of_noMaxOrder
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_order_graph_db9e1d016dc07425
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_db9e1d016dc07425

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sigma.Lex.denselyOrdered_of_noMinOrder
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_order_graph_7a88932e73fecea8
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_7a88932e73fecea8

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sigma.Lex.noMaxOrder_of_nonempty
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_order_graph_3c0033fbf62dda6c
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_3c0033fbf62dda6c

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sigma.Lex.noMinOrder_of_nonempty
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_order_graph_f7a17b1e8c05cf21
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_f7a17b1e8c05cf21

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sigma.Lex.noMaxOrder
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_order_graph_8ed184b1c5e151c6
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_8ed184b1c5e151c6

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Sigma.Lex.noMinOrder
  let proof := `Peanlib.ScopeListSum.scopeExact_sigma_order_graph_dd6a1e803868cc7a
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
#print axioms Peanlib.ScopeListSum.scopeExact_sigma_order_graph_dd6a1e803868cc7a
