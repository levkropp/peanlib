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


namespace Peanlib.ScopeProdLex
open Peanlib.SumBasicExact Peanlib.ScopeProdPair
universe u v
def lexTagged {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) (p q:α×β) : Prop :=
  ∃ k:Nat,k<2∧(k=0 → r p.1 q.1)∧(k=1 → p.1=q.1∧s p.2 q.2)
theorem lexToTagPA (cert:Cert) {α:Type u} {β:Type v} {r:α → α → Prop} {s:β → β → Prop} {p q:α×β}
    (h:Prod.Lex r s p q) : lexTagged r s p q := by
  cases h with
  | left _ _ hr=>exact ⟨0,Nat.lt_trans (order01 cert) (Nat.lt_succ_self 1),fun _=>hr,fun e=>False.elim (distinct cert e)⟩
  | right _ hs=>exact ⟨1,Nat.lt_succ_self 1,fun e=>False.elim (distinct cert e.symm),fun _=>⟨rfl,hs⟩⟩
theorem lexFromCaseCF {α:Type u} {β:Type v} {r:α → α → Prop} {s:β → β → Prop} {p q:α×β}
    (h:r p.1 q.1∨p.1=q.1∧s p.2 q.2) : Prod.Lex r s p q := by
  cases p with
  | mk a b=>
    cases q with
    | mk c d=>
      cases h with
      | inl h=>exact .left _ _ h
      | inr h=>obtain ⟨e,h⟩:=h;change a=c at e;subst c;exact .right _ h
theorem lexIffPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) (p q:α×β) :
    Prod.Lex r s p q↔r p.1 q.1∨p.1=q.1∧s p.2 q.2 := by
  constructor
  · intro h
    obtain ⟨k,hk,h0,h1⟩:=lexToTagPA cert h
    by_cases e:k=0
    · exact Or.inl (h0 e)
    · exact Or.inr (h1 (bitOne cert hk e))
  · intro h
    have htag:lexTagged r s p q:=by
      cases h with
      | inl h=>exact ⟨0,Nat.lt_trans (order01 cert) (Nat.lt_succ_self 1),fun _=>h,fun e=>False.elim (distinct cert e)⟩
      | inr h=>exact ⟨1,Nat.lt_succ_self 1,fun e=>False.elim (distinct cert e.symm),fun _=>h⟩
    obtain ⟨k,hk,h0,h1⟩:=htag
    by_cases e:k=0
    · exact lexFromCaseCF (Or.inl (h0 e))
    · exact lexFromCaseCF (Or.inr (h1 (bitOne cert hk e)))
theorem lexReflLeftPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [Std.Refl r] (p:α×β) :
    Prod.Lex r s p p := (lexIffPA cert r s p p).mpr (Or.inl (Std.Refl.refl _))
theorem lexReflRightPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [Std.Refl s] (p:α×β) :
    Prod.Lex r s p p := (lexIffPA cert r s p p).mpr (Or.inr ⟨rfl,Std.Refl.refl _⟩)
theorem lexIrreflPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [Std.Irrefl r] [Std.Irrefl s] :
    Std.Irrefl (Prod.Lex r s) := by
  constructor
  intro p h
  cases (lexIffPA cert r s p p).mp h with
  | inl h=>exact Std.Irrefl.irrefl _ h
  | inr h=>exact Std.Irrefl.irrefl _ h.2
theorem lexTransPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [IsTrans α r] [IsTrans β s] {p q t:α×β}
    (h:Prod.Lex r s p q) (g:Prod.Lex r s q t) : Prod.Lex r s p t := by
  apply (lexIffPA cert r s p t).mpr
  have h:=(lexIffPA cert r s p q).mp h
  have g:=(lexIffPA cert r s q t).mp g
  cases h with
  | inl h=>cases g with
    | inl g=>exact Or.inl (IsTrans.trans _ _ _ h g)
    | inr g=>exact Or.inl (g.1 ▸ h)
  | inr h=>cases g with
    | inl g=>exact Or.inl (h.1.symm ▸ g)
    | inr g=>exact Or.inr ⟨h.1.trans g.1,IsTrans.trans _ _ _ h.2 g.2⟩
theorem lexAntiPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [IsStrictOrder α r] [Std.Antisymm s] :
    Std.Antisymm (Prod.Lex r s) := by
  constructor
  intro p q h g
  have h:=(lexIffPA cert r s p q).mp h
  have g:=(lexIffPA cert r s q p).mp g
  cases h with
  | inl h=>cases g with
    | inl g=>exact False.elim (Std.Irrefl.irrefl _ (IsTrans.trans _ _ _ h g))
    | inr g=>exact False.elim (Std.Irrefl.irrefl _ (g.1 ▸ h))
  | inr h=>cases g with
    | inl g=>exact False.elim (Std.Irrefl.irrefl _ (h.1 ▸ g))
    | inr g=>exact pairFromComponentsPA cert p q h.1 (Std.Antisymm.antisymm _ _ h.2 g.2)
theorem lexTotalLeftPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [Std.Total r] :
    Std.Total (Prod.Lex r s) := by
  constructor
  intro p q
  exact (Std.Total.total (r:=r) p.1 q.1).imp (fun h=>(lexIffPA cert r s p q).mpr (Or.inl h)) (fun h=>(lexIffPA cert r s q p).mpr (Or.inl h))
theorem lexTrichotPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [Std.Trichotomous r] [Std.Trichotomous s] :
    Std.Trichotomous (Prod.Lex r s) := by
  constructor
  intro p q h g
  have e:p.1=q.1:=Std.Trichotomous.trichotomous _ _
    (fun hp=>h ((lexIffPA cert r s p q).mpr (Or.inl hp)))
    (fun hq=>g ((lexIffPA cert r s q p).mpr (Or.inl hq)))
  have e2:p.2=q.2:=Std.Trichotomous.trichotomous _ _
    (fun hp=>h ((lexIffPA cert r s p q).mpr (Or.inr ⟨e,hp⟩)))
    (fun hq=>g ((lexIffPA cert r s q p).mpr (Or.inr ⟨e.symm,hq⟩)))
  exact pairFromComponentsPA cert p q e e2
theorem lexAsymmPA (cert:Cert) {α:Type u} {β:Type v} (r:α → α → Prop) (s:β → β → Prop) [Std.Asymm r] [Std.Asymm s] :
    Std.Asymm (Prod.Lex r s) := by
  constructor
  intro p q h g
  have h:=(lexIffPA cert r s p q).mp h
  have g:=(lexIffPA cert r s q p).mp g
  cases h with
  | inl h=>cases g with
    | inl g=>exact Std.Asymm.asymm _ _ h g
    | inr g=>
      have e:r p.1 p.1:=g.1 ▸ h
      exact Std.Asymm.asymm _ _ e e
  | inr h=>cases g with
    | inl g=>
      have e:r q.1 q.1:=h.1 ▸ g
      exact Std.Asymm.asymm _ _ e e
    | inr g=>exact Std.Asymm.asymm _ _ h.2 g.2
end Peanlib.ScopeProdLex


namespace Peanlib.ScopeProdLexOrder
open Peanlib.SumBasicExact Peanlib.ScopeProdLex Peanlib.ScopeProdPair
universe u v
theorem lexSwapCasePA (cert:Cert) {α:Type u} {β:Type v} (r:α→α→Prop) (s:β→β→Prop) (p q:α×β) :
    Prod.Lex r s q p↔r q.1 p.1∨p.1=q.1∧s q.2 p.2 := by
  constructor
  · intro h
    cases (lexIffPA cert r s q p).mp h with
    | inl h=>exact Or.inl h
    | inr h=>exact Or.inr ⟨h.1.symm,h.2⟩
  · intro h
    apply (lexIffPA cert r s q p).mpr
    cases h with
    | inl h=>exact Or.inl h
    | inr h=>exact Or.inr ⟨h.1.symm,h.2⟩
theorem lexFstMonoPA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [LE β] (p q:α×β)
    (h:Prod.Lex (·<·) (·≤·) p q) : p.1≤q.1 := by
  cases (lexIffPA cert (·<·) (·≤·) p q).mp h with
  | inl h=>exact (Preorder.lt_iff_le_not_ge _ _).mp h |>.1
  | inr h=>exact h.1 ▸ Preorder.le_refl p.1
theorem lexWCovFstPA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [Preorder β] (p q:α×β)
    (h:Prod.Lex (·<·) (·≤·) p q∧∀ z:α×β,Prod.Lex (·<·) (·<·) p z→¬Prod.Lex (·<·) (·<·) z q) :
    p.1≤q.1∧∀ c:α,p.1<c→¬c<q.1 := by
  refine ⟨lexFstMonoPA cert p q h.1,?_⟩
  intro c hp hq
  exact h.2 (c,p.2) ((lexIffPA cert _ _ p (c,p.2)).mpr (Or.inl hp)) ((lexIffPA cert _ _ (c,p.2) q).mpr (Or.inl hq))
theorem lexDensePA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [Preorder β] [DenselyOrdered α] [DenselyOrdered β] :
    DenselyOrdered (Lex (α×β)) := by
  constructor
  intro p q h
  change ∃ z:α×β,Prod.Lex (·<·) (·<·) p z∧Prod.Lex (·<·) (·<·) z q
  cases (lexIffPA cert (·<·) (·<·) p q).mp h with
  | inl h=>
    obtain ⟨c,h1,h2⟩:=DenselyOrdered.dense _ _ h
    exact ⟨(c,p.2),(lexIffPA cert _ _ p _).mpr (Or.inl h1),(lexIffPA cert _ _ _ q).mpr (Or.inl h2)⟩
  | inr h=>
    obtain ⟨d,h1,h2⟩:=DenselyOrdered.dense _ _ h.2
    exact ⟨(p.1,d),(lexIffPA cert _ _ p _).mpr (Or.inr ⟨rfl,h1⟩),(lexIffPA cert _ _ _ q).mpr (Or.inr ⟨h.1,h2⟩)⟩
theorem lexDenseMinPA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMinOrder β] [DenselyOrdered β] :
    DenselyOrdered (Lex (α×β)) := by
  constructor
  intro p q h
  change ∃ z:α×β,Prod.Lex (·<·) (·<·) p z∧Prod.Lex (·<·) (·<·) z q
  cases (lexIffPA cert (·<·) (·<·) p q).mp h with
  | inl h=>
    obtain ⟨d,hd⟩:=NoMinOrder.exists_lt q.2
    exact ⟨(q.1,d),(lexIffPA cert _ _ p _).mpr (Or.inl h),(lexIffPA cert _ _ _ q).mpr (Or.inr ⟨rfl,hd⟩)⟩
  | inr h=>
    obtain ⟨d,h1,h2⟩:=DenselyOrdered.dense _ _ h.2
    exact ⟨(p.1,d),(lexIffPA cert _ _ p _).mpr (Or.inr ⟨rfl,h1⟩),(lexIffPA cert _ _ _ q).mpr (Or.inr ⟨h.1,h2⟩)⟩
theorem lexDenseMaxPA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMaxOrder β] [DenselyOrdered β] :
    DenselyOrdered (Lex (α×β)) := by
  constructor
  intro p q h
  change ∃ z:α×β,Prod.Lex (·<·) (·<·) p z∧Prod.Lex (·<·) (·<·) z q
  cases (lexIffPA cert (·<·) (·<·) p q).mp h with
  | inl h=>
    obtain ⟨d,hd⟩:=NoMaxOrder.exists_gt p.2
    exact ⟨(p.1,d),(lexIffPA cert _ _ p _).mpr (Or.inr ⟨rfl,hd⟩),(lexIffPA cert _ _ _ q).mpr (Or.inl h)⟩
  | inr h=>
    obtain ⟨d,h1,h2⟩:=DenselyOrdered.dense _ _ h.2
    exact ⟨(p.1,d),(lexIffPA cert _ _ p _).mpr (Or.inr ⟨rfl,h1⟩),(lexIffPA cert _ _ _ q).mpr (Or.inr ⟨h.1,h2⟩)⟩
theorem lexNoMinLeftPA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMinOrder α] :
    NoMinOrder (Lex (α×β)) := by
  constructor
  intro p
  change ∃ q:α×β,Prod.Lex (·<·) (·<·) q p
  obtain ⟨a,h⟩:=NoMinOrder.exists_lt p.1
  exact ⟨(a,p.2),(lexIffPA cert _ _ _ p).mpr (Or.inl h)⟩
theorem lexNoMaxLeftPA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMaxOrder α] :
    NoMaxOrder (Lex (α×β)) := by
  constructor
  intro p
  change ∃ q:α×β,Prod.Lex (·<·) (·<·) p q
  obtain ⟨a,h⟩:=NoMaxOrder.exists_gt p.1
  exact ⟨(a,p.2),(lexIffPA cert _ _ p _).mpr (Or.inl h)⟩
theorem lexNoMinRightPA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMinOrder β] :
    NoMinOrder (Lex (α×β)) := by
  constructor
  intro p
  change ∃ q:α×β,Prod.Lex (·<·) (·<·) q p
  obtain ⟨b,h⟩:=NoMinOrder.exists_lt p.2
  exact ⟨(p.1,b),(lexIffPA cert _ _ _ p).mpr (Or.inr ⟨rfl,h⟩)⟩
theorem lexNoMaxRightPA (cert:Cert) {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMaxOrder β] :
    NoMaxOrder (Lex (α×β)) := by
  constructor
  intro p
  change ∃ q:α×β,Prod.Lex (·<·) (·<·) p q
  obtain ⟨b,h⟩:=NoMaxOrder.exists_gt p.2
  exact ⟨(p.1,b),(lexIffPA cert _ _ p _).mpr (Or.inr ⟨rfl,h⟩)⟩
end Peanlib.ScopeProdLexOrder

universe u v w z
open Peanlib.ScopeProdPair Peanlib.ScopeProdLex Peanlib.ScopeProdLexOrder

namespace Peanlib.ScopeListSum
theorem scopeExact_prod_lex_order_c37aa8b266a26936 : ∀ {α:Type u} {β:Type v} [LT α] [LE β] {p q:α×β},Prod.Lex (·<·) (·≤·) p q↔p.1<q.1∨p.1=q.1∧p.2≤q.2 := by
  intro α β inst1 inst2 p q
  have certificate := Replay.exportedNegative
  exact lexIffPA certificate _ _ p q

theorem scopeExact_prod_lex_order_15d404960e7cbc5d : ∀ {α:Type u} {β:Type v} [LT α] [LE β] {p q:α×β},Prod.Lex (·<·) (·≤·) p q↔p.1<q.1∨p.1=q.1∧p.2≤q.2 := by
  intro α β inst1 inst2 p q
  have certificate := Replay.exportedNegative
  exact lexIffPA certificate _ _ p q

theorem scopeExact_prod_lex_order_b077020626c5dd80 : ∀ {α:Type u} {β:Type v} [LT α] [LE β] {p q:α×β},Prod.Lex (·<·) (·≤·) q p↔q.1<p.1∨p.1=q.1∧q.2≤p.2 := by
  intro α β inst1 inst2 p q
  have certificate := Replay.exportedNegative
  exact lexSwapCasePA certificate _ _ p q

theorem scopeExact_prod_lex_order_3b87962a84266df1 : ∀ {α:Type u} {β:Type v} [LT α] [LE β] {p q:α×β},Prod.Lex (·<·) (·≤·) q p↔q.1<p.1∨p.1=q.1∧q.2≤p.2 := by
  intro α β inst1 inst2 p q
  have certificate := Replay.exportedNegative
  exact lexSwapCasePA certificate _ _ p q

theorem scopeExact_prod_lex_order_5fae77876a95148c : ∀ {α:Type u} {β:Type v} [LT α] [LT β] {p q:α×β},Prod.Lex (·<·) (·<·) p q↔p.1<q.1∨p.1=q.1∧p.2<q.2 := by
  intro α β inst1 inst2 p q
  have certificate := Replay.exportedNegative
  exact lexIffPA certificate _ _ p q

theorem scopeExact_prod_lex_order_7c7aa189438f8d44 : ∀ {α:Type u} {β:Type v} [LT α] [LT β] {p q:α×β},Prod.Lex (·<·) (·<·) p q↔p.1<q.1∨p.1=q.1∧p.2<q.2 := by
  intro α β inst1 inst2 p q
  have certificate := Replay.exportedNegative
  exact lexIffPA certificate _ _ p q

theorem scopeExact_prod_lex_order_76cb8d97d71d0640 : ∀ {α:Type u} {β:Type v} [LT α] [LT β] {p q:α×β},Prod.Lex (·<·) (·<·) q p↔q.1<p.1∨p.1=q.1∧q.2<p.2 := by
  intro α β inst1 inst2 p q
  have certificate := Replay.exportedNegative
  exact lexSwapCasePA certificate _ _ p q

theorem scopeExact_prod_lex_order_cdb71d5704d7596a : ∀ {α:Type u} {β:Type v} [LT α] [LT β] {p q:α×β},Prod.Lex (·<·) (·<·) q p↔q.1<p.1∨p.1=q.1∧q.2<p.2 := by
  intro α β inst1 inst2 p q
  have certificate := Replay.exportedNegative
  exact lexSwapCasePA certificate _ _ p q

theorem scopeExact_prod_lex_order_0f099d37cc28f8af : ∀ {α:Type u} {β:Type v} [Preorder α] [LE β] (p q:α×β),Prod.Lex (·<·) (·≤·) p q → p.1≤q.1 := by
  intro α β inst1 inst2 p q h
  have certificate := Replay.exportedNegative
  exact lexFstMonoPA certificate p q h

theorem scopeExact_prod_lex_order_a316bacfb1270893 : ∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {p q:α×β},Prod.Lex (·<·) (·≤·) p q → p.1≤q.1 := by
  intro α β inst1 inst2 p q h
  have certificate := Replay.exportedNegative
  exact lexFstMonoPA certificate p q h

theorem scopeExact_prod_lex_order_a812363f499889c7 : ∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] {p q:α×β},(Prod.Lex (·<·) (·≤·) p q∧∀ {z:α×β},Prod.Lex (·<·) (·<·) p z → ¬Prod.Lex (·<·) (·<·) z q) → p.1≤q.1∧∀ {c:α},p.1<c → ¬c<q.1 := by
  intro α β inst1 inst2 p q h
  have certificate := Replay.exportedNegative
  exact lexWCovFstPA certificate p q h

theorem scopeExact_prod_lex_order_2374c34aa6e1e556 : ∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] [DenselyOrdered α] [DenselyOrdered β],DenselyOrdered (Lex (α×β)) := by
  intro α β inst1 inst2 den1 den2
  have certificate := Replay.exportedNegative
  exact lexDensePA certificate

theorem scopeExact_prod_lex_order_67b41f00aa9d543e : ∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMinOrder β] [DenselyOrdered β],DenselyOrdered (Lex (α×β)) := by
  intro α β inst1 inst2 mn den
  have certificate := Replay.exportedNegative
  exact lexDenseMinPA certificate

theorem scopeExact_prod_lex_order_a6af24958c9fdad1 : ∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMaxOrder β] [DenselyOrdered β],DenselyOrdered (Lex (α×β)) := by
  intro α β inst1 inst2 mx den
  have certificate := Replay.exportedNegative
  exact lexDenseMaxPA certificate

theorem scopeExact_prod_lex_order_621e883dc48e3752 : ∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMinOrder α],NoMinOrder (Lex (α×β)) := by
  intro α β inst1 inst2 mn
  have certificate := Replay.exportedNegative
  exact lexNoMinLeftPA certificate

theorem scopeExact_prod_lex_order_a05dcac5375b4595 : ∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMaxOrder α],NoMaxOrder (Lex (α×β)) := by
  intro α β inst1 inst2 mx
  have certificate := Replay.exportedNegative
  exact lexNoMaxLeftPA certificate

theorem scopeExact_prod_lex_order_ebbe248384d702dc : ∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMinOrder β],NoMinOrder (Lex (α×β)) := by
  intro α β inst1 inst2 mn
  have certificate := Replay.exportedNegative
  exact lexNoMinRightPA certificate

theorem scopeExact_prod_lex_order_9988da8456f0eff8 : ∀ {α:Type u} {β:Type v} [Preorder α] [Preorder β] [NoMaxOrder β],NoMaxOrder (Lex (α×β)) := by
  intro α β inst1 inst2 mx
  have certificate := Replay.exportedNegative
  exact lexNoMaxRightPA certificate

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_c37aa8b266a26936
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_15d404960e7cbc5d
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_b077020626c5dd80
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_3b87962a84266df1
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_5fae77876a95148c
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_7c7aa189438f8d44
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_76cb8d97d71d0640
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_cdb71d5704d7596a
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_0f099d37cc28f8af
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_a316bacfb1270893
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_a812363f499889c7
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_2374c34aa6e1e556
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_67b41f00aa9d543e
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_a6af24958c9fdad1
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_621e883dc48e3752
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_a05dcac5375b4595
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_ebbe248384d702dc
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_9988da8456f0eff8

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.toLex_le_toLex
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_c37aa8b266a26936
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_c37aa8b266a26936

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.le_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_15d404960e7cbc5d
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_15d404960e7cbc5d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.toLex_ge_toLex
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_b077020626c5dd80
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_b077020626c5dd80

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.le_iff._to_dual_1
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_3b87962a84266df1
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_3b87962a84266df1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.toLex_lt_toLex
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_5fae77876a95148c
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_5fae77876a95148c

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.lt_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_7c7aa189438f8d44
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_7c7aa189438f8d44

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.toLex_gt_toLex
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_76cb8d97d71d0640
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_76cb8d97d71d0640

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.lt_iff._to_dual_1
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_cdb71d5704d7596a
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_cdb71d5704d7596a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.monotone_fst
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_0f099d37cc28f8af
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_0f099d37cc28f8af

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.monotone_fst_ofLex
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_a316bacfb1270893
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_a316bacfb1270893

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `WCovBy.fst_ofLex
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_a812363f499889c7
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_a812363f499889c7

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.instDenselyOrderedLex
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_2374c34aa6e1e556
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_2374c34aa6e1e556

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.instDenselyOrderedLexOfNoMinOrder
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_67b41f00aa9d543e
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_67b41f00aa9d543e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.instDenselyOrderedLexOfNoMaxOrder
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_a6af24958c9fdad1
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_a6af24958c9fdad1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.noMinOrder_of_left
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_621e883dc48e3752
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_621e883dc48e3752

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.noMaxOrder_of_left
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_a05dcac5375b4595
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_a05dcac5375b4595

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.noMinOrder_of_right
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_ebbe248384d702dc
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_ebbe248384d702dc

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prod.Lex.noMaxOrder_of_right
  let proof := `Peanlib.ScopeListSum.scopeExact_prod_lex_order_9988da8456f0eff8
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
#print axioms Peanlib.ScopeListSum.scopeExact_prod_lex_order_9988da8456f0eff8
