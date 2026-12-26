import Forall2IndexExact
namespace Peanlib.Forall2MapExact
open Peanlib.NatRangeExact Peanlib.Forall2IndexExact Peanlib.InitsTailsExact

theorem listExt {α:Type u} (l r:List α) (e:l.length=r.length) (h:∀ i hl hr,l.get ⟨i,hl⟩=r.get ⟨i,hr⟩) : l=r := by
  induction l generalizing r with
  | nil=>cases r with | nil=>rfl | cons b r=>exact False.elim (Nat.noConfusion e)
  | cons a l ih=>
    cases r with
    | nil=>exact False.elim (Nat.noConfusion e)
    | cons b r=>exact congrArg₂ List.cons (h 0 (Nat.succ_pos _) (Nat.succ_pos _)) (ih r (Nat.succ.inj e) (fun i hl hr=>h (i+1) (Nat.succ_lt_succ hl) (Nat.succ_lt_succ hr)))

theorem leftUnique (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (hr:Relator.LeftUnique R) (l s:List α) (r:List β) (h1:List.Forall₂ R l r) (h2:List.Forall₂ R s r) : l=s := by
  have e1:=lengthEq c h1;have e2:=lengthEq c h2
  apply listExt l s (e1.trans e2.symm)
  intro i hl hs
  have er:=Eq.mp (congrArg (Nat.lt i) e1) hl
  exact hr (getRelation c h1 i hl er) (getRelation c h2 i hs er)

theorem rightUnique (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (hr:Relator.RightUnique R) (l:List α) (r s:List β) (h1:List.Forall₂ R l r) (h2:List.Forall₂ R l s) : r=s := by
  have e1:=lengthEq c h1;have e2:=lengthEq c h2
  apply listExt r s (e1.symm.trans e2)
  intro i ir hs
  have el:=Eq.mpr (congrArg (Nat.lt i) e1) ir
  exact hr (getRelation c h1 i el ir) (getRelation c h2 i el hs)

theorem leftLift (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (hr:Relator.LeftUnique R) : Relator.LeftUnique (List.Forall₂ R) := fun l s r h1 h2=>leftUnique c R hr l s r h1 h2

theorem rightLift (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (hr:Relator.RightUnique R) : Relator.RightUnique (List.Forall₂ R) := fun l r s h1 h2=>rightUnique c R hr l r s h1 h2

theorem biLift (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (hr:Relator.BiUnique R) : Relator.BiUnique (List.Forall₂ R) := ⟨leftLift c R hr.1,rightLift c R hr.2⟩

theorem sameIff (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α) : List.Forall₂ R l l ↔ ∀ a∈l,R a a := by
  constructor
  · intro h a ha
    obtain ⟨i,e⟩:=memGet ha
    exact Eq.mp (congrArg₂ R e e) (getRelation c h i.val i.isLt i.isLt)
  · intro h
    exact fromGet c R l l rfl (fun i hi _=>h _ (getMem l ⟨i,hi⟩))

theorem reflexive (c:RangeCert) {α:Type u} (R:α→α→Prop) [Std.Refl R] (l:List α) : List.Forall₂ R l l := (sameIff c R l).mpr (fun _ _=>Std.Refl.refl _)

theorem mapLeft (c:RangeCert) {α:Type u} {β:Type v} {γ:Type w} (R:α→β→Prop) (f:γ→α) (l:List γ) (r:List β) : List.Forall₂ R (l.map f) r ↔ List.Forall₂ (fun x y=>R (f x) y) l r := by
  constructor
  · intro h
    apply fromGet c _ l r ((mapLen l f).symm.trans (lengthEq c h))
    intro i hl hr
    have hm:=Eq.mpr (congrArg (Nat.lt i) (mapLen l f)) hl
    exact Eq.mp (congrArg (fun x=>R x (r.get ⟨i,hr⟩)) (mapGet l f i hl hm)) (getRelation c h i hm hr)
  · intro h
    apply fromGet c R (l.map f) r ((mapLen l f).trans (lengthEq c h))
    intro i hm hr
    have hl:=Eq.mp (congrArg (Nat.lt i) (mapLen l f)) hm
    exact Eq.mpr (congrArg (fun x=>R x (r.get ⟨i,hr⟩)) (mapGet l f i hl hm)) (getRelation c h i hl hr)

theorem mapRight (c:RangeCert) {α:Type u} {β:Type v} {γ:Type w} (R:α→β→Prop) (f:γ→β) (l:List α) (r:List γ) : List.Forall₂ R l (r.map f) ↔ List.Forall₂ (fun x y=>R x (f y)) l r := by
  constructor
  · intro h
    apply fromGet c _ l r ((lengthEq c h).trans (mapLen r f))
    intro i hl hr
    have hm:=Eq.mpr (congrArg (Nat.lt i) (mapLen r f)) hr
    exact Eq.mp (congrArg (R (l.get ⟨i,hl⟩)) (mapGet r f i hr hm)) (getRelation c h i hl hm)
  · intro h
    apply fromGet c R l (r.map f) ((lengthEq c h).trans (mapLen r f).symm)
    intro i hl hm
    have hr:=Eq.mp (congrArg (Nat.lt i) (mapLen r f)) hm
    exact Eq.mpr (congrArg (R (l.get ⟨i,hl⟩)) (mapGet r f i hr hm)) (getRelation c h i hl hr)

theorem mapRel (c:RangeCert) {α:Type u} {β:Type v} {γ:Type w} {δ:Type z} (R:α→β→Prop) (S:γ→δ→Prop) (f:α→γ) (g:β→δ) (hf:Relator.LiftFun R S f g) (l:List α) (r:List β) (h:List.Forall₂ R l r) : List.Forall₂ S (l.map f) (r.map g) := by
  apply (mapLeft c S f l (r.map g)).mpr
  apply (mapRight c (fun x y=>S (f x) y) g l r).mpr
  apply fromGet c _ l r (lengthEq c h)
  intro i hl hr
  exact hf (getRelation c h i hl hr)

theorem relationImp (c:RangeCert) {α:Type u} {β:Type v} (R S:α→β→Prop) (l:List α) (r:List β) (imp:∀ a b,R a b→S a b) (h:List.Forall₂ R l r) : List.Forall₂ S l r :=
  fromGet c S l r (lengthEq c h) (fun i hl hr=>imp _ _ (getRelation c h i hl hr))

theorem relationMp (c:RangeCert) {α:Type u} {β:Type v} (Q R S:α→β→Prop) (l:List α) (r:List β) (imp:∀ a b,Q a b→R a b→S a b) (hq:List.Forall₂ Q l r) (hr:List.Forall₂ R l r) : List.Forall₂ S l r :=
  fromGet c S l r (lengthEq c hq) (fun i hl hr'=>imp _ _ (getRelation c hq i hl hr') (getRelation c hr i hl hr'))

theorem flipRel (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (l:List α) (r:List β) (h:List.Forall₂ (fun b a=>R a b) r l) : List.Forall₂ R l r :=
  fromGet c R l r (lengthEq c h).symm (fun i hl hr=>getRelation c h i hr hl)

theorem andLeft (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (p:α→Prop) (l:List α) (r:List β) : List.Forall₂ (fun a b=>p a∧R a b) l r ↔ (∀ a∈l,p a) ∧ List.Forall₂ R l r := by
  constructor
  · intro h
    refine ⟨?_,relationImp c _ R l r (fun _ _ h=>h.2) h⟩
    intro a ha
    obtain ⟨i,e⟩:=memGet ha
    have hr:=Eq.mp (congrArg (Nat.lt i.val) (lengthEq c h)) i.isLt
    exact e ▸ (getRelation c h i.val i.isLt hr).1
  · intro h
    exact fromGet c _ l r (lengthEq c h.2) (fun i hl hr=>⟨h.1 _ (getMem l ⟨i,hl⟩),getRelation c h.2 i hl hr⟩)

theorem nilLeft (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (r:List β) : List.Forall₂ R [] r ↔ r=[] := by
  constructor
  · intro h;have e:=lengthEq c h;cases r with | nil=>rfl | cons b r=>exact False.elim (Nat.noConfusion e)
  · intro e;subst r;exact .nil

theorem nilRight (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (l:List α) : List.Forall₂ R l [] ↔ l=[] := by
  constructor
  · intro h;have e:=lengthEq c h;cases l with | nil=>rfl | cons a l=>exact False.elim (Nat.noConfusion e)
  · intro e;subst l;exact .nil

theorem consLeft (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (a:α) (l:List α) (r:List β) : List.Forall₂ R (a::l) r ↔ ∃ b s,R a b∧List.Forall₂ R l s∧r=b::s := by
  constructor
  · intro h
    have e:=lengthEq c h
    cases r with
    | nil=>exact False.elim (Nat.noConfusion e)
    | cons b r=>cases h with | cons hab ht=>exact ⟨b,r,hab,ht,rfl⟩
  · intro h;obtain ⟨b,s,hab,ht,e⟩:=h;subst r;exact .cons hab ht

theorem consRight (c:RangeCert) {α:Type u} {β:Type v} (R:α→β→Prop) (b:β) (r:List β) (l:List α) : List.Forall₂ R l (b::r) ↔ ∃ a s,R a b∧List.Forall₂ R s r∧l=a::s := by
  constructor
  · intro h
    have e:=lengthEq c h
    cases l with
    | nil=>exact False.elim (Nat.noConfusion e)
    | cons a l=>cases h with | cons hab ht=>exact ⟨a,l,hab,ht,rfl⟩
  · intro h;obtain ⟨a,s,hab,ht,e⟩:=h;subst l;exact .cons hab ht

#print axioms nilLeft
#print axioms nilRight
#print axioms consLeft
#print axioms consRight
#print axioms relationImp
#print axioms relationMp
#print axioms flipRel
#print axioms andLeft
#print axioms listExt
#print axioms leftUnique
#print axioms rightUnique
#print axioms leftLift
#print axioms rightLift
#print axioms biLift
#print axioms sameIff
#print axioms reflexive
#print axioms mapLeft
#print axioms mapRight
#print axioms mapRel
end Peanlib.Forall2MapExact
