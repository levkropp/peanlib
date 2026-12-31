import WordPort
import Mathlib.GroupTheory.FreeGroup.Basic
namespace Peanlib.CloudWordReduction
open Peanlib.CloudFiniteWord
open Relation
open List
set_option linter.translateGenerateName false
universe u
variable {A : Type u} {l m n p : List (A × Bool)}
@[to_additive stepLengthAdd]
theorem stepLengthMul (h : FreeGroup.Red.Step l m) : m.length + 2 = l.length := by
  cases h with
  | @not a b x s =>
    rw [lengthAppend, lengthAppend]
    change a.length + b.length + 2 = a.length + (b.length + 2)
    exact Nat.add_assoc _ _ _
private theorem assoc (a b c : List (A × Bool)) : (a++b)++c=a++(b++c) := by
  refine wordIndCons (motive := fun a => (a++b)++c=a++(b++c)) a rfl ?_
  intro x l ih
  exact congrArg (List.cons x) ih
@[to_additive stepAppendLeftAdd]
theorem stepAppendLeftMul (h : FreeGroup.Red.Step m n) : FreeGroup.Red.Step (l++m) (l++n) := by
  cases h
  rw [← assoc, ← assoc]
  exact FreeGroup.Red.Step.not
@[to_additive stepConsAdd]
theorem stepConsMul {x : A × Bool} (h : FreeGroup.Red.Step l m) :
    FreeGroup.Red.Step (x::l) (x::m) :=
  @stepAppendLeftMul A [x] l m h
@[to_additive stepAppendRightAdd]
theorem stepAppendRightMul (h : FreeGroup.Red.Step l m) : FreeGroup.Red.Step (l++n) (m++n) := by
  cases h
  rw [assoc, assoc]
  exact FreeGroup.Red.Step.not
@[to_additive stepNotNilAdd]
theorem stepNotNilMul : ¬ FreeGroup.Red.Step [] l := by
  intro h
  have e := stepLengthMul h
  cases e
@[to_additive stepNotSingletonAdd]
theorem stepNotSingletonMul {x : A × Bool} : ¬ FreeGroup.Red.Step [x] l := by
  intro h
  have e := stepLengthMul h
  exact Nat.noConfusion (Nat.succ.inj e)
@[to_additive redConsAdd]
theorem redConsMul {x : A × Bool} (h : FreeGroup.Red l m) : FreeGroup.Red (x::l) (x::m) :=
  ReflTransGen.lift (List.cons x) (fun _ _ => stepConsMul) l m h
@[to_additive redAppendAdd]
theorem redAppendMul (h : FreeGroup.Red l n) (g : FreeGroup.Red m p) :
    FreeGroup.Red (l++m) (n++p) :=
  (ReflTransGen.lift (fun a=>a++m) (fun _ _ => stepAppendRightMul) l n h).trans
    (ReflTransGen.lift (fun a=>n++a) (fun _ _ => stepAppendLeftMul) m p g)
@[to_additive redLengthAdd]
theorem redLengthMul (h : FreeGroup.Red l m) : ∃ k, l.length=m.length+2*k := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | tail _ h ih =>
    rcases ih with ⟨k,e⟩
    refine ⟨1+k,?_⟩
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, stepLengthMul h]
    exact e
@[to_additive redLengthLeAdd]
theorem redLengthLeMul (h : FreeGroup.Red l m) : m.length≤l.length := by
  obtain ⟨k,e⟩ := redLengthMul h
  rw [e]
  exact Nat.le_add_right _ _
@[to_additive redNilAdd]
theorem redNilMul : FreeGroup.Red [] l ↔ l=[] :=
  by
    constructor
    · intro h
      induction h with
      | refl => rfl
      | tail _ h ih =>
        cases ih
        exact False.elim (stepNotNilMul h)
    · intro e;cases e;exact ReflTransGen.refl
@[to_additive redSingletonAdd]
theorem redSingletonMul {x : A × Bool} : FreeGroup.Red [x] l ↔ l=[x] :=
  by
    constructor
    · intro h
      induction h with
      | refl => rfl
      | tail _ h ih =>
        cases ih
        exact False.elim (stepNotSingletonMul h)
    · intro e;cases e;exact ReflTransGen.refl
@[to_additive stepConsLeftIffAdd]
theorem stepConsLeftIffMul {a:A} {b:Bool} :
    FreeGroup.Red.Step ((a,b)::l) m ↔
      (∃ w, FreeGroup.Red.Step l w ∧ m=(a,b)::w) ∨ l=(a,!b)::m := by
  constructor
  · generalize e : ((a,b)::l : List (A×Bool)) = w
    intro h
    cases h with
    | @not s t x k =>
      cases s with
      | nil =>
        have h1 := List.cons.inj e
        cases h1.1
        exact Or.inr h1.2
      | cons y s =>
        have h1 := List.cons.inj e
        cases h1.1
        cases h1.2
        exact Or.inl ⟨s++t,FreeGroup.Red.Step.not,rfl⟩
  · rintro (⟨w,h,rfl⟩ | rfl)
    · exact stepConsMul h
    · exact @FreeGroup.Red.Step.not A [] m a b
@[to_additive stepConsConsIffAdd]
theorem stepConsConsIffMul {x:A×Bool} :
    FreeGroup.Red.Step (x::l) (x::m) ↔ FreeGroup.Red.Step l m := by
  rcases x with ⟨a,b⟩
  constructor
  · intro h
    rcases stepConsLeftIffMul.mp h with ⟨w,hw,e⟩|e
    · cases (List.cons.inj e).2; exact hw
    · rw [e]
      cases b <;> exact @FreeGroup.Red.Step.not A [] m a _
  · exact stepConsMul
@[to_additive stepAppendIffAdd]
theorem stepAppendIffMul (w : List (A×Bool)) :
    FreeGroup.Red.Step (w++l) (w++m) ↔ FreeGroup.Red.Step l m := by
  refine wordIndCons (motive := fun w => FreeGroup.Red.Step (w++l) (w++m) ↔ FreeGroup.Red.Step l m) w Iff.rfl ?_
  intro x w ih
  exact Iff.trans stepConsConsIffMul ih
@[to_additive stepSublistAdd]
theorem stepSublistMul (h : FreeGroup.Red.Step l m) : m <+ l := by
  cases h with
  | @not s t x b =>
    refine wordIndCons (motive := fun s => s++t <+ s++(x,b)::(x,!b)::t) s ?_ ?_
    · exact (List.Sublist.refl t).cons _ |>.cons _
    · intro y s ih; exact ih.cons₂ _
@[to_additive redSublistAdd]
theorem redSublistMul (h : FreeGroup.Red l m) : m <+ l := by
  induction h with
  | refl => exact List.Sublist.refl _
  | tail _ h ih => exact (stepSublistMul h).trans ih
@[to_additive redAntisymmAdd]
theorem redAntisymmMul (h:FreeGroup.Red l m) (g:FreeGroup.Red m l) : l=m :=
  (redSublistMul g).antisymm (redSublistMul h)
@[to_additive diamondAuxAdd]
theorem diamondAuxMul {l m n p : List (A×Bool)} {a:A} {b:Bool} {c:A} {d:Bool}
    (h : l++(a,b)::(a,!b)::m = n++(c,d)::(c,!d)::p) :
    l++m=n++p ∨ ∃ w, FreeGroup.Red.Step (l++m) w ∧ FreeGroup.Red.Step (n++p) w := by
  refine wordIndCons (motive := fun l => ∀ (m n p : List (A×Bool)) (a c:A) (b d:Bool),
    l++(a,b)::(a,!b)::m=n++(c,d)::(c,!d)::p →
    l++m=n++p ∨ ∃ w, FreeGroup.Red.Step (l++m) w ∧ FreeGroup.Red.Step (n++p) w)
    l ?_ ?_ m n p a c b d h
  · intro m n p a c b d e
    cases n with
    | nil =>
      have e1 := List.cons.inj e
      have e2 := List.cons.inj e1.2
      exact Or.inl e2.2
    | cons x xs =>
      cases xs with
      | nil =>
        have e1 := List.cons.inj e
        have e2 := List.cons.inj e1.2
        have e3 := Prod.mk.inj e2.1
        cases e1.1
        cases e3.1
        cases e3.2
        cases b <;> exact Or.inl e2.2
      | cons y ys =>
        have e1 := List.cons.inj e
        have e2 := List.cons.inj e1.2
        cases e1.1
        cases e2.1
        cases e2.2
        exact Or.inr ⟨ys++p,FreeGroup.Red.Step.not,@FreeGroup.Red.Step.not A [] (ys++p) a b⟩
  · intro x l ih m n p a c b d e
    cases n with
    | nil =>
      cases l with
      | nil =>
        have e1 := List.cons.inj e
        have e2 := List.cons.inj e1.2
        have e3 := Prod.mk.inj e2.1
        cases e1.1
        cases e3.1
        cases e3.2
        cases d <;> exact Or.inl e2.2
      | cons y ys =>
        have e1 := List.cons.inj e
        have e2 := List.cons.inj e1.2
        cases e1.1
        cases e2.1
        cases e2.2
        exact Or.inr ⟨ys++m,@FreeGroup.Red.Step.not A [] (ys++m) c d,FreeGroup.Red.Step.not⟩
    | cons y ys =>
      have e1 := List.cons.inj e
      cases e1.1
      rcases ih m ys p a c b d e1.2 with q|⟨w,h1,h2⟩
      · exact Or.inl (congrArg (List.cons x) q)
      · exact Or.inr ⟨x::w,stepConsMul h1,stepConsMul h2⟩
@[to_additive diamondAdd]
theorem diamondMul {l m n p : List (A×Bool)} (h:FreeGroup.Red.Step l n) (g:FreeGroup.Red.Step m p)
    (e:l=m) : n=p ∨ ∃ w, FreeGroup.Red.Step n w ∧ FreeGroup.Red.Step p w := by
  cases h; cases g; exact diamondAuxMul e
@[to_additive churchRosserAdd]
theorem churchRosserMul {l m n : List (A×Bool)} :
    FreeGroup.Red l m → FreeGroup.Red l n → Join FreeGroup.Red m n :=
  Relation.church_rosser fun _ b c h g =>
    match b,c,diamondMul h g rfl with
    | b,_,Or.inl rfl => ⟨b,ReflGen.refl,ReflTransGen.refl⟩
    | _,_,Or.inr ⟨w,h1,h2⟩ => ⟨w,ReflGen.single h1,ReflTransGen.single h2⟩
@[to_additive redConsIffAdd]
theorem redConsIffMul (x:A×Bool) : FreeGroup.Red (x::l) (x::m) ↔ FreeGroup.Red l m := by
  constructor
  · generalize e1:(x::l : List _) = u
    generalize e2:(x::m : List _) = v
    intro h
    induction h using Relation.ReflTransGen.head_induction_on generalizing l m with
    | refl =>
      subst_vars
      cases e2
      exact ReflTransGen.refl
    | head h1 h ih =>
      subst_vars
      rcases x with ⟨a,b⟩
      rcases stepConsLeftIffMul.mp h1 with ⟨w,hw,rfl⟩|rfl
      · exact (ReflTransGen.head hw (ih rfl rfl))
      · exact (redConsMul h).tail (by cases b <;> exact @FreeGroup.Red.Step.not A [] _ a _)
  · exact redConsMul
@[to_additive redAppendIffAdd]
theorem redAppendIffMul (w:List (A×Bool)) :
    FreeGroup.Red (w++l) (w++m) ↔ FreeGroup.Red l m := by
  refine wordIndCons (motive:=fun w => FreeGroup.Red (w++l) (w++m) ↔ FreeGroup.Red l m) w Iff.rfl ?_
  intro x w ih
  exact (redConsIffMul x).trans ih
@[to_additive joinEquivAdd]
theorem joinEquivMul : Equivalence (Join (@FreeGroup.Red A)) :=
  equivalence_join_reflTransGen fun _ b c h g =>
    match b,c,diamondMul h g rfl with
    | b,_,Or.inl rfl=>⟨b,ReflGen.refl,ReflTransGen.refl⟩
    | _,_,Or.inr ⟨w,h1,h2⟩=>⟨w,ReflGen.single h1,ReflTransGen.single h2⟩
@[to_additive eqvJoinAdd]
theorem eqvJoinMul : EqvGen FreeGroup.Red.Step l m ↔ Join FreeGroup.Red l m :=
  by
    constructor
    · intro h
      induction h with
      | rel _ b h => exact ⟨b,ReflTransGen.single h,ReflTransGen.refl⟩
      | refl a => exact joinEquivMul.refl a
      | symm _ _ _ ih => exact joinEquivMul.symm ih
      | trans _ _ _ _ _ ih1 ih2 => exact joinEquivMul.trans ih1 ih2
    · intro ⟨w,h,g⟩
      have lift {x y : List (A×Bool)} (r:FreeGroup.Red x y) : EqvGen FreeGroup.Red.Step x y := by
        induction r with
        | refl => exact EqvGen.refl _
        | tail _ r ih => exact EqvGen.trans _ _ _ ih (EqvGen.rel _ _ r)
      exact EqvGen.trans _ _ _ (lift h) (EqvGen.symm _ _ (lift g))
@[to_additive consNilIffAdd]
theorem consNilIffMul {a:A} {b:Bool} : FreeGroup.Red ((a,b)::l) [] ↔ FreeGroup.Red l [(a,!b)] := by
  constructor
  · intro h
    have h1 : FreeGroup.Red ((a,!b)::(a,b)::l) [(a,!b)] := redConsMul h
    have h2 : FreeGroup.Red ((a,!b)::(a,b)::l) l := ReflTransGen.single (by cases b <;> exact @FreeGroup.Red.Step.not A [] l a _)
    obtain ⟨w,hw,hz⟩ := churchRosserMul h1 h2
    have eq := redSingletonMul.mp hw
    rw [eq] at hz
    exact hz
  · intro h
    exact (redConsMul h).tail (@FreeGroup.Red.Step.not A [] [] a b)
@[to_additive reducedNotStepAdd]
theorem reducedNotStepMul (h:FreeGroup.IsReduced l) : ¬FreeGroup.Red.Step l m := by
  intro g
  cases g with
  | @not s t a b =>
    refine wordIndCons (motive:=fun s => FreeGroup.IsReduced (s++(a,b)::(a,!b)::t) → False) s ?_ ?_ h
    · intro h
      have h1 := (List.isChain_cons_cons.mp h).1 rfl
      cases b <;> cases h1
    · intro x s ih h
      cases s with
      | nil => exact ih (List.isChain_cons_cons.mp h).2
      | cons y s => exact ih (List.isChain_cons_cons.mp h).2
@[to_additive reducedOfNoStepAdd]
theorem reducedOfNoStepMul (h:∀ m, ¬FreeGroup.Red.Step l m) : FreeGroup.IsReduced l := by
  refine wordIndCons (motive:=fun l => (∀ m, ¬FreeGroup.Red.Step l m) → FreeGroup.IsReduced l) l ?_ ?_ h
  · intro _;exact List.IsChain.nil
  · intro x s ih h
    cases s with
    | nil=>exact List.IsChain.singleton _
    | cons y s =>
      apply List.IsChain.cons_cons
      · rcases x with ⟨a,b⟩
        rcases y with ⟨c,d⟩
        intro e
        change a=c at e; cases e
        cases b <;> cases d
        · rfl
        · exact False.elim (h s (@FreeGroup.Red.Step.not A [] s a false))
        · exact False.elim (h s (@FreeGroup.Red.Step.not A [] s a true))
        · rfl
      · exact ih (fun m hm=>h _ (stepConsMul hm))
@[to_additive reducedIffAdd]
theorem reducedIffMul : FreeGroup.IsReduced l ↔ ∀ m, ¬FreeGroup.Red.Step l m :=
  ⟨fun h _=>reducedNotStepMul h,reducedOfNoStepMul⟩
@[to_additive reducedRedIffAdd]
theorem reducedRedIffMul (h:FreeGroup.IsReduced l) : FreeGroup.Red l m ↔ m=l := by
  constructor
  · intro g
    induction g with
    | refl => rfl
    | tail _ g ih => cases ih; exact False.elim (reducedNotStepMul h g)
  · intro e;cases e;exact ReflTransGen.refl
end Peanlib.CloudWordReduction
