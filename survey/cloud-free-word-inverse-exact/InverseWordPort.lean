import ReductionPort
namespace Peanlib.CloudInverseWord
open Peanlib.CloudFiniteWord Peanlib.CloudWordReduction Relation
universe u
variable {A:Type u} {l m : List (A×Bool)}
set_option linter.translateGenerateName false
private def flipLetter (x:A×Bool) : A×Bool := (x.1,!x.2)
private theorem mapLength (l:List (A×Bool)) : (l.map flipLetter).length=l.length := by
  refine wordIndCons (motive:=fun l => (l.map flipLetter).length=l.length) l rfl ?_
  intro x l ih
  exact congrArg Nat.succ ih
private theorem mapAppend (l m:List (A×Bool)) : (l++m).map flipLetter=l.map flipLetter++m.map flipLetter := by
  refine wordIndCons (motive:=fun l => (l++m).map flipLetter=l.map flipLetter++m.map flipLetter) l rfl ?_
  intro x l ih
  exact congrArg (List.cons (flipLetter x)) ih
@[to_additive invLengthAdd]
theorem invLengthMul : (FreeGroup.invRev l).length=l.length := by
  change (l.map flipLetter).reverse.length=l.length
  rw [lengthReverse,mapLength]
@[to_additive invAppendAdd]
theorem invAppendMul : FreeGroup.invRev (l++m)=FreeGroup.invRev m++FreeGroup.invRev l := by
  change ((l++m).map flipLetter).reverse=(m.map flipLetter).reverse++(l.map flipLetter).reverse
  rw [mapAppend,reverseAppend]
@[to_additive invConsAdd]
theorem invConsMul {x:A×Bool} : FreeGroup.invRev (x::l)=FreeGroup.invRev l++FreeGroup.invRev [x] :=
  @invAppendMul A [x] l
@[to_additive invInvoluteAdd]
theorem invInvoluteMul : FreeGroup.invRev (FreeGroup.invRev l)=l := by
  refine wordIndCons (motive:=fun l => FreeGroup.invRev (FreeGroup.invRev l)=l) l rfl ?_
  intro x l ih
  rw [invConsMul, invAppendMul, ih]
  rcases x with ⟨a,b⟩
  cases b <;> rfl
@[to_additive invFormAdd]
theorem invFormMul : Function.Involutive (@FreeGroup.invRev A) := fun _=>invInvoluteMul
@[to_additive invInjAdd]
theorem invInjMul : Function.Injective (@FreeGroup.invRev A) := by
  intro l m e
  exact (invInvoluteMul.symm.trans (congrArg FreeGroup.invRev e)).trans invInvoluteMul
@[to_additive invSurjAdd]
theorem invSurjMul : Function.Surjective (@FreeGroup.invRev A) := fun l=>⟨FreeGroup.invRev l,invInvoluteMul⟩
@[to_additive invBijAdd]
theorem invBijMul : Function.Bijective (@FreeGroup.invRev A) := ⟨invInjMul,invSurjMul⟩
private theorem assoc (l m n : List (A×Bool)) : (l++m)++n=l++(m++n) := by
  refine wordIndCons (motive:=fun l => (l++m)++n=l++(m++n)) l rfl ?_
  intro x l ih
  exact congrArg (List.cons x) ih
@[to_additive stepInvAdd]
theorem stepInvMul (h:FreeGroup.Red.Step l m) : FreeGroup.Red.Step (FreeGroup.invRev l) (FreeGroup.invRev m) := by
  cases h with
  | @not s t a b =>
    rw [invAppendMul,invAppendMul,invConsMul,invConsMul,assoc,assoc]
    cases b
    · exact @FreeGroup.Red.Step.not A (FreeGroup.invRev t) (FreeGroup.invRev s) a false
    · exact @FreeGroup.Red.Step.not A (FreeGroup.invRev t) (FreeGroup.invRev s) a true
@[to_additive redInvAdd]
theorem redInvMul (h:FreeGroup.Red l m) : FreeGroup.Red (FreeGroup.invRev l) (FreeGroup.invRev m) :=
  ReflTransGen.lift FreeGroup.invRev (fun _ _=>stepInvMul) l m h
@[to_additive stepInvIffAdd]
theorem stepInvIffMul : FreeGroup.Red.Step (FreeGroup.invRev l) (FreeGroup.invRev m) ↔ FreeGroup.Red.Step l m := by
  constructor
  · intro h; have g := stepInvMul h;rw [invInvoluteMul,invInvoluteMul] at g;exact g
  · exact stepInvMul
@[to_additive redInvIffAdd]
theorem redInvIffMul : FreeGroup.Red (FreeGroup.invRev l) (FreeGroup.invRev m) ↔ FreeGroup.Red l m := by
  constructor
  · intro h; have g := redInvMul h;rw [invInvoluteMul,invInvoluteMul] at g;exact g
  · exact redInvMul
end Peanlib.CloudInverseWord
