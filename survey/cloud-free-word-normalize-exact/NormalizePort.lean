import InverseWordPort
import Mathlib.GroupTheory.FreeGroup.Reduce
namespace Peanlib.CloudWordNormalize
open Peanlib.CloudFiniteWord Peanlib.CloudWordReduction Peanlib.CloudInverseWord Relation
universe u
variable {A:Type u} {l m : List (A×Bool)} [DecidableEq A]
set_option linter.translateGenerateName false
@[to_additive normalRedAdd]
theorem normalRedMul : FreeGroup.Red l (FreeGroup.reduce l) := by
  refine wordIndCons (motive:=fun l => FreeGroup.Red l (FreeGroup.reduce l)) l ReflTransGen.refl ?_
  intro x l ih
  change FreeGroup.Red (x::l) (List.casesOn (FreeGroup.reduce l) [x] fun y t=>if x.1=y.1 ∧ x.2= !y.2 then t else x::y::t)
  generalize e:FreeGroup.reduce l = w at ih ⊢
  cases w with
  | nil=>exact redConsMul ih
  | cons y t =>
    change FreeGroup.Red (x::l) (if x.1=y.1 ∧ x.2= !y.2 then t else x::y::t)
    split
    · rename_i h
      rcases x with ⟨a,b⟩
      rcases y with ⟨c,d⟩
      obtain ⟨h1,h2⟩:=h
      change a=c at h1;change b= !d at h2
      cases h1;cases h2
      exact (redConsMul ih).tail (by cases d <;> exact @FreeGroup.Red.Step.not A [] t a _)
    · exact redConsMul ih
@[to_additive normalReducedAdd]
theorem normalReducedMul : FreeGroup.IsReduced (FreeGroup.reduce l) := by
  refine wordIndCons (motive:=fun l => FreeGroup.IsReduced (FreeGroup.reduce l)) l List.IsChain.nil ?_
  intro x l ih
  change FreeGroup.IsReduced (List.casesOn (FreeGroup.reduce l) [x] fun y t=>if x.1=y.1 ∧ x.2= !y.2 then t else x::y::t)
  generalize e:FreeGroup.reduce l = w at ih ⊢
  cases w with
  | nil=>exact List.IsChain.singleton _
  | cons y t =>
    change FreeGroup.IsReduced (if x.1=y.1 ∧ x.2= !y.2 then t else x::y::t)
    split
    · cases t with
      | nil=>exact List.IsChain.nil
      | cons z t=>exact (List.isChain_cons_cons.mp ih).2
    · rename_i h
      refine List.IsChain.cons_cons ?_ ih
      rcases x with ⟨a,b⟩
      rcases y with ⟨c,d⟩
      intro e
      change a=c at e
      cases e
      cases b <;> cases d
      · rfl
      · exact False.elim (h ⟨rfl,rfl⟩)
      · exact False.elim (h ⟨rfl,rfl⟩)
      · rfl
@[to_additive normalNotAdd]
theorem normalNotMul {P:Prop} {l m n:List (A×Bool)} {a:A} {b:Bool}
    (h:FreeGroup.reduce l=m++(a,b)::(a,!b)::n) : P :=
  False.elim (reducedNotStepMul (h ▸ normalReducedMul) (@FreeGroup.Red.Step.not A m n a b))
@[to_additive normalMinAdd]
theorem normalMinMul (h:FreeGroup.Red (FreeGroup.reduce l) m) : FreeGroup.reduce l=m :=
  (reducedRedIffMul normalReducedMul |>.mp h).symm
@[to_additive normalIdemAdd]
theorem normalIdemMul : FreeGroup.reduce (FreeGroup.reduce l)=FreeGroup.reduce l :=
  (normalMinMul normalRedMul).symm
@[to_additive normalEqRedAdd]
theorem normalEqRedMul (h:FreeGroup.Red l m) : FreeGroup.reduce l=FreeGroup.reduce m := by
  obtain ⟨w,h1,h2⟩:=churchRosserMul normalRedMul (h.trans normalRedMul)
  exact (normalMinMul h1).trans (normalMinMul h2).symm
@[to_additive normalStepEqAdd]
theorem normalStepEqMul (h:FreeGroup.Red.Step l m) : FreeGroup.reduce l=FreeGroup.reduce m :=
  normalEqRedMul (ReflTransGen.single h)
@[to_additive normalRightAdd]
theorem normalRightMul (h:FreeGroup.Red l m) : FreeGroup.Red l (FreeGroup.reduce m) :=
  h.trans normalRedMul
@[to_additive normalLeftAdd]
theorem normalLeftMul (h:FreeGroup.Red l m) : FreeGroup.Red m (FreeGroup.reduce l) :=
  (normalEqRedMul h).symm ▸ normalRedMul
@[to_additive normalRevAdd]
theorem normalRevMul (h:FreeGroup.Red l m) : FreeGroup.Red m (FreeGroup.reduce l) :=
  normalLeftMul h
@[to_additive normalInvAdd]
theorem normalInvMul {l:List (A×Bool)} : FreeGroup.reduce (FreeGroup.invRev l) = FreeGroup.invRev (FreeGroup.reduce l) := by
  have h : FreeGroup.Red (FreeGroup.invRev l) (FreeGroup.invRev (FreeGroup.reduce l)) := redInvMul normalRedMul
  have hi : FreeGroup.IsReduced (FreeGroup.invRev (FreeGroup.reduce l)) :=
    reducedOfNoStepMul (fun m g => reducedNotStepMul normalReducedMul (by
      have z:=stepInvMul g;rw [invInvoluteMul] at z;exact z))
  obtain ⟨w,h1,h2⟩:=churchRosserMul normalRedMul h
  exact (normalMinMul h1).trans ((reducedRedIffMul hi).mp h2)
@[to_additive normalAppendAdd]
theorem normalAppendMul : FreeGroup.reduce (FreeGroup.reduce l ++ FreeGroup.reduce m) = FreeGroup.reduce (l++m) :=
  (normalEqRedMul (redAppendMul normalRedMul normalRedMul)).symm
@[to_additive normalConsAdd]
theorem normalConsMul (x:A×Bool) : FreeGroup.reduce (x::FreeGroup.reduce l)=FreeGroup.reduce (x::l) :=
  (normalEqRedMul (redConsMul normalRedMul)).symm
@[to_additive reducedNormEqAdd]
theorem reducedNormEqMul (h:FreeGroup.IsReduced l) : FreeGroup.reduce l=l :=
  (reducedRedIffMul h).mp normalRedMul
@[to_additive reducedFromEqAdd]
theorem reducedFromEqMul (h:FreeGroup.reduce l=l) : FreeGroup.IsReduced l :=
  h ▸ normalReducedMul
@[to_additive reducedNormIffAdd]
theorem reducedNormIffMul : FreeGroup.IsReduced l ↔ FreeGroup.reduce l=l :=
  ⟨reducedNormEqMul,reducedFromEqMul⟩
private theorem wordAssoc (l m n:List (A×Bool)) : (l++m)++n=l++(m++n) := by
  refine wordIndCons (motive:=fun l=>(l++m)++n=l++(m++n)) l rfl ?_
  intro x l ih; exact congrArg (List.cons x) ih
@[to_additive normalCancelAdd]
theorem normalCancelMul : FreeGroup.reduce (FreeGroup.invRev l++l)=[] := by
  refine wordIndCons (motive:=fun l=>FreeGroup.reduce (FreeGroup.invRev l++l)=[]) l rfl ?_
  intro x l ih
  rw [invConsMul]
  rcases x with ⟨a,b⟩
  have e : (FreeGroup.invRev l ++ FreeGroup.invRev [(a,b)]) ++ (a,b)::l =
      FreeGroup.invRev l ++ (a,!b)::(a,b)::l := by
    change (FreeGroup.invRev l++[(a,!b)])++(a,b)::l = _
    rw [wordAssoc]
    rfl
  rw [e]
  have h : FreeGroup.Red.Step (FreeGroup.invRev l ++ (a,!b)::(a,b)::l) (FreeGroup.invRev l++l) := by
    cases b <;> exact FreeGroup.Red.Step.not
  exact (normalStepEqMul h).trans ih
end Peanlib.CloudWordNormalize
