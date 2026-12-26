
namespace Peanlib.ScopeListSum
universe u v
abbrev mlBelow {α:Type u} (l:List α) := List.below (motive:=fun _ : List α=>Array α→List α) l
def mlMatchCF {α:Type u} (motive:List α→Array α→Sort v) (l:List α) (acc:Array α)
    (nil:∀ a,motive [] a) (one:∀ x a,motive [x] a) (cons:∀ x xs a,motive (x::xs) a) : motive l acc :=
  List.casesOn l (nil acc) (fun a tail=>sparseNilCF (motive:=fun tail=>motive (a::tail) acc) tail (one a acc) (fun _=>cons a tail acc))
def mlBody {α:Type u} (f:α→α) (l:List α) (b:mlBelow l) (acc:Array α) : List α :=
  (mlMatchCF (fun l _=>mlBelow l→List α) l acc
    (fun _ _=>[]) (fun a acc _=>acc.toListAppend [f a]) (fun a _ acc b=>b.1 (acc.push a))) b
def mlGo {α:Type u} (f:α→α) (l:List α) (acc:Array α) : List α :=
  List.brecOn (motive:=fun _ : List α=>Array α→List α) l (mlBody f) acc
def mlCF {α:Type u} (f:α→α) (l:List α) : List α := mlGo f l #[]
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst ``List.modifyLast.go [Level.zero]) (mkConst ``mlGo [Level.zero]) | throwError "native modifyLast go defeq failed"
  let .ok true := Kernel.isDefEq env {} (mkConst ``List.modifyLast [Level.zero]) (mkConst ``mlCF [Level.zero]) | throwError "native modifyLast defeq failed"
theorem mlGoConsCF {α:Type u} (f:α→α) (a:α) (l:List α) (h:l≠[]) (acc:Array α) :
    mlGo f (a::l) acc=mlGo f l (acc.push a) := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons b l=>rfl
theorem mlNonemptyAppend {α:Type u} (l:List α) (a:α) : l++[a]≠[] := by
  cases l <;> intro h <;> cases h
theorem mlGoValuePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→α) (a:α) (l:List α) (r:Array α) :
    mlGo f (l++[a]) r=r.toList++(l++[f a]) := by
  induction l generalizing r with
  | nil=>exact lookmapAppendArrayPA unshift r [f a]
  | cons b l ih=>
    change mlGo f (b::(l++[a])) r=r.toList++b::(l++[f a])
    rw [mlGoConsCF f b _ (mlNonemptyAppend l a),ih,Peanlib.LookmapClean.pushList]
    exact basicAppendAssocPA shift zero r.toList [b] _
theorem mlGoConcatPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→α) (a:α) (l:List α) (r:Array α) :
    mlGo f (l++[a]) r=r.toListAppend (mlGo f (l++[a]) #[]) := by
  rw [mlGoValuePA shift unshift zero,lookmapAppendArrayPA unshift,mlGoValuePA shift unshift zero]
  rfl
theorem mlConcatPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→α) (a:α) (l:List α) :
    mlCF f (l++[a])=l++[f a] := mlGoValuePA shift unshift zero f a l #[]
theorem mlSnocCF {α:Type u} (l:List α) : l=[]∨∃ t a,l=t++[a] := by
  induction l with
  | nil=>exact Or.inl rfl
  | cons a l ih=>cases ih with
    | inl e=>exact Or.inr ⟨[],a,congrArg (List.cons a) e⟩
    | inr h=>obtain ⟨t,b,e⟩:=h;exact Or.inr ⟨a::t,b,congrArg (List.cons a) e⟩
theorem mlAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→α) (l r:List α) (h:r≠[]) :
    mlCF f (l++r)=l++mlCF f r := by
  cases mlSnocCF r with
  | inl e=>exact False.elim (h e)
  | inr ex=>
    obtain ⟨t,a,rfl⟩:=ex
    rw [← basicAppendAssocPA shift zero,mlConcatPA shift unshift zero,mlConcatPA shift unshift zero,basicAppendAssocPA shift zero]
end Peanlib.ScopeListSum
