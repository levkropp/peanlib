import FinPermDecomposeExact
namespace Peanlib.OptionPermDecomposeExact
open Peanlib.FinPermDecomposeExact
universe u
def swapCF {α:Type u} [DecidableEq α] (a b r:Option α) : Option α :=
  if r=a then b else if r=b then a else r
def decompCF {α:Type u} [DecidableEq α] (p:Option α) (e:Equiv.Perm α) (x:Option α) : Option α :=
  swapCF none p (Option.map e.toFun x)
def decompRaw {α:Type u} [DecidableEq α] (p:Option α) (e:Equiv.Perm α) (x:Option α) : Option α :=
  Equiv.Perm.decomposeOption.symm (p,e) x
def tag {α:Type u} : Option α→Nat
  | none=>0
  | some _=>1
private theorem zeroTag {α:Type u} (x:Option α) : tag x=0→x=none := by
  cases x with
  | none => intro _; rfl
  | some a => intro h; exact False.elim (Nat.noConfusion h)
private theorem tagIdGraph {α:Type u} (x:Option α) : SwapG 0 (tag x) (tag x) := by
  cases x with
  | none =>
    intro deny
    exact deny (fun _=>rfl) (fun rest=>rest (fun h _=>(h rfl).elim) (fun h _=>(h rfl).elim))
  | some a =>
    intro deny
    exact deny (fun h=>Nat.noConfusion h) (fun rest=>rest (fun _ h=>Nat.noConfusion h) (fun _ _=>rfl))
private theorem swapTagGraph {α:Type u} [DecidableEq α] (x:Option α) : SwapG 0 (tag x) (tag (swapCF none none x)) := by
  cases x with
  | none =>
    unfold swapCF
    rw [if_pos rfl]
    exact tagIdGraph (α:=α) none
  | some a =>
    have h : (some a:Option α) ≠ none := by intro e; cases e
    unfold swapCF
    rw [if_neg h,if_neg h]
    exact tagIdGraph (some a)
private theorem sameTag (c:Cert) {α:Type u} [DecidableEq α] (x:Option α) :
    tag (swapCF none none x)=tag x := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ r=>r (fun law _=>no (law _ _ _ _ (swapTagGraph x) (tagIdGraph x))))
private theorem somePayload {α:Type u} [DecidableEq α] (a b:α) (h:swapCF none none (some a)=some b) : b=a := by
  have hn : (some a:Option α) ≠ none := by intro e; cases e
  unfold swapCF at h
  rw [if_neg hn,if_neg hn] at h
  exact (Option.some.inj h).symm
private theorem swapNone (c:Cert) {α:Type u} [DecidableEq α] (r:Option α) : swapCF none none r=r := by
  have ht := sameTag c r
  cases r with
  | none => exact zeroTag _ ht
  | some a =>
    cases he : swapCF none none (some a) with
    | none =>
      rw [he] at ht
      exact False.elim (Nat.noConfusion ht)
    | some b =>
      exact congrArg some (somePayload a b he)
theorem decomposeNone (c:Cert) {α:Type u} [DecidableEq α] (e:Equiv.Perm α) (x:Option α) :
    decompCF none e x=Option.map e.toFun x := swapNone c (Option.map e.toFun x)
end Peanlib.OptionPermDecomposeExact
#print axioms Peanlib.OptionPermDecomposeExact.decompCF
#print axioms Peanlib.OptionPermDecomposeExact.decomposeNone
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let u := Level.param `u
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.OptionPermDecomposeExact.decompRaw [u]) (mkConst `Peanlib.OptionPermDecomposeExact.decompCF [u]) | throwError "full native option permutation decomposition mismatch"
  IO.println "kernel native arbitrary type Option permutation decomposition identity"