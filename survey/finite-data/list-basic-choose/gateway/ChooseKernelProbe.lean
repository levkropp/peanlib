import Mathlib.Data.List.Basic
import Lean
namespace Peanlib.ScopeListSum
universe u
def basicChooseXCF {α:Type u} (p:α→Prop) [DecidablePred p] : (l:List α)→(∃ a,a∈l ∧ p a)→{a // a∈l ∧ p a}
  | [],h=>False.elim (by obtain ⟨a,hm,_⟩:=h;exact nomatch hm)
  | a::l,h=>if ha:p a then ⟨a,⟨List.Mem.head _,ha⟩⟩ else
    match basicChooseXCF p l (by
      obtain ⟨x,hx,hp⟩:=h
      cases hx with
      | head=>exact False.elim (ha hp)
      | tail _ hx=>exact ⟨x,hx,hp⟩) with
    | ⟨b,hb⟩=>⟨b,⟨List.Mem.tail _ hb.1,hb.2⟩⟩
def basicChooseCF {α:Type u} (p:α→Prop) [DecidablePred p] (l:List α) (h:∃ a,a∈l ∧ p a) : α := (basicChooseXCF p l h).val
end Peanlib.ScopeListSum

#print axioms Peanlib.ScopeListSum.basicChooseXCF
#print axioms Peanlib.ScopeListSum.basicChooseCF
open Lean Elab Command
run_cmd
  let env ← getEnv
  let u := Level.param `u
  for (a,b) in [(``List.chooseX,``Peanlib.ScopeListSum.basicChooseXCF),(``List.choose,``Peanlib.ScopeListSum.basicChooseCF)] do
    match Kernel.isDefEq env {} (mkConst a [u]) (mkConst b [u]) with
    | .ok x => logInfo m!"{a} defeq {x}"
    | .error _=>logInfo m!"{a} error"
