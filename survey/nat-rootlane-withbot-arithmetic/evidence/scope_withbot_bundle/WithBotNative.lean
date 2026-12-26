import Replay
import View
import Lean.Elab.Command
namespace Peanlib.WithBotNative
open Peanlib.WithBotView Peanlib.Compare
abbrev NOr (P Q:Prop) := (P→False)→Q
abbrev NLe (a b:Nat) := (∀ k:Nat,a+k=b→False)→False
abbrev NLt (a b:Nat) := NLe (a+1) b
theorem nLe (a b:Nat) : NLe a b ↔ a≤b := ⟨fun h=>Stable.take fun no=>h fun _k e=>no (Nat.le.intro e),fun h no=>let ⟨k,e⟩ := Nat.le.dest h; no k e⟩
theorem nLt (a b:Nat) : NLt a b ↔ a<b := nLe _ _
abbrev Small0 := ∀ a b c:Nat,BotAdd a b c→NPair ((c=1)→(NPair (a=1) (b=1))) ((NPair (a=1) (b=1))→c=1)
abbrev Small1 := ∀ a b c:Nat,BotAdd a b c→NPair ((c=2)→(NOr (NPair (a=1) (b=2)) (NPair (a=2) (b=1)))) ((NOr (NPair (a=1) (b=2)) (NPair (a=2) (b=1)))→c=2)
abbrev Small2 := ∀ a b c:Nat,BotAdd a b c→NPair ((c=3)→(NOr (NPair (a=1) (b=3)) (NOr (NPair (a=2) (b=2)) (NPair (a=3) (b=1))))) ((NOr (NPair (a=1) (b=3)) (NOr (NPair (a=2) (b=2)) (NPair (a=3) (b=1))))→c=3)
abbrev Small3 := ∀ a b c:Nat,BotAdd a b c→NPair ((c=4)→(NOr (NPair (a=1) (b=4)) (NOr (NPair (a=2) (b=3)) (NOr (NPair (a=3) (b=2)) (NPair (a=4) (b=1)))))) ((NOr (NPair (a=1) (b=4)) (NOr (NPair (a=2) (b=3)) (NOr (NPair (a=3) (b=2)) (NPair (a=4) (b=1)))))→c=4)
abbrev Nonneg := ∀ a:Nat,NLe 1 (a+1)
abbrev LtZero := ∀ a:Nat,NPair (NLt a 1→a=0) (a=0→NLt a 1)
abbrev OneLe := ∀ a:Nat,NPair (NLe 2 a→NLt 1 a) (NLt 1 a→NLe 2 a)
abbrev LtOne := ∀ a:Nat,NPair (NLt a 2→NLe a 1) (NLe a 1→NLt a 2)
abbrev AddOneLe := ∀ a b c:Nat,BotAdd a 2 c→NLt a b→NLe c b
abbrev Bundle := NPair (Small0) (NPair (Small1) (NPair (Small2) (NPair (Small3) (NPair (Nonneg) (NPair (LtZero) (NPair (OneLe) (NPair (LtOne) (AddOneLe))))))))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "proof missing"
  let ty := mkConst `Peanlib.WithBotNative.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "PA WithBot interpretation type mismatch"
  addDecl (.thmDecl {name := `Peanlib.WithBotNative.laws, levelParams := [],type := ty,value := mkConst `Replay.exportedNegative})
end Peanlib.WithBotNative
#print axioms Peanlib.WithBotNative.laws

