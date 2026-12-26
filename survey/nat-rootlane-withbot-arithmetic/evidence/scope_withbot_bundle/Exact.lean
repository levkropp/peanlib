import WithBotNative
namespace Peanlib.WithBotExact
open Peanlib.WithBotView Peanlib.Compare Peanlib.WithBotNative
def coeT (n:Nat) : T := some n
def bottomT : T := none
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem small0 : ∀ (a b:T), cleanAdd a b=coeT 0 ↔ (a=coeT 0 ∧ b=coeT 0) := by
  intro a b
  apply Stable.take; intro deny; apply Peanlib.WithBotNative.laws
  intro small0 rest; apply rest; intro small1 rest; apply rest; intro small2 rest; apply rest; intro small3 rest; apply rest; intro nonneg rest; apply rest; intro ltZero rest; apply rest; intro oneLe rest; apply rest; intro ltOne addOneLe
  exact deny ((fun a b=> (nBiIff (tagEq (cleanAdd a b) (coeT 0)) (nAndIff (tagEq a (coeT 0)) (tagEq b (coeT 0)))).mp (small0 (tag a) (tag b) (tag (cleanAdd a b)) (addWitness a b))) a b)
theorem small1 : ∀ (a b:T), cleanAdd a b=coeT 1 ↔ ((a=coeT 0 ∧ b=coeT 1) ∨ (a=coeT 1 ∧ b=coeT 0)) := by
  intro a b
  apply Stable.take; intro deny; apply Peanlib.WithBotNative.laws
  intro small0 rest; apply rest; intro small1 rest; apply rest; intro small2 rest; apply rest; intro small3 rest; apply rest; intro nonneg rest; apply rest; intro ltZero rest; apply rest; intro oneLe rest; apply rest; intro ltOne addOneLe
  exact deny ((fun a b=> (nBiIff (tagEq (cleanAdd a b) (coeT 1)) (nOrIff (nAndIff (tagEq a (coeT 0)) (tagEq b (coeT 1))) (nAndIff (tagEq a (coeT 1)) (tagEq b (coeT 0))))).mp (small1 (tag a) (tag b) (tag (cleanAdd a b)) (addWitness a b))) a b)
theorem small2 : ∀ (a b:T), cleanAdd a b=coeT 2 ↔ ((a=coeT 0 ∧ b=coeT 2) ∨ ((a=coeT 1 ∧ b=coeT 1) ∨ (a=coeT 2 ∧ b=coeT 0))) := by
  intro a b
  apply Stable.take; intro deny; apply Peanlib.WithBotNative.laws
  intro small0 rest; apply rest; intro small1 rest; apply rest; intro small2 rest; apply rest; intro small3 rest; apply rest; intro nonneg rest; apply rest; intro ltZero rest; apply rest; intro oneLe rest; apply rest; intro ltOne addOneLe
  exact deny ((fun a b=> (nBiIff (tagEq (cleanAdd a b) (coeT 2)) (nOrIff (nAndIff (tagEq a (coeT 0)) (tagEq b (coeT 2))) (nOrIff (nAndIff (tagEq a (coeT 1)) (tagEq b (coeT 1))) (nAndIff (tagEq a (coeT 2)) (tagEq b (coeT 0)))))).mp (small2 (tag a) (tag b) (tag (cleanAdd a b)) (addWitness a b))) a b)
theorem small3 : ∀ (a b:T), cleanAdd a b=coeT 3 ↔ ((a=coeT 0 ∧ b=coeT 3) ∨ ((a=coeT 1 ∧ b=coeT 2) ∨ ((a=coeT 2 ∧ b=coeT 1) ∨ (a=coeT 3 ∧ b=coeT 0)))) := by
  intro a b
  apply Stable.take; intro deny; apply Peanlib.WithBotNative.laws
  intro small0 rest; apply rest; intro small1 rest; apply rest; intro small2 rest; apply rest; intro small3 rest; apply rest; intro nonneg rest; apply rest; intro ltZero rest; apply rest; intro oneLe rest; apply rest; intro ltOne addOneLe
  exact deny ((fun a b=> (nBiIff (tagEq (cleanAdd a b) (coeT 3)) (nOrIff (nAndIff (tagEq a (coeT 0)) (tagEq b (coeT 3))) (nOrIff (nAndIff (tagEq a (coeT 1)) (tagEq b (coeT 2))) (nOrIff (nAndIff (tagEq a (coeT 2)) (tagEq b (coeT 1))) (nAndIff (tagEq a (coeT 3)) (tagEq b (coeT 0))))))).mp (small3 (tag a) (tag b) (tag (cleanAdd a b)) (addWitness a b))) a b)
theorem nonneg : ∀ n:Nat,WithBot.LE (coeT 0) (coeT n) := by
  intro n
  apply Stable.take; intro deny; apply Peanlib.WithBotNative.laws
  intro small0 rest; apply rest; intro small1 rest; apply rest; intro small2 rest; apply rest; intro small3 rest; apply rest; intro nonneg rest; apply rest; intro ltZero rest; apply rest; intro oneLe rest; apply rest; intro ltOne addOneLe
  exact deny ((fun n=>(leTag (coeT 0) (coeT n)).mp ((nLe _ _).mp (nonneg n))) n)
theorem ltZero : ∀ a:T,WithBot.LT a (coeT 0) ↔ a=bottomT := by
  intro a
  apply Stable.take; intro deny; apply Peanlib.WithBotNative.laws
  intro small0 rest; apply rest; intro small1 rest; apply rest; intro small2 rest; apply rest; intro small3 rest; apply rest; intro nonneg rest; apply rest; intro ltZero rest; apply rest; intro oneLe rest; apply rest; intro ltOne addOneLe
  exact deny ((fun a=>(nBiIff ((nLt _ _).trans (ltTag a (coeT 0))) (tagEq a bottomT)).mp (ltZero (tag a))) a)
theorem oneLe : ∀ a:T,WithBot.LE (coeT 1) a ↔ WithBot.LT (coeT 0) a := by
  intro a
  apply Stable.take; intro deny; apply Peanlib.WithBotNative.laws
  intro small0 rest; apply rest; intro small1 rest; apply rest; intro small2 rest; apply rest; intro small3 rest; apply rest; intro nonneg rest; apply rest; intro ltZero rest; apply rest; intro oneLe rest; apply rest; intro ltOne addOneLe
  exact deny ((fun a=>(nBiIff ((nLe _ _).trans (leTag (coeT 1) a)) ((nLt _ _).trans (ltTag (coeT 0) a))).mp (oneLe (tag a))) a)
theorem ltOne : ∀ a:T,WithBot.LT a (coeT 1) ↔ WithBot.LE a (coeT 0) := by
  intro a
  apply Stable.take; intro deny; apply Peanlib.WithBotNative.laws
  intro small0 rest; apply rest; intro small1 rest; apply rest; intro small2 rest; apply rest; intro small3 rest; apply rest; intro nonneg rest; apply rest; intro ltZero rest; apply rest; intro oneLe rest; apply rest; intro ltOne addOneLe
  exact deny ((fun a=>(nBiIff ((nLt _ _).trans (ltTag a (coeT 1))) ((nLe _ _).trans (leTag a (coeT 0)))).mp (ltOne (tag a))) a)
theorem addOneLe : ∀ a b:T,WithBot.LT a b→WithBot.LE (cleanAdd a (coeT 1)) b := by
  intro a b h
  apply Stable.take; intro deny; apply Peanlib.WithBotNative.laws
  intro small0 rest; apply rest; intro small1 rest; apply rest; intro small2 rest; apply rest; intro small3 rest; apply rest; intro nonneg rest; apply rest; intro ltZero rest; apply rest; intro oneLe rest; apply rest; intro ltOne addOneLe
  exact deny ((fun a b h=>((nLe _ _).trans (leTag (cleanAdd a (coeT 1)) b)).mp (addOneLe (tag a) (tag b) (tag (cleanAdd a (coeT 1))) (addWitness a (coeT 1)) (((nLt _ _).trans (ltTag a b)).mpr h))) a b h)
end Peanlib.WithBotExact
#print axioms Peanlib.WithBotExact.small0
#print axioms Peanlib.WithBotExact.small1
#print axioms Peanlib.WithBotExact.small2
#print axioms Peanlib.WithBotExact.small3
#print axioms Peanlib.WithBotExact.nonneg
#print axioms Peanlib.WithBotExact.ltZero
#print axioms Peanlib.WithBotExact.oneLe
#print axioms Peanlib.WithBotExact.ltOne
#print axioms Peanlib.WithBotExact.addOneLe