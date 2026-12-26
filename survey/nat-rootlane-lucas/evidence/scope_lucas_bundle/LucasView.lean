import ChooseView
import Mathlib.Data.Nat.Choose.Lucas
namespace Peanlib.LucasView
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialChooseView
abbrev NMod (p a b:Nat) := NEx fun u=>NEx fun v=>a+p*u=b+p*v
abbrev LucasLaw := ∀ p:Nat, PrimePA p→∀ q r t j z l h:Nat, NLt r p→NLt j p→ChoosePA (p*q+r) (p*t+j) z→ChoosePA r j l→ChoosePA q t h→NMod p z (l*h)
abbrev Bundle := NPair AppendLaw LucasLaw
end Peanlib.LucasView
