import LLClosedBaseLLStrictNativeMinHost
import LLClosedBaseLLStrictNativeResidueLinked
import LLClosedTraceReplay
import Lean.Util.CollectAxioms
namespace Peanlib.LLClosedHost
open LLClosedBase.ScopeListSum
open Lean Elab Command
def pairNat : Nat → Nat × Nat
 | 0 => (2,1)
 | n+1 => let p:=pairNat n; (p.1*p.1+3*(p.2*p.2),2*(p.1*p.2))
abbrev Rule (A B C D G H n:Nat) :=
 ∀ i a b z x y w, NLt i n → Cell A B i a → Cell C D i b → Cell G H i z → Cell A B (i+1) x → Cell C D (i+1) y → Cell G H (i+1) w →
 NPair (x=a*a+3*(b*b)) (NPair (y=2*(a*b)) (w+2=z*z))
abbrev Law := ∀ A B C D G H, Cell A B 0 2 → Cell C D 0 1 → Cell G H 0 4 → ∀ n, Rule A B C D G H n →
 ∀ a b z, Cell A B n a → Cell C D n b → Cell G H n z → NPair (a*a=1+3*(b*b)) (z=2*a)
run_cmd liftTermElabM do
 let env ← getEnv
 let some (.thmInfo prior) := env.find? `LLClosedTraceReplay.exportedNegative | throwError "missing closed PA"
 let ty := mkConst `Peanlib.LLClosedHost.Law
 let .ok true := Kernel.isDefEq env {} prior.type ty | throwError "full PA trace target mismatch"
 addDecl (.thmDecl {name := `Peanlib.LLClosedHost.certified,levelParams := [],type := ty,value := mkConst `LLClosedTraceReplay.exportedNegative})
theorem traceWitness (app:AppendLaw) (n:Nat) (deny:∀ A B C D G H, Cell A B 0 2 → Cell C D 0 1 → Cell G H 0 4 → Rule A B C D G H n → Cell A B n (pairNat n).1 → Cell C D n (pairNat n).2 → Cell G H n (llPlainNat n) → False) : False := by
 let f:=fun j=>(pairNat j).1
 let g:=fun j=>(pairNat j).2
 apply tableExists app f (n+1)
 intro A nA; apply nA; intro B ta
 apply tableExists app g (n+1)
 intro C nC; apply nC; intro D tb
 apply tableExists app llPlainNat (n+1)
 intro G nG; apply nG; intro H tc
 have step : Rule A B C D G H n := by
   intro i a b z x y w hi ha hb hz hx hy hw
   have ilt: i<n := (nLtIff _ _).mp hi
   have i0:NLt i (n+1) := (nLtIff _ _).mpr (Nat.lt_trans ilt (Nat.lt_succ_self _))
   have i1:NLt (i+1) (n+1) := (nLtIff _ _).mpr (Nat.succ_lt_succ ilt)
   have ea:=cellUnique ha (ta i i0)
   have eb:=cellUnique hb (tb i i0)
   have ez:=cellUnique hz (tc i i0)
   have ex:=cellUnique hx (ta (i+1) i1)
   have ey:=cellUnique hy (tb (i+1) i1)
   have ew:=cellUnique hw (tc (i+1) i1)
   subst a; subst b; subst z; subst x; subst y; subst w
   have hh : 2 ≤ llPlainNat i * llPlainNat i := llSquareNatGe2 _ (Nat.le_trans (by decide:2≤4) (llPlainGe4 i))
   have h : llPlainNat (i+1)+2 = llPlainNat i * llPlainNat i := by
     change Nat.pow (llPlainNat i) 2-2+2=_
     rw [llSquare]
     exact (Nat.add_comm _ _).trans (addSub hh)
   exact fun no=>no rfl (fun no2=>no2 rfl h)
 exact deny A B C D G H (ta 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))) (tb 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))) (tc 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))) step (ta n ((nLtIff _ _).mpr (Nat.lt_succ_self _))) (tb n ((nLtIff _ _).mpr (Nat.lt_succ_self _))) (tc n ((nLtIff _ _).mpr (Nat.lt_succ_self _)))
theorem naturalClosed (app:AppendLaw) (n:Nat) : llPlainNat n=2*(pairNat n).1 := by
 apply Decidable.byContradiction; intro bad
 apply traceWitness app n
 intro A B C D G H hA hC hG rule a b z
 exact certified A B C D G H hA hC hG n rule _ _ _ a b z (fun _ link=>bad link)
theorem naturalClosedFull (n:Nat) : llPlainNat n=2*(pairNat n).1 := by
 apply Decidable.byContradiction; intro bad
 apply LLClosedBaseLLStrictNativeResidueLinked.exportedNegative
 intro app rest
 exact bad (naturalClosed app n)
#print axioms certified
#print axioms traceWitness
#print axioms naturalClosed
#print axioms naturalClosedFull
end Peanlib.LLClosedHost
