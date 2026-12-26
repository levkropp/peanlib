import KummerGraphBridgeBase
namespace Peanlib.PadicLogGraphExact
open Peanlib.ScopeListSum Peanlib.LegendreExact Peanlib.KummerGraphExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev CleanLog := DigitLenPA.Compare.floorLog
abbrev LogLaw := ∀ p n e l x y:Nat, NPr p → (n=0→False) → NFac n p e → KummerVal.Compare.nLog p n l → PGraph p e x → PGraph p (e+1) y →
  NPair (l=e → NLt n y) (NLt n y → l=e)
open Lean Elab Command in
run_cmd liftTermElabM do
  let t ← Elab.Term.elabType (← `(∀ p n:Nat, CleanLog p n = KummerVal.Compare.floorLog p n))
  let t ← instantiateMVars t
  let e ← Elab.Term.elabTerm (← `(fun p n:Nat=>@Eq.refl Nat (CleanLog p n))) none
  let e ← instantiateMVars e
  addDecl (.thmDecl {name := `Peanlib.PadicLogGraphExact.logUnified,levelParams:=[],type:=t,value:=e})

theorem logValueGraph (p n:Nat):KummerVal.Compare.nLog p n (CleanLog p n) :=
  (KummerVal.Compare.nLogIff powTotal p n _).mpr (logUnified p n)

theorem logExactGraph (claim:LogLaw) (p n:Nat) (hp:cleanPrime p) (hn:n≠0) :
    CleanLog p n=cleanVal p n ↔ n<Nat.pow p (cleanVal p n+1) := by
  have result:=claim p n (cleanVal p n) (CleanLog p n) (Nat.pow p (cleanVal p n)) (Nat.pow p (cleanVal p n+1))
    (primeGraph p hp) hn (facGraph p n hp) (logValueGraph p n) (powAt p _) (powAt p _)
  constructor
  · intro e
    apply Decidable.byContradiction; intro bad
    apply result; intro forward _
    exact bad ((nLtIff _ _).mp (forward e))
  · intro bound
    apply Decidable.byContradiction; intro bad
    apply result; intro _ reverse
    exact bad (reverse ((nLtIff _ _).mpr bound))
end Peanlib.PadicLogGraphExact
#print axioms Peanlib.PadicLogGraphExact.logUnified
#print axioms Peanlib.PadicLogGraphExact.logValueGraph
#print axioms Peanlib.PadicLogGraphExact.logExactGraph
