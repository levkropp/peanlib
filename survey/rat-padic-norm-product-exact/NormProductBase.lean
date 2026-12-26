import Replay
import NormInteger
import ProductArithmetic
import NNRatDivisionSupport
import MulSupport
import Lean.Elab.Command
namespace Peanlib.PadicNormProduct
open Peanlib.Compare Peanlib.RatValuation Peanlib.PadicNormExact
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev VGraph:=Peanlib.ValuationView.nVal
abbrev ValMulLaw := ∀ p a b:Nat,nPrime p→a≠0→b≠0→∀ z e f:Nat,VGraph p (a*b) z→VGraph p a e→VGraph p b f→z=e+f
abbrev UniqueLaw := ∀ p n e f:Nat,VGraph p n e→VGraph p n f→e=f
abbrev PowerAddLaw := ∀ p n x:Nat,Pow p n x→∀ m y:Nat,Pow p m y→Pow p (n+m) (x*y)
abbrev CP (a b:Nat) := ∀ d:Nat,nDvd d a→nDvd d b→d=1
abbrev CrossLaw := ∀ a b c d:Nat,CP a b→CP c d→a*d=c*b→nPair (a=c) (b=d)
abbrev Bundle := nPair ValMulLaw (nPair UniqueLaw (nPair Total (nPair PowerAddLaw CrossLaw)))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing product PA export"
  let ty := mkConst `Peanlib.PadicNormProduct.Bundle
  let expanded ← Lean.Meta.whnf ty
  let .ok true := Kernel.isDefEq env {} raw.type expanded | throwError "norm product PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.PadicNormProduct.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

abbrev cert : Peanlib.RatProductBridge.ProductCert := ProductReplay.arithmetic
abbrev mul (a b:Rat) := Peanlib.RatProductBridge.rmul cert a b
abbrev div (a b:Rat) := Peanlib.RatDivisionBridge.rdiv cert a b

theorem valMul (p a b:Nat) (hp:primeNat p) (ha:a≠0) (hb:b≠0):V p (a*b)=V p a+V p b := by
  apply Decidable.byContradiction;intro bad
  apply laws;intro vm _
  exact bad (vm p a b ((nPrimeIff _).mpr hp) ha hb _ _ _ (valGraph p (a*b)) (valGraph p a) (valGraph p b))
theorem valUnique {p n e f:Nat} (a:VGraph p n e) (b:VGraph p n f) : e=f := by
  apply Decidable.byContradiction;intro bad;apply laws;intro _ rest;apply rest;intro u _;exact bad (u p n e f a b)
theorem powTotal : Total := fun p n no=>laws (fun _ r=>r (fun _ r=>r (fun t _=>t p n no)))
theorem powerAdd (p n m:Nat) : Nat.pow p (n+m)=Nat.pow p n*Nat.pow p m := by
  apply Decidable.byContradiction;intro bad
  apply laws;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro s _
  exact bad (((nPowerIff powTotal p (n+m) _).mp (s p n _ (powGraph p n) m _ (powGraph p m))).symm)
theorem crossNat {a b c d:Nat} (ha:Nat.Coprime a b) (hc:Nat.Coprime c d) (h:a*d=c*b) : a=c∧b=d := by
  apply Decidable.byContradiction;intro bad
  apply laws;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ cross
  apply cross a b c d ((nCoprimeIff _ _).mpr ha) ((nCoprimeIff _ _).mpr hc) h;intro ac bd
  exact bad ⟨ac,bd⟩

theorem ratEqPosCross {a b:Rat} (ha:a.num=Int.ofNat a.num.natAbs) (hb:b.num=Int.ofNat b.num.natAbs) (h:a.num.natAbs*b.den=b.num.natAbs*a.den) : a=b := by
  have e := crossNat a.reduced b.reduced h
  exact ratFields (ha.trans ((congrArg Int.ofNat e.1).trans hb.symm)) e.2

end Peanlib.PadicNormProduct