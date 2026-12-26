import Replay
import RatValSupport
import Mathlib.Data.PNat.Prime
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.PrimePNatExact
open Peanlib.Compare
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev Map (p a:Nat):=nPair (nPrime p) (nPair (nle 1 a) (a=p))
abbrev Embed := ∀ p:Nat,nPrime p→Map p p
abbrev Value := ∀ p a:Nat,Map p a→a=p
abbrev Inj := ∀ p q a b:Nat,Map p a→Map q b→nPair (a=b→p=q) (p=q→a=b)
abbrev Pow (a k x:Nat):=nTrace (fun _ x=>x*a) k x
abbrev Total := ∀ a k:Nat,nEx (Pow a k)
abbrev Pos := ∀ a k x:Nat,nle 1 a→Pow a k x→nle 1 x
abbrev Projection := ∀ a k x y:Nat,nle 1 a→Pow a k x→Pow a k y→x=y
abbrev Bundle := nPair Embed (nPair Value (nPair Inj (nPair Total (nPair Pos Projection))))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.PrimePNatExact.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "prime embedding PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.PrimePNatExact.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

theorem embed : Embed := fun p hp no=>laws (fun v _=>v p hp no)
theorem value : Value := by
  intro p a h;apply Decidable.byContradiction;intro no
  exact laws (fun _ r=>r (fun v _=>no (v p a h)))
theorem inj : Inj := fun p q a b hp hq no=>laws (fun _ r=>r (fun _ s=>s (fun v _=>v p q a b hp hq no)))
theorem total : Total := fun a k no=>laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun v _=>v a k no))))
theorem powPos : Pos := fun a k x ha hx no=>laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun _ u=>u (fun v _=>v a k x ha hx no)))))
theorem project : Projection := by
  intro a k x y ha hx hy;apply Decidable.byContradiction;intro no
  exact laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun _ u=>u (fun _ v=>no (v a k x y ha hx hy))))))

abbrev PrimeSubtype := {p:Nat // Peanlib.MathlibView.prime p}
theorem primeGraph (p:PrimeSubtype):nPrime p.val := (nPrimeIff p.val).mpr ((Peanlib.MathlibView.primeIff p.val).mpr p.property)
theorem ppos (p:PrimeSubtype):0<p.val := by
  apply (nleIff _ _).mp
  intro no
  exact embed p.val (primeGraph p) (fun _ r=>r (fun hp _=>hp no))
def toPNatCF (p:PrimeSubtype):PNat := ⟨p.val,ppos p⟩
theorem graph (p:PrimeSubtype):Map p.val (toPNatCF p).val := embed p.val (primeGraph p)

theorem exactVal : ∀ p:PrimeSubtype,(toPNatCF p).val=p.val := fun p=>value _ _ (graph p)
theorem eqBack (p q:PrimeSubtype) (h:(toPNatCF p).val=(toPNatCF q).val):p.val=q.val := by
  apply Decidable.byContradiction;intro no
  exact inj _ _ _ _ (graph p) (graph q) (fun f _=>no (f h))
theorem eqForward (p q:PrimeSubtype) (h:p.val=q.val):(toPNatCF p).val=(toPNatCF q).val := by
  apply Decidable.byContradiction;intro no
  exact inj _ _ _ _ (graph p) (graph q) (fun _ f=>no (f h))
theorem exactInjective : ∀ {p q:PrimeSubtype},toPNatCF p=toPNatCF q→p=q := by
  intro p q h;exact Subtype.ext (eqBack p q (congrArg Subtype.val h))
theorem exactInj : ∀ p q:PrimeSubtype,toPNatCF p=toPNatCF q↔p=q := by
  intro p q;exact ⟨exactInjective,fun h=>Subtype.ext (eqForward p q (congrArg Subtype.val h))⟩

theorem exactNatInjective : ∀ {p q:PrimeSubtype},p.val=q.val→p=q := by
  intro p q h
  apply Subtype.ext
  apply Decidable.byContradiction;intro no
  exact inj _ _ _ _ (embed p.val (primeGraph p)) (embed q.val (primeGraph q)) (fun f _=>no (f h))
theorem exactNatInj : ∀ p q:PrimeSubtype,p.val=q.val↔p=q := by
  intro p q;constructor
  · exact exactNatInjective
  · intro h;apply Decidable.byContradiction;intro no
    exact inj _ _ _ _ (embed p.val (primeGraph p)) (embed q.val (primeGraph q)) (fun _ f=>no (f (congrArg Subtype.val h)))
theorem powGraph (a n:Nat):Pow a n (Nat.pow a n) := (nPowerIff total _ _ _).mpr rfl
theorem powPositive (a:PNat) (n:Nat):0<Nat.pow a.val n := (nleIff 1 _).mp (powPos a.val n _ ((nleIff 1 _).mpr a.property) (powGraph a.val n))
def powCF (a:PNat) (n:Nat):PNat := ⟨Nat.pow a.val n,powPositive a n⟩
theorem powCFGraph (a:PNat) (n:Nat):Pow a.val n (powCF a n).val := powGraph a.val n
theorem exactPow : ∀ (a:PNat) (n:Nat),(powCF a n).val=Nat.pow a.val n := by
  intro a n;exact project a.val n _ _ ((nleIff 1 _).mpr a.property) (powCFGraph a n) (powGraph a.val n)
#print axioms exactVal
#print axioms exactInjective
#print axioms exactInj
#print axioms exactPow
end Peanlib.PrimePNatExact


