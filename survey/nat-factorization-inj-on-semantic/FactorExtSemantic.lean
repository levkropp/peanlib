import Replay
import GraphBridge
import Mathlib.Data.Nat.Factorization.Basic
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.FactorExtSemantic
open Peanlib.Compare
open Peanlib.ValuationView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev F (n p e:Nat):=nPair (nPrime p→nVal p n e) ((nPrime p→False)→e=0)
abbrev Pow (a k x:Nat):=nTrace (fun _ x=>x*a) k x
abbrev Total := ∀ a k:Nat,nEx (Pow a k)
abbrev Zero := ∀ p e:Nat,F 0 p e→e=0
abbrev One := ∀ p e:Nat,F 1 p e→e=0
abbrev Mul := ∀ p a b:Nat,a≠0→b≠0→∀ z e f:Nat,F (a*b) p z→F a p e→F b p f→z=e+f
abbrev Power := ∀ n p e:Nat,F n p e→∀ k x f:Nat,Pow n k x→F x p f→f=k*e
abbrev FacEq (a b:Nat):=∀ p e f:Nat,F a p e→F b p f→e=f
abbrev Injective := ∀ a b:Nat,a≠0→b≠0→FacEq a b→a=b
abbrev IsEmpty (n:Nat):=∀ p e:Nat,F n p e→e=0
abbrev Empty := ∀ n:Nat,nPair (IsEmpty n→((n=0→False)→n=1)) (((n=0→False)→n=1)→IsEmpty n)
abbrev S (n p:Nat):=nPair (nPrime p) (nPair (nDvd p n) (n≠0))
abbrev Support := ∀ n p e:Nat,F n p e→nPair (e≠0→S n p) (S n p→e≠0)
abbrev Bundle := nPair Total (nPair Zero (nPair One (nPair Mul (nPair Power (nPair Injective (nPair Empty Support))))))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.FactorExtSemantic.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "factor ext PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.FactorExtSemantic.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

theorem total : Total := fun a k no=>laws (fun v _=>v a k no)
theorem codedZero : Zero := fun p e h=>Nat.decEq e 0 |> fun d=>@Decidable.byContradiction (e=0) d (fun no=>laws (fun _ r=>r (fun v _=>no (v p e h))))
theorem codedOne : One := fun p e h=>Nat.decEq e 0 |> fun d=>@Decidable.byContradiction (e=0) d (fun no=>laws (fun _ r=>r (fun _ s=>s (fun v _=>no (v p e h)))))
theorem codedMul : Mul := by
  intro p a b ha hb z e f hz he hf
  apply Decidable.byContradiction;intro no
  exact laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun v _=>no (v p a b ha hb z e f hz he hf)))))
theorem codedPower : Power := by
  intro n p e he k x f hx hf
  apply Decidable.byContradiction;intro no
  exact laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun _ u=>u (fun v _=>no (v n p e he k x f hx hf))))))
theorem codedInjective : Injective := by
  intro a b ha hb he
  apply Decidable.byContradiction;intro no
  exact laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun _ u=>u (fun _ w=>w (fun v _=>no (v a b ha hb he)))))))
theorem codedEmpty : Empty := fun n no=>laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun _ u=>u (fun _ w=>w (fun _ x=>x (fun v _=>v n no)))))))
theorem codedSupport : Support := fun n p e h no=>laws (fun _ r=>r (fun _ s=>s (fun _ t=>t (fun _ u=>u (fun _ w=>w (fun _ x=>x (fun _ v=>v n p e h no)))))))

theorem pairIff {a b:Prop}:nPair a b↔a∧b := by
  constructor
  · intro h;exact ⟨Classical.byContradiction (fun no=>h (fun x _=>no x)),Classical.byContradiction (fun no=>h (fun _ x=>no x))⟩
  · intro h no;exact no h.1 h.2

theorem orIff {a b:Prop}:((a→False)→b)↔a∨b := by
  constructor
  · intro h;by_cases ha:a;exact .inl ha;exact .inr (h ha)
  · intro h no;exact h.elim (fun r=>False.elim (no r)) id

theorem primeIff (p:Nat):nPrime p↔Nat.Prime p := by
  constructor
  · intro h;have hh:=pairIff.mp h
    exact Nat.prime_def.mpr ⟨(nleIff _ _).mp hh.1,fun d hd=>orIff.mp (hh.2 d ((nDvdIff _ _).mpr hd))⟩
  · intro h no;have hh:=Nat.prime_def.mp h
    exact no ((nleIff _ _).mpr hh.1) (fun d hd=>orIff.mpr (hh.2 d ((nDvdIff _ _).mp hd)))

theorem nativeValEq (p n:Nat):Peanlib.ValuationView.padicValNat p n=_root_.padicValNat p n := by with_unfolding_all rfl

theorem factorValue (n p e:Nat):F n p e↔e=Nat.factorization n p := by
  by_cases h:Nat.Prime p
  · rw [Nat.factorization_def _ h,←nativeValEq]
    constructor
    · intro he;exact (nValIff total p n e).mp ((pairIff.mp he).1 ((primeIff p).mpr h))
    · intro he no;exact no (fun _=>(nValIff total p n e).mpr he) (fun hn=>False.elim (hn ((primeIff p).mpr h)))
  · rw [Nat.factorization_eq_zero_of_not_prime _ h]
    constructor
    · intro he;exact (pairIff.mp he).2 (fun hp=>h ((primeIff p).mp hp))
    · intro he no;exact no (fun hp=>False.elim (h ((primeIff p).mp hp))) (fun _=>he)

theorem graphValue (n p:Nat):F n p (Nat.factorization n p) := (factorValue _ _ _).mpr rfl

theorem supportIff (n p:Nat):S n p↔p∈n.primeFactors := by
  constructor
  · intro h;have hh:=pairIff.mp h;have hj:=pairIff.mp hh.2
    exact Nat.mem_primeFactors.mpr ⟨(primeIff p).mp hh.1,(nDvdIff p n).mp hj.1,hj.2⟩
  · intro h no;have hh:=Nat.mem_primeFactors.mp h
    exact no ((primeIff p).mpr hh.1) (fun k=>k ((nDvdIff p n).mpr hh.2.1) hh.2.2)

abbrev RawZero := Nat.factorization 0=0
abbrev RawOne := Nat.factorization 1=0
abbrev RawMul := ∀ {a b:Nat},a≠0→b≠0→(a*b).factorization=a.factorization+b.factorization
abbrev RawPower := ∀ (n k:Nat),(n^k).factorization=k•n.factorization
abbrev RawInjective := ∀ {a b:Nat},a≠0→b≠0→a.factorization=b.factorization→a=b
abbrev RawInjOn := Set.InjOn Nat.factorization {x:Nat|x≠0}
abbrev RawEmpty := ∀ n:Nat,n.factorization=0↔n=0∨n=1
abbrev RawSupport := ∀ n:Nat,n.factorization.support=n.primeFactors

theorem rawZeroToCoded (h:RawZero):Zero := by
  intro p e he;have z:=congrArg (fun f:Nat→₀Nat=>f p) h
  exact (factorValue 0 p e).mp he |>.trans (z.trans Finsupp.zero_apply)
theorem codedZeroToRaw (h:Zero):RawZero := by
  ext p;rw [Finsupp.zero_apply];exact h p _ (graphValue 0 p)
theorem semanticZero : RawZero↔Zero := ⟨rawZeroToCoded,codedZeroToRaw⟩
theorem rawOneToCoded (h:RawOne):One := by
  intro p e he;have z:=congrArg (fun f:Nat→₀Nat=>f p) h
  exact (factorValue 1 p e).mp he |>.trans (z.trans Finsupp.zero_apply)
theorem codedOneToRaw (h:One):RawOne := by
  ext p;rw [Finsupp.zero_apply];exact h p _ (graphValue 1 p)
theorem semanticOne : RawOne↔One := ⟨rawOneToCoded,codedOneToRaw⟩

theorem rawMulToCoded (h:RawMul):Mul := by
  intro p a b ha hb z e f hz he hf
  have ep: (a*b).factorization p=a.factorization p+b.factorization p := (congrArg (fun t:Nat→₀Nat=>t p) (h ha hb)).trans (Finsupp.add_apply _ _ _)
  rw [(factorValue _ _ _).mp hz,(factorValue _ _ _).mp he,(factorValue _ _ _).mp hf];exact ep
theorem codedMulToRaw (h:Mul):RawMul := by
  intro a b ha hb;ext p;rw [Finsupp.add_apply]
  exact h p a b ha hb _ _ _ (graphValue _ _) (graphValue _ _) (graphValue _ _)
theorem semanticMul : RawMul↔Mul := ⟨rawMulToCoded,codedMulToRaw⟩

theorem rawPowerToCoded (h:RawPower):Power := by
  intro n p e he k x f hx hf
  have q:Nat.pow n k=x := (nPowerIff total n k x).mp hx |>.symm
  have hp: (n^k).factorization p=k*n.factorization p := (congrArg (fun t:Nat→₀Nat=>t p) (h n k)).trans ((Finsupp.smul_apply _ _ _).trans (nsmul_eq_mul _ _))
  exact ((factorValue _ _ _).mp hf).trans ((congrArg (fun t=>Nat.factorization t p) q.symm).trans (hp.trans (congrArg (k*·) ((factorValue _ _ _).mp he).symm)))
theorem codedPowerToRaw (h:Power):RawPower := by
  intro n k;ext p;rw [Finsupp.smul_apply,nsmul_eq_mul]
  exact h n p _ (graphValue _ _) k _ _ ((nPowerIff total n k _).mpr rfl) (graphValue _ _)
theorem semanticPower : RawPower↔Power := ⟨rawPowerToCoded,codedPowerToRaw⟩

theorem eqFacade {a b:Nat}:a.factorization=b.factorization↔FacEq a b := by
  constructor
  · intro h p e f he hf
    exact ((factorValue _ _ _).mp he).trans ((congrArg (fun t:Nat→₀Nat=>t p) h).trans ((factorValue _ _ _).mp hf).symm)
  · intro h;ext p;exact h p _ _ (graphValue _ _) (graphValue _ _)
theorem rawInjectiveToCoded (h:RawInjective):Injective := fun _ _ ha hb he=>h ha hb (eqFacade.mpr he)
theorem codedInjectiveToRaw (h:Injective):RawInjective := fun {_ _} ha hb he=>h _ _ ha hb (eqFacade.mp he)
theorem semanticInjective : RawInjective↔Injective := ⟨rawInjectiveToCoded,codedInjectiveToRaw⟩
theorem rawInjOnToCoded (h:RawInjOn):Injective := fun _ _ ha hb he=>h ha hb (eqFacade.mpr he)
theorem codedInjOnToRaw (h:Injective):RawInjOn := by intro a ha b hb he;exact h a b ha hb (eqFacade.mp he)
theorem semanticInjOn : RawInjOn↔Injective := ⟨rawInjOnToCoded,codedInjOnToRaw⟩

theorem zeroFacade (n:Nat):n.factorization=0↔IsEmpty n := by
  constructor
  · intro h p e he;exact ((factorValue _ _ _).mp he).trans ((congrArg (fun t:Nat→₀Nat=>t p) h).trans Finsupp.zero_apply)
  · intro h;ext p;rw [Finsupp.zero_apply];exact h p _ (graphValue _ _)
theorem rawEmptyToCoded (h:RawEmpty):Empty := fun n no=>no (fun e=>orIff.mpr ((h n).mp ((zeroFacade n).mpr e))) (fun e=>(zeroFacade n).mp ((h n).mpr (orIff.mp e)))
theorem codedEmptyToRaw (h:Empty):RawEmpty := by
  intro n;have hh:=pairIff.mp (h n)
  exact ⟨fun e=>orIff.mp (hh.1 ((zeroFacade n).mp e)),fun e=>(zeroFacade n).mpr (hh.2 (orIff.mpr e))⟩
theorem semanticEmpty : RawEmpty↔Empty := ⟨rawEmptyToCoded,codedEmptyToRaw⟩

theorem rawSupportToCoded (h:RawSupport):Support := by
  intro n p e he no
  have v: e=Nat.factorization n p := (factorValue _ _ _).mp he
  apply no
  · intro hn;exact (supportIff _ _).mpr ((h n) ▸ Finsupp.mem_support_iff.mpr (v ▸ hn))
  · intro hs;exact v.symm ▸ Finsupp.mem_support_iff.mp ((h n).symm ▸ (supportIff _ _).mp hs)
theorem codedSupportToRaw (h:Support):RawSupport := by
  intro n;ext p;have hh:=pairIff.mp (h n p _ (graphValue _ _))
  exact ⟨fun e=>(supportIff _ _).mp (hh.1 (Finsupp.mem_support_iff.mp e)),fun e=>Finsupp.mem_support_iff.mpr (hh.2 ((supportIff _ _).mpr e))⟩
theorem semanticSupport : RawSupport↔Support := ⟨rawSupportToCoded,codedSupportToRaw⟩
end Peanlib.FactorExtSemantic


