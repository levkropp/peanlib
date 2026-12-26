import Replay
import GraphBridge
import Mathlib.Data.Nat.Factorization.PrimePow
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.FactorSingle
open Peanlib.Compare Peanlib.ValuationView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev F (n p e:Nat):=nPair (nPrime p→nVal p n e) ((nPrime p→False)→e=0)
abbrev Pow (a k x:Nat):=nTrace (fun _ x=>x*a) k x
abbrev Total := ∀ a k:Nat,nEx (Pow a k)
abbrev CoprimeCode (a b:Nat) := ∀ d,nDvd d a→nDvd d b→d=1
abbrev Spike (p k r e:Nat) := nPair (r=p→e=k) (r≠p→e=0)
abbrev Single (n p k:Nat) := ∀ r e,F n r e→Spike p k r e
abbrev PP (n:Nat) := nEx fun p=>nEx fun k=>nPair (nPrime p) (nPair (nle 1 k) (Pow p k n))
abbrev SP (n:Nat) := nEx fun p=>nEx fun k=>nPair (nle 1 k) (Single n p k)
abbrev CodedCoprime := ∀ p a b:Nat,CoprimeCode a b→∀ z e f,F (a*b) p z→F a p e→F b p f→z=e+f
abbrev CodedPrime := ∀ p:Nat,nPrime p→Single p p 1
abbrev CodedPrimePow := ∀ p k y:Nat,nPrime p→Pow p k y→Single y p k
abbrev CodedEqPow := ∀ n p k y:Nat,n≠0→Single n p k→Pow p k y→n=y
abbrev CodedPP := ∀n,nPair (PP n→SP n) (SP n→PP n)
abbrev RawCoprime := ∀ {a b:Nat},Nat.Coprime a b→(a*b).factorization=a.factorization+b.factorization
abbrev RawPrime := ∀ {p:Nat},Nat.Prime p→p.factorization=Finsupp.single p 1
abbrev RawPrimePow := ∀ {p k:Nat},Nat.Prime p→(p^k).factorization=Finsupp.single p k
abbrev RawEqPow := ∀ {n p k:Nat},n≠0→n.factorization=Finsupp.single p k→n=p^k
abbrev RawPP := ∀ {n:Nat},IsPrimePow n↔∃ p k:Nat,0<k∧n.factorization=Finsupp.single p k
abbrev Bundle := nPair Total (nPair CodedCoprime (nPair CodedPrime (nPair CodedPrimePow (nPair CodedEqPow CodedPP))))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.FactorSingle.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "full factorization PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.FactorSingle.certified,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem total : Total := fun a k no=>certified (fun v _=>v a k no)
theorem codedCoprime : CodedCoprime := by
  intro p a b hc z e f hz he hf
  apply Decidable.byContradiction;intro no
  exact certified (fun _ r=>r (fun v _=>no (v p a b hc z e f hz he hf)))
theorem codedPrime : CodedPrime := fun p hp r e he no=>certified (fun _ r'=>r' (fun _ t=>t (fun v _=>v p hp r e he no)))
theorem codedPrimePow : CodedPrimePow := fun p k y hp hy r e he no=>certified (fun _ r'=>r' (fun _ t=>t (fun _ u=>u (fun v _=>v p k y hp hy r e he no))))
theorem codedEqPow : CodedEqPow := by
  intro n p k y hn hs hy
  apply Decidable.byContradiction;intro no
  exact certified (fun _ r=>r (fun _ t=>t (fun _ u=>u (fun _ w=>w (fun v _=>no (v n p k y hn hs hy))))))
theorem codedPP : CodedPP := fun n no=>certified (fun _ r=>r (fun _ t=>t (fun _ u=>u (fun _ w=>w (fun _ v=>v n no)))))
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


theorem singleIff (n p k:Nat):Single n p k↔n.factorization=Finsupp.single p k := by
  classical
  constructor
  · intro h;apply Finsupp.ext;intro r
    rw [Finsupp.single_apply]
    by_cases hr:r=p
    · rw [if_pos hr.symm]
      exact (pairIff.mp (h r _ (graphValue n r))).1 hr
    · rw [if_neg (fun e=>hr e.symm)]
      exact (pairIff.mp (h r _ (graphValue n r))).2 hr
  · intro h r e he no
    have eqv:=congrArg (fun f:Nat→₀Nat=>f r) h
    rw [Finsupp.single_apply] at eqv
    apply no
    · intro hr
      rw [(factorValue _ _ _).mp he,eqv,if_pos hr.symm]
    · intro hr
      rw [(factorValue _ _ _).mp he,eqv,if_neg (fun e=>hr e.symm)]
theorem rawCoprimeToCoded (h:RawCoprime):CodedCoprime := by
  intro p a b hc z e f hz he hf
  rw [(factorValue _ _ _).mp hz,(factorValue _ _ _).mp he,(factorValue _ _ _).mp hf]
  have eqv:=congrArg (fun t:Nat→₀Nat=>t p) (h ((nCoprimeIff _ _).mp hc))
  rw [Finsupp.add_apply] at eqv
  exact eqv
theorem codedCoprimeToRaw (h:CodedCoprime):RawCoprime := by
  intro a b hc;apply Finsupp.ext;intro p;rw [Finsupp.add_apply]
  exact h p a b ((nCoprimeIff _ _).mpr hc) _ _ _ (graphValue _ _) (graphValue _ _) (graphValue _ _)
theorem rawPrimeToCoded (h:RawPrime):CodedPrime := fun p hp=>(singleIff _ _ _).mpr (h ((primeIff _).mp hp))
theorem codedPrimeToRaw (h:CodedPrime):RawPrime := fun hp=>(singleIff _ _ _).mp (h _ ((primeIff _).mpr hp))
theorem rawPrimePowToCoded (h:RawPrimePow):CodedPrimePow := by
  intro p k y hp hy
  rw [(nPowerIff total _ _ _).mp hy]
  exact (singleIff _ _ _).mpr (h ((primeIff _).mp hp))
theorem codedPrimePowToRaw (h:CodedPrimePow):RawPrimePow :=
  fun hp=>(singleIff _ _ _).mp (h _ _ _ ((primeIff _).mpr hp) ((nPowerIff total _ _ _).mpr rfl))
theorem rawEqPowToCoded (h:RawEqPow):CodedEqPow := by
  intro n p k y hn hs hy
  exact (h hn ((singleIff _ _ _).mp hs)).trans ((nPowerIff total _ _ _).mp hy).symm
theorem codedEqPowToRaw (h:CodedEqPow):RawEqPow := fun hn hs=>h _ _ _ _ hn ((singleIff _ _ _).mpr hs) ((nPowerIff total _ _ _).mpr rfl)
theorem ppToCoded (n:Nat) (h:IsPrimePow n):PP n := by
  obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff _).mp h
  intro no;apply no p;intro no';apply no' k;intro bad;apply bad ((primeIff _).mpr hp)
  intro bad';exact bad' ((nltIff _ _).mpr hk) ((nPowerIff total _ _ _).mpr he.symm)
theorem codedToPp (n:Nat) (h:PP n):IsPrimePow n := by
  classical
  by_contra no
  apply h;intro p hp;apply hp;intro k hk;apply hk;intro prime tail;apply tail;intro pos pow
  exact no ((isPrimePow_nat_iff _).mpr ⟨p,k,(primeIff _).mp prime,(nltIff _ _).mp pos,((nPowerIff total _ _ _).mp pow).symm⟩)
theorem spToCoded (n:Nat) (h:∃p k:Nat,0<k∧n.factorization=Finsupp.single p k):SP n := by
  obtain ⟨p,k,hk,hs⟩:=h
  intro no;apply no p;intro no';apply no' k;intro bad
  exact bad ((nltIff _ _).mpr hk) ((singleIff _ _ _).mpr hs)
theorem codedToSp (n:Nat) (h:SP n):∃p k:Nat,0<k∧n.factorization=Finsupp.single p k := by
  classical
  by_contra no
  apply h;intro p hp;apply hp;intro k hk;apply hk;intro pos hs
  exact no ⟨p,k,(nltIff _ _).mp pos,(singleIff _ _ _).mp hs⟩
theorem rawPPToCoded (h:RawPP):CodedPP := fun n no=>no
  (fun p=>spToCoded n (h.mp (codedToPp n p)))
  (fun p=>ppToCoded n (h.mpr (codedToSp n p)))
theorem codedPPToRaw (h:CodedPP):RawPP := fun {n}=>⟨fun p=>codedToSp n ((pairIff.mp (h n)).1 (ppToCoded n p)),fun p=>codedToPp n ((pairIff.mp (h n)).2 (spToCoded n p))⟩
theorem semanticCoprime : RawCoprime↔CodedCoprime:=⟨rawCoprimeToCoded,codedCoprimeToRaw⟩
theorem semanticPrime : RawPrime↔CodedPrime:=⟨rawPrimeToCoded,codedPrimeToRaw⟩
theorem semanticPrimePow : RawPrimePow↔CodedPrimePow:=⟨rawPrimePowToCoded,codedPrimePowToRaw⟩
theorem semanticEqPow : RawEqPow↔CodedEqPow:=⟨rawEqPowToCoded,codedEqPowToRaw⟩
theorem semanticPP : RawPP↔CodedPP:=⟨rawPPToCoded,codedPPToRaw⟩
#print axioms certified
#print axioms total
#print axioms codedCoprime
#print axioms codedPrime
#print axioms codedPrimePow
#print axioms codedEqPow
#print axioms codedPP
#print axioms rawCoprimeToCoded
#print axioms codedCoprimeToRaw
#print axioms rawPrimeToCoded
#print axioms codedPrimeToRaw
#print axioms rawPrimePowToCoded
#print axioms codedPrimePowToRaw
#print axioms rawEqPowToCoded
#print axioms codedEqPowToRaw
#print axioms rawPPToCoded
#print axioms codedPPToRaw
#print axioms semanticCoprime
#print axioms semanticPrime
#print axioms semanticPrimePow
#print axioms semanticEqPow
#print axioms semanticPP
end Peanlib.FactorSingle