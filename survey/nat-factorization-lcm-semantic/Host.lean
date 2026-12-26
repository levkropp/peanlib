import Replay
import GraphBridge
import Mathlib.Data.Nat.Factorization.Basic
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.FactorFull
open Peanlib.Compare Peanlib.ValuationView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev F (n p e:Nat):=nPair (nPrime p→nVal p n e) ((nPrime p→False)→e=0)
abbrev Pow (a k x:Nat):=nTrace (fun _ x=>x*a) k x
abbrev Total := ∀ a k:Nat,nEx (Pow a k)
abbrev G (a b g:Nat) := nPair (nDvd g a) (nPair (nDvd g b) (∀d,nDvd d a→nDvd d b→nDvd d g))
abbrev L (a b l:Nat) := nPair (nDvd a l) (nPair (nDvd b l) (∀d,nDvd a d→nDvd b d→nDvd l d))
abbrev Min (e f z:Nat) := nPair (nle e f→z=e) (nle f e→z=f)
abbrev Max (e f z:Nat) := nPair (nle e f→z=f) (nle f e→z=e)
abbrev Sub (e f z:Nat) := nPair (nle f e→f+z=e) (nle e f→z=0)
abbrev Q (n m q:Nat) := nPair (m=0→q=0) (nle 1 m→nEx fun r=>nPair (nle r.succ m) (m*q+r=n))
abbrev CodedGcd := ∀ a b g p e f z:Nat,a≠0→b≠0→G a b g→F a p e→F b p f→F g p z→Min e f z
abbrev CodedLcm := ∀ a b l p e f z:Nat,a≠0→b≠0→L a b l→F a p e→F b p f→F l p z→Max e f z
abbrev CodedDiv := ∀ n d q p e f z:Nat,nDvd d n→Q n d q→F n p e→F d p f→F q p z→Sub e f z
abbrev RawGcd := ∀ {a b:Nat},a≠0→b≠0→(Nat.gcd a b).factorization=a.factorization⊓b.factorization
abbrev RawLcm := ∀ {a b:Nat},a≠0→b≠0→(Nat.lcm a b).factorization=a.factorization⊔b.factorization
abbrev RawDiv := ∀ {d n:Nat},d∣n→(n/d).factorization=n.factorization-d.factorization
abbrev Bundle := nPair Total (nPair CodedGcd (nPair CodedLcm CodedDiv))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.FactorFull.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "full factorization PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.FactorFull.certified,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem total : Total := fun a k no=>certified (fun v _=>v a k no)
theorem codedGcd : CodedGcd := fun a b g p e f z ha hb hg he hf hz no=>certified (fun _ r=>r (fun v _=>v a b g p e f z ha hb hg he hf hz no))
theorem codedLcm : CodedLcm := fun a b l p e f z ha hb hl he hf hz no=>certified (fun _ r=>r (fun _ t=>t (fun v _=>v a b l p e f z ha hb hl he hf hz no)))
theorem codedDiv : CodedDiv := fun n d q p e f z hd hq he hf hz no=>certified (fun _ r=>r (fun _ t=>t (fun _ v=>v n d q p e f z hd hq he hf hz no)))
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


theorem minIff (e f z:Nat):Min e f z↔z=min e f := by
  constructor
  · intro h
    by_cases hle:e≤f
    · rw [min_eq_left hle];exact (pairIff.mp h).1 ((nleIff _ _).mpr hle)
    · have hge:=Nat.le_of_not_ge hle
      rw [min_eq_right hge];exact (pairIff.mp h).2 ((nleIff _ _).mpr hge)
  · intro h no;apply no
    · intro hle;exact h.trans (min_eq_left ((nleIff _ _).mp hle))
    · intro hge;exact h.trans (min_eq_right ((nleIff _ _).mp hge))
theorem maxIff (e f z:Nat):Max e f z↔z=max e f := by
  constructor
  · intro h
    by_cases hle:e≤f
    · rw [max_eq_right hle];exact (pairIff.mp h).1 ((nleIff _ _).mpr hle)
    · have hge:=Nat.le_of_not_ge hle
      rw [max_eq_left hge];exact (pairIff.mp h).2 ((nleIff _ _).mpr hge)
  · intro h no;apply no
    · intro hle;exact h.trans (max_eq_right ((nleIff _ _).mp hle))
    · intro hge;exact h.trans (max_eq_left ((nleIff _ _).mp hge))
theorem subIff (e f z:Nat):Sub e f z↔z=e-f := by
  constructor
  · intro h
    by_cases hle:f≤e
    · exact readSub ((pairIff.mp h).1 ((nleIff _ _).mpr hle))
    · have hge:=Nat.le_of_not_ge hle
      exact ((pairIff.mp h).2 ((nleIff _ _).mpr hge)).trans (Nat.sub_eq_zero_of_le hge).symm
  · intro h no;apply no
    · intro hle;rw [h];exact addSub ((nleIff _ _).mp hle)
    · intro hge;exact h.trans (Nat.sub_eq_zero_of_le ((nleIff _ _).mp hge))
theorem quotIff (n m q:Nat):Q n m q↔q=n/m := by
  classical
  constructor
  · intro h
    by_cases hm:m=0
    · exact ((pairIff.mp h).1 hm).trans (by rw [hm,Nat.div_zero])
    · by_contra ne
      apply (pairIff.mp h).2 ((nltIff _ _).mpr (Nat.pos_of_ne_zero hm))
      intro r hr;apply hr;intro rl eqv
      apply ne
      have e : m*q+r=m*(n/m)+n%m := eqv.trans ((Nat.mod_add_div n m).symm.trans (Nat.add_comm _ _))
      exact (splitUnique ((nltIff _ _).mp rl) (Nat.mod_lt _ (Nat.pos_of_ne_zero hm)) e).1
  · intro h no;apply no
    · intro hm;rw [h,hm,Nat.div_zero]
    · intro hp deny;apply deny (n%m);intro bad;apply bad ((nltIff _ _).mpr (Nat.mod_lt _ ((nltIff _ _).mp hp)))
      rw [h,Nat.add_comm];exact Nat.mod_add_div n m
theorem rawGcdToCoded (h:RawGcd):CodedGcd := by
  intro a b g p e f z ha hb hg he hf hz
  apply (minIff _ _ _).mpr
  rw [(nGcdIff _ _ _).mp hg] at hz
  rw [(factorValue _ _ _).mp hz,(factorValue _ _ _).mp he,(factorValue _ _ _).mp hf]
  have eqv:=congrArg (fun s:Nat→₀Nat=>s p) (h ha hb)
  rw [Finsupp.inf_apply] at eqv
  exact eqv
theorem codedGcdToRaw (h:CodedGcd):RawGcd := by
  intro a b ha hb
  apply Finsupp.ext;intro p
  rw [Finsupp.inf_apply]
  exact (minIff _ _ _).mp (h a b (Nat.gcd a b) p _ _ _ ha hb ((nGcdIff _ _ _).mpr rfl) (graphValue _ _) (graphValue _ _) (graphValue _ _))
theorem rawLcmToCoded (h:RawLcm):CodedLcm := by
  intro a b l p e f z ha hb hl he hf hz
  apply (maxIff _ _ _).mpr
  rw [(nLcmIff _ _ _).mp hl] at hz
  rw [(factorValue _ _ _).mp hz,(factorValue _ _ _).mp he,(factorValue _ _ _).mp hf]
  have eqv:=congrArg (fun s:Nat→₀Nat=>s p) (h ha hb)
  rw [Finsupp.sup_apply] at eqv
  exact eqv
theorem codedLcmToRaw (h:CodedLcm):RawLcm := by
  intro a b ha hb
  apply Finsupp.ext;intro p
  rw [Finsupp.sup_apply]
  exact (maxIff _ _ _).mp (h a b (Nat.lcm a b) p _ _ _ ha hb ((nLcmIff _ _ _).mpr rfl) (graphValue _ _) (graphValue _ _) (graphValue _ _))
theorem rawDivToCoded (h:RawDiv):CodedDiv := by
  intro n d q p e f z hd hq he hf hz
  apply (subIff _ _ _).mpr
  rw [(quotIff _ _ _).mp hq] at hz
  rw [(factorValue _ _ _).mp hz,(factorValue _ _ _).mp he,(factorValue _ _ _).mp hf]
  have eqv:=congrArg (fun s:Nat→₀Nat=>s p) (h ((nDvdIff _ _).mp hd))
  rw [Finsupp.tsub_apply] at eqv
  exact eqv
theorem codedDivToRaw (h:CodedDiv):RawDiv := by
  intro d n hd
  apply Finsupp.ext;intro p
  rw [Finsupp.tsub_apply]
  exact (subIff _ _ _).mp (h n d (n/d) p _ _ _ ((nDvdIff _ _).mpr hd) ((quotIff _ _ _).mpr rfl) (graphValue _ _) (graphValue _ _) (graphValue _ _))
theorem semanticGcd : RawGcd↔CodedGcd := ⟨rawGcdToCoded,codedGcdToRaw⟩
theorem semanticLcm : RawLcm↔CodedLcm := ⟨rawLcmToCoded,codedLcmToRaw⟩
theorem semanticDiv : RawDiv↔CodedDiv := ⟨rawDivToCoded,codedDivToRaw⟩
#print axioms certified
#print axioms total
#print axioms codedGcd
#print axioms codedLcm
#print axioms codedDiv
#print axioms rawGcdToCoded
#print axioms codedGcdToRaw
#print axioms rawLcmToCoded
#print axioms codedLcmToRaw
#print axioms rawDivToCoded
#print axioms codedDivToRaw
#print axioms semanticGcd
#print axioms semanticLcm
#print axioms semanticDiv
end Peanlib.FactorFull
