import Replay
import GraphBridge
import Mathlib.Data.Nat.Factorization.Basic
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.FactorErase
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
abbrev Erase (p r a c:Nat) := nPair (r=p→c=0) (r≠p→c=a)
abbrev CodedErase := ∀ n p r e x y a c:Nat,F n p e→Pow p e x→Q n x y→F n r a→F y r c→Erase p r a c
abbrev RawErase := ∀ n p:Nat,(n/p^(n.factorization p)).factorization=n.factorization.erase p
abbrev Bundle := nPair Total CodedErase
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty:=mkConst `Peanlib.FactorErase.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "full factorization PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.FactorErase.certified,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem total : Total := fun a k no=>certified (fun v _=>v a k no)
theorem codedErase : CodedErase := fun n p r e x y a c he hx hy ha hc no=>certified (fun _ v=>v n p r e x y a c he hx hy ha hc no)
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
theorem eraseIff (p r a c:Nat):Erase p r a c↔c=(if r=p then 0 else a) := by
  constructor
  · intro h
    by_cases hr:r=p
    · rw [if_pos hr];exact (pairIff.mp h).1 hr
    · rw [if_neg hr];exact (pairIff.mp h).2 hr
  · intro h no;apply no
    · intro hr;rw [h,if_pos hr]
    · intro hr;rw [h,if_neg hr]
theorem rawEraseToCoded (h:RawErase):CodedErase := by
  intro n p r e x y a c he hx hy ha hc
  apply (eraseIff _ _ _ _).mpr
  have ee := (factorValue _ _ _).mp he
  have xe := (nPowerIff total p e x).mp hx
  have ye := (quotIff _ _ _).mp hy
  rw [ye,xe,ee] at hc
  rw [(factorValue _ _ _).mp hc,(factorValue _ _ _).mp ha]
  have eqv := congrArg (fun s:Nat→₀Nat=>s r) (h n p)
  rw [Finsupp.erase_apply] at eqv
  exact eqv
theorem codedEraseToRaw (h:CodedErase):RawErase := by
  intro n p
  apply Finsupp.ext;intro r
  rw [Finsupp.erase_apply]
  exact (eraseIff _ _ _ _).mp (h n p r (n.factorization p) (p^(n.factorization p)) (n/p^(n.factorization p)) _ _
    (graphValue _ _) ((nPowerIff total _ _ _).mpr rfl) ((quotIff _ _ _).mpr rfl) (graphValue _ _) (graphValue _ _))
theorem semanticErase : RawErase↔CodedErase := ⟨rawEraseToCoded,codedEraseToRaw⟩
#print axioms certified
#print axioms total
#print axioms codedErase
#print axioms rawEraseToCoded
#print axioms codedEraseToRaw
#print axioms semanticErase
end Peanlib.FactorErase