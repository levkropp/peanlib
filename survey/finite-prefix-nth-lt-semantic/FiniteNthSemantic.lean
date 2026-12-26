import Replay
import FiniteNthNative
import Lean.Elab.Command
namespace Peanlib.FiniteNthSemantic
open Peanlib.Compare Peanlib.FiniteNthNative
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.FiniteNthNative.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "finite prefix PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.FiniteNthSemantic.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

abbrev RawCount := ∀ {P : Nat → Prop} [DecidablePred P] {n : Nat}, P n → Nat.nth P (Nat.count P n)=n
abbrev RawLt := ∀ {P : Nat → Prop} [DecidablePred P] {n k : Nat}, k<Nat.count P n → Nat.nth P k<n
abbrev RawAll := ∀ {P : Nat → Prop} {n : Nat}, (∀ i≤n,P i) → Nat.nth P n=n

theorem countAgree {P Q : Nat→Prop} [DecidablePred P] [DecidablePred Q] (n : Nat)
    (agree : ∀ i<n, P i ↔ Q i) : Nat.count P n=Nat.count Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.count_succ,Nat.count_succ,ih (fun i hi=>agree i (Nat.lt_succ_of_lt hi))]
    by_cases hp:P n
    · rw [if_pos hp,if_pos ((agree n (Nat.lt_succ_self _)).mp hp)]
    · rw [if_neg hp,if_neg (fun h=>hp ((agree n (Nat.lt_succ_self _)).mpr h))]

theorem countDecoded {P : Nat→Prop} [DecidablePred P] {a c N m:Nat}
   (agree : ∀ i<N,CodePred a c i↔P i) (hm:m≤N) : Nat.count P m=cleanCount a c m := by
  have h := countAgree (P:=P) (Q:=CodePred a c) m (fun i hi=>(agree i (Nat.lt_of_lt_of_le hi hm)).symm)
  exact h

theorem graphFromRaw {P : Nat→Prop} [DecidablePred P] {a c N n k:Nat}
    (agree : ∀ i<N,CodePred a c i↔P i) (hn:n<N) (hp:P n) (hc:Nat.count P n=k) : Sel a c k n := by
  apply charReverse laws
  intro deny
  exact deny ((hitIff a c n).mpr ((agree n hn).mpr hp))
    ((countIff (total laws) a c n k).mpr (hc.symm.trans (countDecoded agree (Nat.le_of_lt hn))))

theorem rawNthGraph {P : Nat→Prop} [DecidablePred P] {a c N k:Nat}
    (agree : ∀ i<N,CodePred a c i↔P i)
    (hc : ∀ hf : (Set.ofPred P).Finite, k < hf.toFinset.card) (hn:Nat.nth P k<N) : Sel a c k (Nat.nth P k) :=
  graphFromRaw agree hn (Nat.nth_mem k hc) (Nat.count_nth hc)

theorem boundedAgree (a c N:Nat) : ∀ i<N,CodePred a c i↔(i<N ∧ CodePred a c i) := fun _i h=>⟨fun hit=>⟨h,hit⟩,And.right⟩

theorem tableAgree {P : Nat→Prop} [DecidablePred P] {a c N:Nat}
 (tab : Peanlib.FinTableBase.Table a c N (fun i=>if P i then 1 else 0)) : ∀ i<N, CodePred a c i↔P i :=
 fun i hi=>(hitIff a c i).symm.trans (tableHit tab hi)

theorem rawCountToCoded (raw : RawCount) : Own := by
  intro a c n k hit b
  let Q := fun i : Nat => i<n+1 ∧ CodePred a c i
  have agree : ∀ i<n+1,CodePred a c i↔Q i := boundedAgree a c _
  have hp : Q n := ⟨Nat.lt_succ_self n,(hitIff a c n).mp hit⟩
  have eq : Nat.count Q n=k := (countDecoded agree (Nat.le_succ _)).trans ((countIff (total laws) a c n k).mp b).symm
  have nthEq : Nat.nth Q k=n := by rw [←eq]; exact raw hp
  have hc : ∀ hf : (Set.ofPred Q).Finite, k<hf.toFinset.card := fun hf=>eq ▸ Nat.count_lt_card hf hp
  have sel := rawNthGraph agree hc (show Nat.nth Q k<n+1 from nthEq.symm ▸ Nat.lt_succ_self n)
  exact Eq.mp (congrArg (Sel a c k) nthEq) sel

theorem rawLtToCoded (raw : RawLt) : Lt := by
  intro a c n k x b less
  let Q := fun i : Nat => i<n ∧ CodePred a c i
  have agree : ∀ i<n,CodePred a c i↔Q i := boundedAgree a c _
  have eq : Nat.count Q n=x := (countDecoded agree (Nat.le_refl _)).trans ((countIff (total laws) a c n x).mp b).symm
  have hk : k<Nat.count Q n := eq.symm ▸ (nltIff k x).mp less
  have hn : Nat.nth Q k<n := raw hk
  have hc : ∀ hf : (Set.ofPred Q).Finite,k<hf.toFinset.card := fun hf=>Nat.lt_of_lt_of_le hk (Nat.count_le_card hf n)
  exact fun reject=>reject (Nat.nth Q k) (fun den=>den ((nltIff _ _).mpr hn) (rawNthGraph agree hc hn))

theorem rawAllToCoded (raw : RawAll) : All := by
  intro a c n h
  let Q := fun i : Nat => i<n+1 ∧ CodePred a c i
  have agree : ∀ i<n+1,CodePred a c i↔Q i := boundedAgree a c _
  have allQ : ∀ i≤n,Q i := fun i hi=>⟨Nat.lt_succ_of_le hi,(hitIff a c i).mp (h i ((nleIff _ _).mpr hi))⟩
  have nthEq : Nat.nth Q n=n := raw allQ
  have ct : Nat.count Q n=n := Nat.count_of_forall (fun i hi=>allQ i (Nat.le_of_lt hi))
  have hc : ∀ hf : (Set.ofPred Q).Finite,n<hf.toFinset.card := fun hf=>ct ▸ Nat.count_lt_card hf (allQ n (Nat.le_refl _))
  have sel := rawNthGraph agree hc (show Nat.nth Q n<n+1 from nthEq.symm ▸ Nat.lt_succ_self n)
  exact Eq.mp (congrArg (Sel a c n) nthEq) sel

theorem selectActual {P:Nat→Prop} [DecidablePred P] {a c N k p:Nat}
    (agree : ∀ i<N,CodePred a c i↔P i) (hp:p<N) (sel:Sel a c k p) : Nat.nth P k=p := by
  have hit : P p := (agree p hp).mp ((hitIff a c p).mp (selectHit laws sel))
  have cnt : Nat.count P p=k := (countDecoded agree (Nat.le_of_lt hp)).trans ((countIff (total laws) a c p k).mp (selectCount laws sel)).symm
  have hc : ∀ hf : (Set.ofPred P).Finite,k<hf.toFinset.card := fun hf=>cnt ▸ Nat.count_lt_card hf hit
  exact Nat.count_injective (Nat.nth_mem k hc) hit ((Nat.count_nth hc).trans cnt.symm)

theorem codedCountToRaw (coded : Own) : RawCount := by
  intro P inst n hit
  apply Decidable.byContradiction; intro bad
  apply Peanlib.FinTableBase.tableExists (append laws) (fun i=>if P i then 1 else 0) (n+1)
  intro a ha; apply ha; intro c tab
  have agree := tableAgree tab
  have hp := (hitIff a c n).mpr ((agree n (Nat.lt_succ_self n)).mpr hit)
  have b := (countIff (total laws) a c n (Nat.count P n)).mpr (countDecoded agree (Nat.le_succ n))
  exact bad (selectActual agree (Nat.lt_succ_self n) (coded a c n _ hp b))

theorem codedLtToRaw (coded : Lt) : RawLt := by
  intro P inst n k hk
  apply Decidable.byContradiction; intro bad
  apply Peanlib.FinTableBase.tableExists (append laws) (fun i=>if P i then 1 else 0) n
  intro a ha; apply ha; intro c tab
  have agree := tableAgree tab
  have b := (countIff (total laws) a c n (Nat.count P n)).mpr (countDecoded agree (Nat.le_refl _))
  apply coded a c n k _ b ((nltIff _ _).mpr hk)
  intro p both; apply both; intro hp sel
  have h := (nltIff p n).mp hp
  exact bad ((selectActual agree h sel).symm ▸ h)

theorem codedAllToRaw (coded : All) : RawAll := by
  classical
  intro P n h
  apply Decidable.byContradiction; intro bad
  apply Peanlib.FinTableBase.tableExists (append laws) (fun i=>if P i then 1 else 0) (n+1)
  intro a ha; apply ha; intro c tab
  have agree := tableAgree tab
  have allHit : ∀ i,nle i n→Hit a c i := fun i hi=>(hitIff a c i).mpr ((agree i (Nat.lt_succ_of_le ((nleIff _ _).mp hi))).mpr (h i ((nleIff _ _).mp hi)))
  exact bad (selectActual agree (Nat.lt_succ_self n) (coded a c n allHit))

theorem semanticCount : RawCount ↔ Own := ⟨rawCountToCoded,codedCountToRaw⟩
theorem semanticLt : RawLt ↔ Lt := ⟨rawLtToCoded,codedLtToRaw⟩
theorem semanticAll : RawAll ↔ All := ⟨rawAllToCoded,codedAllToRaw⟩
theorem codedCountTarget : Own := own laws
theorem codedLtTarget : Lt := ltLaw laws
theorem codedAllTarget : All := allLaw laws
end Peanlib.FiniteNthSemantic
#print axioms Peanlib.FiniteNthSemantic.semanticCount
#print axioms Peanlib.FiniteNthSemantic.semanticLt
#print axioms Peanlib.FiniteNthSemantic.semanticAll
#print axioms Peanlib.FiniteNthSemantic.codedCountTarget
#print axioms Peanlib.FiniteNthSemantic.codedLtTarget
#print axioms Peanlib.FiniteNthSemantic.codedAllTarget