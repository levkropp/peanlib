import GraphBridge
import ComplementReplay
import Mathlib.NumberTheory.FactorisationProperties
import Lean.Elab.Command
namespace Peanlib.PseudoComplement
open Peanlib.Compare
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev Step (n i x y:Nat):Prop := (y≠x)→nPair (nle 1 i) (nPair (nDvd i n) (y=x+i))
abbrev Rule (n a b:Nat):Prop := ∀ i x y,nle i.succ n→nCell a b i x→nCell a b i.succ y→Step n i x y
abbrev Trace (n t:Nat):Prop := nEx fun a=>nEx fun b=>nPair (nCell a b 0 0) (nPair (Rule n a b) (nCell a b n t))
abbrev Pseudo (n:Nat):Prop := nPair (nle 1 n) (Trace n n)
abbrev RawNever n := n=0∨∀ S:Finset Nat,S⊆Nat.properDivisors n→(∑ i∈S,i)≠n
abbrev RawTarget := ∀ {n:Nat},¬Nat.Pseudoperfect n↔RawNever n
abbrev NeverCode n := n≠0→∀ t,Trace n t→t≠n
abbrev Target := ∀ n,nPair ((¬Pseudo n)→NeverCode n) (NeverCode n→¬Pseudo n)
abbrev AppendLaw := ∀ a b n y,nEx fun c=>nEx fun d=>nPair (nCell c d n y) (∀ i x,nle i.succ n→nCell a b i x→nCell c d i x)
abbrev Bundle := nPair Target AppendLaw
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `ComplementReplay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.PseudoComplement.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "actual PA full subset sum bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.PseudoComplement.certified,levelParams:=[],type:=ty,value:=mkConst `ComplementReplay.exportedNegative})
theorem codedTarget : Target := fun n no=>certified (fun t _=>t n no)
theorem appendLaw : AppendLaw := fun a b n y no=>certified (fun _ f=>f a b n y no)
abbrev Table (a b n:Nat) (f:Nat→Nat) := ∀ i,nle i.succ n→nCell a b i (f i)
theorem tableExists (f:Nat→Nat) (n:Nat):nEx fun a=>nEx fun b=>Table a b n f := by
  induction n with
  | zero =>
    intro no;apply no 0;intro no';apply no' 0;intro i hi
    exact False.elim (Nat.not_lt_zero _ ((nltIff _ _).mp hi))
  | succ n ih =>
    intro no;apply ih;intro a ax;apply ax;intro b old
    apply appendLaw a b n (f n)
    intro c cx;apply cx;intro d both;apply both;intro last keep
    apply no c;intro no';apply no' d;intro i hi
    by_cases e : i=n
    · exact e.symm ▸ last
    · have h : i<n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ((nltIff _ _).mp hi)) e
      exact keep i (f i) ((nltIff _ _).mpr h) (old i ((nltIff _ _).mpr h))
def read (a b i:Nat):Nat := a%cellMod b i
theorem readCell (a b i:Nat):nCell a b i (read a b i) := by
  intro reject
  apply reject ((nltIff _ _).mpr (Nat.mod_lt _ (Nat.zero_lt_succ _)))
  intro no
  apply no (a/cellMod b i)
  unfold read
  rw [Nat.mul_comm (a/cellMod b i),Nat.add_comm]
  exact (Nat.mod_add_div _ _).symm
def selected (a b n:Nat):Finset Nat := (Finset.range n).filter (fun i=>read a b i.succ≠read a b i)
def traceSum (S:Finset Nat) (n:Nat):Nat := ∑ i∈Finset.range n,if i∈S then i else 0
theorem traceSum_succ (S:Finset Nat) (i:Nat):traceSum S i.succ=traceSum S i+(if i∈S then i else 0) := by
  exact Finset.sum_range_succ (fun i=>if i∈S then i else 0) i
theorem traceSum_eq (S:Finset Nat) (n:Nat) (h:∀ i∈S,i<n):traceSum S n=∑ i∈S,i := by
  unfold traceSum
  rw [←Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range]
  exact ⟨fun e=>e.2,fun e=>⟨h i e,e⟩⟩
theorem stepOrd {n i x y:Nat}(h:Step n i x y):y=x∨(0<i∧i∣n∧y=x+i) := by
  classical
  by_cases he:y=x
  · exact Or.inl he
  · right
    by_contra no
    apply h he
    intro p rest
    apply rest
    intro dvd eqv
    exact no ⟨(nltIff _ _).mp p,(nDvdIff _ _).mp dvd,eqv⟩
theorem properToCoded (n:Nat) (h:Nat.Pseudoperfect n):Pseudo n := by
  classical
  rcases h with ⟨hp,S,hs,he⟩
  intro reject
  apply reject ((nltIff _ _).mpr hp)
  intro no
  apply tableExists (traceSum S) (n+1)
  intro a ha;apply ha;intro b tab
  have atN := tab n ((nleIff _ _).mpr (Nat.le_refl _))
  have t : traceSum S n=n := (traceSum_eq S n (fun i hi=>(Nat.mem_properDivisors.mp (hs hi)).2)).trans he
  have at0 := tab 0 ((nleIff _ _).mpr (Nat.succ_le_succ (Nat.zero_le _)))
  apply no a;intro no';apply no' b;intro reject'
  apply reject' at0
  intro reject''
  apply reject''
  · intro i x y hi hx hy ne
    have il := (nltIff _ _).mp hi
    have ex := singleCell hx (tab i ((nleIff _ _).mpr (Nat.le_trans il (Nat.le_succ n))))
    have ey := singleCell hy (tab i.succ ((nleIff _ _).mpr (Nat.succ_le_succ il)))
    rw [ex,ey] at ne ⊢
    by_cases hm:i∈S
    · have ⟨hd,hlt⟩ := Nat.mem_properDivisors.mp (hs hm)
      have hpos : 0<i := Nat.pos_of_dvd_of_pos hd hp
      intro bad
      apply bad ((nltIff _ _).mpr hpos)
      intro bad'
      apply bad' ((nDvdIff _ _).mpr hd)
      rw [traceSum_succ,if_pos hm]
    · apply False.elim
      apply ne
      rw [traceSum_succ,if_neg hm,Nat.add_zero]
  · exact Eq.mp (congrArg (nCell a b n) t) atN
theorem codedToProper (n:Nat) (h:Pseudo n):Nat.Pseudoperfect n := by
  classical
  by_contra no
  apply h
  intro hp hex
  apply hex
  intro a ha;apply ha;intro b both;apply both;intro ini rest;apply rest;intro law last
  apply no
  have hpos := (nltIff _ _).mp hp
  let S := selected a b n
  have memS (i:Nat):i∈S↔i<n∧read a b i.succ≠read a b i := by simp [S,selected]
  have step (i:Nat) (hi:i<n):Step n i (read a b i) (read a b i.succ):=
    law i _ _ ((nltIff _ _).mpr hi) (readCell _ _ _) (readCell _ _ _)
  have selectedProp (i:Nat) (hi:i∈S):0<i∧i∣n∧read a b i.succ=read a b i+i := by
    have hm := (memS i).mp hi
    rcases stepOrd (step i hm.1) with h|h
    · exact False.elim (hm.2 h)
    · exact h
  have sub : S⊆Nat.properDivisors n := by
    intro i hi
    exact Nat.mem_properDivisors.mpr ⟨(selectedProp i hi).2.1,((memS i).mp hi).1⟩
  have sumTrace : ∀ i,i≤n→traceSum S i=read a b i := by
    intro i
    induction i with
    | zero=>intro _;exact singleCell ini (readCell a b 0)
    | succ i ih=>
      intro hi
      rw [traceSum_succ,ih (Nat.le_trans (Nat.le_succ _) hi)]
      by_cases hm:i∈S
      · rw [if_pos hm];exact (selectedProp i hm).2.2.symm
      · rw [if_neg hm,Nat.add_zero]
        by_contra ne
        exact hm ((memS i).mpr ⟨hi,fun e=>ne e.symm⟩)
  have sumEq : (∑ i∈S,i)=n :=
    (traceSum_eq S n (fun i hi=>((memS i).mp hi).1)).symm.trans ((sumTrace n (Nat.le_refl _)).trans (singleCell (readCell a b n) last))
  exact ⟨hpos,S,sub,sumEq⟩
theorem pseudoIff (n:Nat):Nat.Pseudoperfect n↔Pseudo n:=⟨properToCoded n,codedToProper n⟩
theorem witnessToTrace (n t:Nat) (S:Finset Nat) (hs:S⊆Nat.properDivisors n) (he:(∑ i∈S,i)=t):Trace n t := by
  classical
  intro no
  apply tableExists (traceSum S) (n+1)
  intro a ha;apply ha;intro b tab
  have atN := tab n ((nleIff _ _).mpr (Nat.le_refl _))
  have e : traceSum S n=t := (traceSum_eq S n (fun i hi=>(Nat.mem_properDivisors.mp (hs hi)).2)).trans he
  have at0 := tab 0 ((nleIff _ _).mpr (Nat.succ_le_succ (Nat.zero_le _)))
  apply no a;intro no';apply no' b;intro reject'
  apply reject' at0
  intro reject''
  apply reject''
  · intro i x y hi hx hy ne
    have il := (nltIff _ _).mp hi
    have ex := singleCell hx (tab i ((nleIff _ _).mpr (Nat.le_trans il (Nat.le_succ n))))
    have ey := singleCell hy (tab i.succ ((nleIff _ _).mpr (Nat.succ_le_succ il)))
    rw [ex,ey] at ne ⊢
    by_cases hm:i∈S
    · have ⟨hd,hlt⟩ := Nat.mem_properDivisors.mp (hs hm)
      have hpos : 0<i := Nat.pos_of_dvd_of_pos hd (Nat.zero_lt_of_lt hlt)
      intro bad
      apply bad ((nltIff _ _).mpr hpos)
      intro bad'
      apply bad' ((nDvdIff _ _).mpr hd)
      rw [traceSum_succ,if_pos hm]
    · exact False.elim (ne (by rw [traceSum_succ,if_neg hm,Nat.add_zero]))
  · exact Eq.mp (congrArg (nCell a b n) e) atN
theorem traceToWitness (n t:Nat) (trace:Trace n t):∃ S:Finset Nat,S⊆Nat.properDivisors n∧(∑ i∈S,i)=t:=by
  classical
  by_contra no
  apply trace
  intro a ha;apply ha;intro b both;apply both;intro ini rest;apply rest;intro law last
  apply no
  let S := selected a b n
  have memS (i:Nat):i∈S↔i<n∧read a b i.succ≠read a b i := by simp [S,selected]
  have step (i:Nat) (hi:i<n):Step n i (read a b i) (read a b i.succ):=
    law i _ _ ((nltIff _ _).mpr hi) (readCell _ _ _) (readCell _ _ _)
  have selectedProp (i:Nat) (hi:i∈S):0<i∧i∣n∧read a b i.succ=read a b i+i := by
    have hm := (memS i).mp hi
    rcases stepOrd (step i hm.1) with h|h
    · exact False.elim (hm.2 h)
    · exact h
  have sub : S⊆Nat.properDivisors n := by
    intro i hi
    exact Nat.mem_properDivisors.mpr ⟨(selectedProp i hi).2.1,((memS i).mp hi).1⟩
  have sumTrace : ∀ i,i≤n→traceSum S i=read a b i := by
    intro i
    induction i with
    | zero=>intro _;exact singleCell ini (readCell a b 0)
    | succ i ih=>
      intro hi
      rw [traceSum_succ,ih (Nat.le_trans (Nat.le_succ _) hi)]
      by_cases hm:i∈S
      · rw [if_pos hm];exact (selectedProp i hm).2.2.symm
      · rw [if_neg hm,Nat.add_zero]
        by_contra ne
        exact hm ((memS i).mpr ⟨hi,fun e=>ne e.symm⟩)
  have sumEq : (∑ i∈S,i)=t :=
    (traceSum_eq S n (fun i hi=>((memS i).mp hi).1)).symm.trans ((sumTrace n (Nat.le_refl _)).trans (singleCell (readCell a b n) last))
  exact ⟨S,sub,sumEq⟩
theorem neverIff (n:Nat):RawNever n↔NeverCode n := by
  constructor
  · intro h nz t tr eqv
    rcases h with z|all
    · exact nz z
    · obtain ⟨S,hs,sum⟩ := traceToWitness n t tr
      exact all S hs (sum.trans eqv)
  · intro h
    by_cases z:n=0
    · exact Or.inl z
    · exact Or.inr fun S hs=>h z _ (witnessToTrace n _ S hs rfl)
theorem negPseudoIff (n:Nat):(¬Nat.Pseudoperfect n)↔¬Pseudo n :=
  ⟨fun h p=>h (codedToProper n p),fun h p=>h (properToCoded n p)⟩
theorem rawToCoded (h:RawTarget):Target := by
  intro n no
  exact no (fun p=>(neverIff n).mp (h.mp ((negPseudoIff n).mpr p))) (fun p=>(negPseudoIff n).mp (h.mpr ((neverIff n).mpr p)))
theorem codedToRaw (h:Target):RawTarget := by
  classical
  intro n
  have f : (¬Pseudo n)→NeverCode n := by
    intro p
    by_contra no
    exact h n (fun g _=>no (g p))
  have g : NeverCode n→¬Pseudo n := by
    intro p
    by_contra no
    exact h n (fun _ g=>g p no)
  exact ⟨fun p=>(neverIff n).mpr (f ((negPseudoIff n).mp p)),fun p=>(negPseudoIff n).mpr (g ((neverIff n).mp p))⟩
theorem semantic : RawTarget↔Target:=⟨rawToCoded,codedToRaw⟩
#print axioms certified
#print axioms codedTarget
#print axioms tableExists
#print axioms witnessToTrace
#print axioms traceToWitness
#print axioms neverIff
#print axioms rawToCoded
#print axioms codedToRaw
#print axioms semantic
end Peanlib.PseudoComplement