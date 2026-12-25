import Replay
import NatModList
namespace Peanlib.MultisetSemantic
open Peanlib.FinTableBase
open Peanlib.NatModList
def tally (f:Nat→Nat) : Nat→Nat
  | 0=>0
  | k+1=>tally f k+f k
theorem rangeLoopBound (n N:Nat) (hn:n≤N) (l:List Nat) (H:∀ x∈l,x<N) : ∀ x∈List.range.loop n l,x<N := by
  induction n generalizing l with
  | zero => exact H
  | succ n ih =>
    apply ih (Nat.le_trans (Nat.le_succ n) hn) (n::l)
    intro x hx
    cases hx with
    | head => exact hn
    | tail _ h => exact H x h
theorem rangeBound {n x:Nat} (h:x∈List.range n) : x<n :=
  rangeLoopBound n n (Nat.le_refl n) [] (fun _ h=>nomatch h) x h
abbrev RawSum : Prop := type_of% @Nat.ModEq.multisetSum_zero
abbrev CodedSum : Prop := ModFoldLaw Nat.add 0
def betaRead (a b i:Nat) : Nat := a % modulus b i
theorem readCell (a b i:Nat) : Cell a b i (betaRead a b i) := by
  have hp : 0<modulus b i := Nat.succ_pos _
  intro h
  exact h ((nLtIff _ _).mpr (Nat.mod_lt a hp))
    (fun no=>no (a / modulus b i) ((Peanlib.Compare.splitNat hp a).symm.trans (congrArg (fun z=>z+betaRead a b i) (Nat.mul_comm _ _))))
def codedList (a b k:Nat) : List Nat := (List.range k).map (betaRead a b)
theorem mapOrigin (f:Nat→Nat) (l:List Nat) (x:Nat) (h:x∈l.map f) : ∃ i, i∈l ∧ f i=x := by
  induction l with
  | nil => nomatch h
  | cons a l ih =>
    change x∈f a::l.map f at h
    cases h with
    | head => exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ hh =>
      obtain ⟨i,hi,e⟩ := ih hh
      exact ⟨i,List.Mem.tail a hi,e⟩
theorem sumRangeTrace (f:Nat→Nat) (k:Nat) (l:List Nat) :
    sumNat ((List.range.loop k l).map f)=tally f k+sumNat (l.map f) := by
  induction k generalizing l with
  | zero => exact (Nat.zero_add _).symm
  | succ k ih =>
    change sumNat ((List.range.loop k (k::l)).map f)=_
    exact (ih (k::l)).trans (Nat.add_assoc _ _ _).symm
theorem codedSumTrace (a b k:Nat) : sumNat (codedList a b k)=tally (betaRead a b) k :=
  (sumRangeTrace (betaRead a b) k []).trans (Nat.add_zero _)
theorem traceCell {a b c d n:Nat} (st:Steps Nat.add a b c d n) (ini:Cell c d 0 0) :
    ∀ k, k≤n→Cell c d k (tally (betaRead a b) k) := by
  intro k
  induction k with
  | zero => exact fun _=>ini
  | succ k ih =>
    intro hk
    have hk' : k<n := hk
    exact st k (betaRead a b k) (tally (betaRead a b) k) ((nLtIff _ _).mpr hk')
      (readCell a b k) (ih (Nat.le_of_lt hk'))
theorem rawToCoded (raw:RawSum) : CodedSum := by
  intro a b c d n m st ini inp k y hk hy
  have hk' := (nLeIff _ _).mp hk
  let l := codedList a b k
  have hl : ∀ x∈l,Nat.ModEq m x 0 := by
    intro x hx
    obtain ⟨i,hi,e⟩ := mapOrigin (betaRead a b) (List.range k) x hx
    have hi' := rangeBound hi
    have hm := inp i (betaRead a b i) ((nLtIff _ _).mpr (Nat.lt_of_lt_of_le hi' hk')) (readCell a b i)
    exact Eq.mp (congrArg (fun z=>Nat.ModEq m z 0) e) ((Peanlib.Compare.nModEqIff m _ _).mp hm)
  have hraw : Nat.ModEq m (sumNat l) 0 := raw (n:=m) (s:=(l:Multiset Nat)) hl
  have eq := (cellUnique hy (traceCell st ini k hk')).trans (codedSumTrace a b k).symm
  exact Eq.mpr (congrArg (fun z=>ModRel m z 0) eq) ((Peanlib.Compare.nModEqIff m _ _).mpr hraw)
theorem codedToRaw (cert:Cert) (coded:CodedSum) : RawSum := by
  intro m s
  induction s using Quotient.inductionOn with
  | _ l =>
    change (∀ x∈l,Nat.ModEq m x 0)→Nat.ModEq m (sumNat l) 0
    intro h
    exact Eq.mp (congrArg (fun z=>Nat.ModEq m z 0) ((scanSumEnd l 0).trans (Nat.zero_add _)))
      (foldMod cert Nat.add 0 m l coded h)
theorem codedTarget : CodedSum := sumLaw Replay.exportedNegative
theorem semanticEquivalence (cert:Cert) : RawSum ↔ CodedSum :=
  ⟨rawToCoded,codedToRaw cert⟩
theorem closedSemanticEquivalence : RawSum ↔ CodedSum :=
  semanticEquivalence Replay.exportedNegative
end Peanlib.MultisetSemantic
#print axioms Peanlib.MultisetSemantic.readCell
#print axioms Peanlib.MultisetSemantic.mapOrigin
#print axioms Peanlib.MultisetSemantic.sumRangeTrace
#print axioms Peanlib.MultisetSemantic.codedSumTrace
#print axioms Peanlib.MultisetSemantic.traceCell
#print axioms Peanlib.MultisetSemantic.rawToCoded
#print axioms Peanlib.MultisetSemantic.codedToRaw
#print axioms Peanlib.MultisetSemantic.codedTarget
#print axioms Peanlib.MultisetSemantic.closedSemanticEquivalence
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Nat.ModEq.multisetSum_zero | throwError "source missing"
  let .ok true := Kernel.isDefEq env {} raw.type (mkConst `Peanlib.MultisetSemantic.RawSum) | throwError "raw source type mismatch"
  let some (.thmInfo eq) := env.find? `Peanlib.MultisetSemantic.closedSemanticEquivalence | throwError "equivalence missing"
  if eq.value.getUsedConstants.contains `Nat.ModEq.multisetSum_zero then throwError "source theorem used"
  IO.println "kernel exact whole raw source proposition; semantic equivalence fresh"
