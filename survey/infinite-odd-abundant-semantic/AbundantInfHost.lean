import GraphBridge
import Replay
import Mathlib.NumberTheory.FactorisationProperties
import Lean.Elab.Command
namespace Peanlib.AbundantInf
open Peanlib.Compare
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev Step (n i x y:Nat):Prop := (y≠x)→nPair (nle 1 i) (nPair (nDvd i n) (y=x+i))
abbrev Rule (n a b:Nat):Prop := ∀ i x y,nle i.succ n→nCell a b i x→nCell a b i.succ y→Step n i x y
abbrev Trace (n t:Nat):Prop := nEx fun a=>nEx fun b=>nPair (nCell a b 0 0) (nPair (Rule n a b) (nCell a b n t))
abbrev Pseudo (n:Nat):Prop := nPair (nle 1 n) (Trace n n)
abbrev Proper n i := nPair (nle 1 i) (nDvd i n)
abbrev AllStep n i x y := nPair (Proper n i→y=x+i) ((¬Proper n i)→y=x)
abbrev AllRule (n a b:Nat):Prop := ∀ i x y,nle i.succ n→nCell a b i x→nCell a b i.succ y→AllStep n i x y
abbrev AllTrace n t := nEx fun a=>nEx fun b=>nPair (nCell a b 0 0) (nPair (AllRule n a b) (nCell a b n t))
abbrev AbundantCode n := nEx fun t=>nPair (AllTrace n t) (nle n.succ t)
abbrev WeirdCode n := nPair (AbundantCode n) (¬Pseudo n)
abbrev EvenCode n := nEx fun k=>n=k+k
abbrev OddCode n := nEx fun k=>n=2*k+1
abbrev RawEvenInf := {n:Nat | Even n∧Nat.Abundant n}.Infinite
abbrev RawOddInf := {n:Nat | Odd n∧Nat.Abundant n}.Infinite
abbrev CodedEvenInf := ∀ a:Nat,nEx fun p=>nPair (nle a.succ p) (nPair (EvenCode p) (AbundantCode p))
abbrev CodedOddInf := ∀ a:Nat,nEx fun p=>nPair (nle a.succ p) (nPair (OddCode p) (AbundantCode p))
abbrev SumTotal := ∀n,nEx (AllTrace n)
abbrev AppendLaw := ∀ a b n y,nEx fun c=>nEx fun d=>nPair (nCell c d n y) (∀ i x,nle i.succ n→nCell a b i x→nCell c d i x)
abbrev Bundle := nPair SumTotal (nPair CodedEvenInf (nPair CodedOddInf AppendLaw))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.AbundantInf.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "actual PA full subset sum bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.AbundantInf.certified,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem sumTotal : SumTotal := fun n no=>certified (fun t _=>t n no)
theorem codedEvenInfTarget : CodedEvenInf := fun n no=>certified (fun _ tail=>tail (fun t _=>t n no))
theorem codedOddInfTarget : CodedOddInf := fun n no=>certified (fun _ tail=>tail (fun _ rest=>rest (fun t _=>t n no)))
theorem appendLaw : AppendLaw := fun a b n y no=>certified (fun _ tail=>tail (fun _ rest=>rest (fun _ f=>f a b n y no)))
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
theorem properMem (n i:Nat) (hi:i<n):i∈Nat.properDivisors n↔Proper n i:=by
  classical
  constructor
  · intro hm no
    have hd := (Nat.mem_properDivisors.mp hm).1
    exact no ((nltIff _ _).mpr (Nat.pos_of_dvd_of_pos hd (Nat.zero_lt_of_lt hi))) ((nDvdIff _ _).mpr hd)
  · intro h
    by_contra ne
    apply h
    intro _ hd
    exact ne (Nat.mem_properDivisors.mpr ⟨(nDvdIff _ _).mp hd,hi⟩)
theorem abundantToCode (n:Nat) (h:Nat.Abundant n):AbundantCode n:=by
  classical
  let S:=Nat.properDivisors n
  have allLt : ∀ i∈S,i<n := fun _ hi=>(Nat.mem_properDivisors.mp hi).2
  have sumEq := traceSum_eq S n allLt
  intro no;apply no (traceSum S n)
  intro reject;apply reject
  · intro deny
    apply tableExists (traceSum S) (n+1)
    intro a ha;apply ha;intro b tab
    have atN := tab n ((nleIff _ _).mpr (Nat.le_refl _))
    have at0 := tab 0 ((nleIff _ _).mpr (Nat.succ_le_succ (Nat.zero_le _)))
    apply deny a;intro deny';apply deny' b;intro hide
    apply hide at0;intro hide'
    apply hide'
    · intro i x y hi hx hy noStep
      have il := (nltIff _ _).mp hi
      have ex := singleCell hx (tab i ((nleIff _ _).mpr (Nat.le_trans il (Nat.le_succ n))))
      have ey := singleCell hy (tab i.succ ((nleIff _ _).mpr (Nat.succ_le_succ il)))
      apply noStep
      · intro hp
        rw [ex,ey,traceSum_succ,if_pos ((properMem n i il).mpr hp)]
      · intro hp
        rw [ex,ey,traceSum_succ,if_neg (fun hm=>hp ((properMem n i il).mp hm)),Nat.add_zero]
    · exact atN
  · apply (nltIff _ _).mpr
    rw [sumEq]
    exact h
theorem codeToAbundant (n:Nat) (h:AbundantCode n):Nat.Abundant n:=by
  classical
  by_contra no
  apply h
  intro t ht;apply ht;intro trace grew
  apply trace
  intro a ha;apply ha;intro b both;apply both;intro ini tail;apply tail;intro law final
  let S:=Nat.properDivisors n
  have allLt : ∀ i∈S,i<n := fun _ hi=>(Nat.mem_properDivisors.mp hi).2
  have sumTrace : ∀ i,i≤n→traceSum S i=read a b i:=by
    intro i
    induction i with
    | zero => intro _;exact singleCell ini (readCell a b 0)
    | succ i ih=>
      intro hi
      rw [traceSum_succ,ih (Nat.le_trans (Nat.le_succ _) hi)]
      have st := law i _ _ ((nltIff _ _).mpr hi) (readCell _ _ _) (readCell _ _ _)
      by_cases hm:i∈S
      · rw [if_pos hm]
        by_contra ne
        exact st (fun take _=>ne (take ((properMem n i hi).mp hm)).symm)
      · rw [if_neg hm,Nat.add_zero]
        by_contra ne
        exact st (fun _ skip=>ne (skip (fun hp=>hm ((properMem n i hi).mpr hp))).symm)
  have e : (∑ i∈S,i)=t:=(traceSum_eq S n allLt).symm.trans ((sumTrace n (Nat.le_refl _)).trans (singleCell (readCell a b n) final))
  apply no
  change n<∑ i∈S,i
  rw [e]
  exact (nltIff _ _).mp grew
theorem weirdToCoded (n:Nat) (h:Nat.Weird n):WeirdCode n := fun no=>no (abundantToCode n h.1) (fun p=>h.2 (codedToProper n p))
theorem codedToWeird (n:Nat) (h:WeirdCode n):Nat.Weird n := by
  classical
  by_contra no
  exact h (fun a p=>no ⟨codeToAbundant n a,fun raw=>p (properToCoded n raw)⟩)
theorem weirdIff (n:Nat):Nat.Weird n↔WeirdCode n:=⟨weirdToCoded n,codedToWeird n⟩
theorem allSumTrace (n:Nat):AllTrace n (traceSum (Nat.properDivisors n) n):=by
  classical
  let S:=Nat.properDivisors n
  intro deny
  apply tableExists (traceSum S) (n+1)
  intro a ha;apply ha;intro b tab
  have atN := tab n ((nleIff _ _).mpr (Nat.le_refl _))
  have at0 := tab 0 ((nleIff _ _).mpr (Nat.succ_le_succ (Nat.zero_le _)))
  apply deny a;intro deny';apply deny' b;intro hide
  apply hide at0;intro hide'
  apply hide'
  · intro i x y hi hx hy noStep
    have il := (nltIff _ _).mp hi
    have ex := singleCell hx (tab i ((nleIff _ _).mpr (Nat.le_trans il (Nat.le_succ n))))
    have ey := singleCell hy (tab i.succ ((nleIff _ _).mpr (Nat.succ_le_succ il)))
    apply noStep
    · intro hp
      rw [ex,ey,traceSum_succ,if_pos ((properMem n i il).mpr hp)]
    · intro hp
      rw [ex,ey,traceSum_succ,if_neg (fun hm=>hp ((properMem n i il).mp hm)),Nat.add_zero]
  · exact atN
theorem allTraceEq (n t:Nat) (trace:AllTrace n t):(∑ i∈Nat.properDivisors n,i)=t:=by
  classical
  by_contra no
  apply trace
  intro a ha;apply ha;intro b both;apply both;intro ini tail;apply tail;intro law final
  let S:=Nat.properDivisors n
  have allLt : ∀ i∈S,i<n := fun _ hi=>(Nat.mem_properDivisors.mp hi).2
  have sumTrace : ∀ i,i≤n→traceSum S i=read a b i:=by
    intro i
    induction i with
    | zero => intro _;exact singleCell ini (readCell a b 0)
    | succ i ih=>
      intro hi
      rw [traceSum_succ,ih (Nat.le_trans (Nat.le_succ _) hi)]
      have st := law i _ _ ((nltIff _ _).mpr hi) (readCell _ _ _) (readCell _ _ _)
      by_cases hm:i∈S
      · rw [if_pos hm]
        by_contra ne
        exact st (fun take _=>ne (take ((properMem n i hi).mp hm)).symm)
      · rw [if_neg hm,Nat.add_zero]
        by_contra ne
        exact st (fun _ skip=>ne (skip (fun hp=>hm ((properMem n i hi).mpr hp))).symm)
  exact no ((traceSum_eq S n allLt).symm.trans ((sumTrace n (Nat.le_refl _)).trans (singleCell (readCell a b n) final)))
theorem abundantToCodeTotal (n:Nat) (h:Nat.Abundant n):AbundantCode n := by
  intro no
  apply sumTotal n
  intro t trace
  apply no t
  intro reject
  apply reject trace
  have e := allTraceEq n t trace
  apply (nltIff _ _).mpr
  change n<(∑ i∈Nat.properDivisors n,i) at h
  rw [e] at h
  exact h
theorem codeToAbundantTotal (n:Nat) (h:AbundantCode n):Nat.Abundant n := by
  classical
  by_contra no
  apply h
  intro t ht;apply ht;intro trace bound
  apply no
  have e:=allTraceEq n t trace
  change n<(∑ i∈Nat.properDivisors n,i)
  rw [e]
  exact (nltIff _ _).mp bound
theorem abundantIff (n:Nat):Nat.Abundant n↔AbundantCode n:=⟨abundantToCodeTotal n,codeToAbundantTotal n⟩
theorem oddIff (n:Nat):Odd n↔OddCode n:=(nOddIff n).symm
theorem evenIff (n:Nat):Even n↔EvenCode n:=(nEvenIff n).symm
theorem rawEvenInfToCoded (h:RawEvenInf):CodedEvenInf := by
  intro a no
  obtain ⟨p,hp,ha⟩ := Set.infinite_iff_exists_gt.mp h a
  exact no p (fun reject=>reject ((nltIff _ _).mpr ha) (fun reject'=>reject' ((evenIff p).mp hp.1) (abundantToCodeTotal p hp.2)))
theorem codedEvenInfToRaw (h:CodedEvenInf):RawEvenInf := by
  classical
  apply Set.infinite_iff_exists_gt.mpr
  intro a
  by_contra no
  apply h a
  intro p pp;apply pp;intro hgt hpair;apply hpair;intro heven hab
  exact no ⟨p,⟨(evenIff p).mpr heven,codeToAbundantTotal p hab⟩,(nltIff _ _).mp hgt⟩
theorem rawOddInfToCoded (h:RawOddInf):CodedOddInf := by
  intro a no
  obtain ⟨p,hp,ha⟩ := Set.infinite_iff_exists_gt.mp h a
  exact no p (fun reject=>reject ((nltIff _ _).mpr ha) (fun reject'=>reject' ((oddIff p).mp hp.1) (abundantToCodeTotal p hp.2)))
theorem codedOddInfToRaw (h:CodedOddInf):RawOddInf := by
  classical
  apply Set.infinite_iff_exists_gt.mpr
  intro a
  by_contra no
  apply h a
  intro p pp;apply pp;intro hgt hpair;apply hpair;intro hodd hab
  exact no ⟨p,⟨(oddIff p).mpr hodd,codeToAbundantTotal p hab⟩,(nltIff _ _).mp hgt⟩
theorem semanticEvenInf : RawEvenInf↔CodedEvenInf := ⟨rawEvenInfToCoded,codedEvenInfToRaw⟩
theorem semanticOddInf : RawOddInf↔CodedOddInf := ⟨rawOddInfToCoded,codedOddInfToRaw⟩
#print axioms certified
#print axioms sumTotal
#print axioms codedEvenInfTarget
#print axioms codedOddInfTarget
#print axioms allTraceEq
#print axioms abundantIff
#print axioms rawEvenInfToCoded
#print axioms codedEvenInfToRaw
#print axioms rawOddInfToCoded
#print axioms codedOddInfToRaw
#print axioms semanticEvenInf
#print axioms semanticOddInf
end Peanlib.AbundantInf