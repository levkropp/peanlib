import ListSupport
import Mathlib.Combinatorics.Enumerative.Partition.Basic
namespace Peanlib.PartitionTraceBase
open Peanlib.Compare Peanlib.ScopeListSum
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev SumStep (a b c d n:Nat) := ∀ i x y,NLt i n→Cell a b i x→Cell c d i y→Cell a b (i+1) (x+y)
abbrev Positive (c d n:Nat) := ∀ i y,NLt i n→Cell c d i y→NLe 1 y
abbrev LawMember := ∀ a b c d n z k x:Nat,Cell a b 0 0→Cell a b n z→SumStep a b c d n→NLt k n→Cell c d k x→NLe x z
abbrev LawZero := ∀ a b c d n:Nat,Cell a b 0 0→Cell a b n 0→SumStep a b c d n→Positive c d n→n=0
abbrev LawOne := ∀ a b c d n:Nat,Cell a b 0 0→Cell a b n 1→SumStep a b c d n→Positive c d n→NPair (n=1) (Cell c d 0 1)
abbrev CodedMember := NPair AppendLaw LawMember
abbrev CodedZero := NPair AppendLaw LawZero
abbrev CodedOne := NPair AppendLaw LawOne
abbrev RawMember := ∀ {n:Nat}{p:Nat.Partition n}{m:Nat},m∈p.parts→m≤n
abbrev RawZero := ∀ p:Nat.Partition 0,p.parts=0
abbrev RawOne := ∀ p:Nat.Partition 1,p.parts={1}

def decode (a b i:Nat):Nat := a%modulus b i
theorem readCell (a b i:Nat):Cell a b i (decode a b i) := by
  intro bad
  apply bad ((nLtIff _ _).mpr (Nat.mod_lt _ (Nat.succ_pos _)))
  intro deny
  exact deny (a/modulus b i) (Nat.div_add_mod' a (modulus b i)).symm
def sumPrefix (f:Nat→Nat):Nat→Nat
  | 0=>0
  | i+1=>sumPrefix f i+f i
def decoded (c d n:Nat):List Nat := (List.range n).map (decode c d)

theorem decodedSum (c d n:Nat): (decoded c d n).sum=sumPrefix (decode c d) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have e:decoded c d (n+1)=decoded c d n++[decode c d n]:=by simp [decoded,List.range_succ,List.map_append]
    rw [e,List.sum_append,ih,sumPrefix]
    simp

theorem sumRead (a b c d n:Nat)(h0:Cell a b 0 0)(step:SumStep a b c d n):
    ∀ i≤n,Cell a b i (sumPrefix (decode c d) i) := by
  intro i
  induction i with
  | zero=>intro _;exact h0
  | succ i ih=>
    intro hi
    have live:NLt i n:=(nLtIff _ _).mpr hi
    exact step i _ _ live (ih (Nat.le_trans (Nat.le_succ i) hi)) (readCell c d i)

theorem decodedSumEq (a b c d n z:Nat)(h0:Cell a b 0 0)(hz:Cell a b n z)(step:SumStep a b c d n):
    (decoded c d n).sum=z := (decodedSum c d n).trans (cellUnique (sumRead a b c d n h0 step n (Nat.le_refl n)) hz)

theorem decodedPositive (c d n:Nat)(pos:Positive c d n):
    ∀ x∈decoded c d n,0<x := by
  intro x hx
  obtain ⟨i,hi,e⟩:=List.mem_map.mp hx
  have live:NLt i n:=(nLtIff _ _).mpr (List.mem_range.mp hi)
  exact e ▸ ((nLeIff _ _).mp (pos i _ live (readCell c d i)))

def positiveParts (l:List Nat):List Nat := l.filter (fun x=>decide (0<x))
theorem positivePartsSum (l:List Nat):(positiveParts l).sum=l.sum := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    by_cases h:0<a
    · simp [positiveParts,h] at ih ⊢;exact ih
    · have e:a=0:=Nat.eq_zero_of_not_pos h
      simp [positiveParts,h,e] at ih ⊢;exact ih
theorem positivePartsPos (l:List Nat):∀ x∈positiveParts l,0<x := by
  intro x hx
  exact of_decide_eq_true (List.mem_filter.mp hx).2

def partOfList (l:List Nat)(z:Nat)(hp:∀ x∈l,0<x)(hs:l.sum=z):Nat.Partition z :=
  ⟨(l:Multiset Nat),fun h=>hp _ (Multiset.mem_coe.mp h),by simpa only [Multiset.sum_coe] using hs⟩

-- Arbitrary natural input rows can include zero terms. Removing exactly
-- zero entries preserves the sum; a zero selected factor has trivial
-- bound. Every nonzero selected value remains in a genuine partition.
theorem rawMemberToLaw (raw:RawMember):LawMember := by
  intro a b c d n z k x h0 hz step hk hx
  by_cases h:x=0
  · exact (nLeIff _ _).mpr (h.symm ▸ Nat.zero_le z)
  · let l:=decoded c d n
    have hs:(positiveParts l).sum=z:=(positivePartsSum l).trans (decodedSumEq a b c d n z h0 hz step)
    let p:=partOfList (positiveParts l) z (positivePartsPos l) hs
    have eq:=cellUnique hx (readCell c d k)
    have hm:x∈l:=eq.symm ▸ List.mem_map_of_mem (List.mem_range.mpr ((nLtIff _ _).mp hk))
    have hm':x∈positiveParts l:=List.mem_filter.mpr ⟨hm,decide_eq_true (Nat.pos_of_ne_zero h)⟩
    exact (nLeIff _ _).mpr (raw (p:=p) (Multiset.mem_coe.mpr hm'))

theorem rawZeroToLaw (raw:RawZero):LawZero := by
  intro a b c d n h0 hz step pos
  let l:=decoded c d n
  let p:=partOfList l 0 (decodedPositive c d n pos) (decodedSumEq a b c d n 0 h0 hz step)
  have eq:(l:Multiset Nat)=0:=raw p
  have e:=congrArg Multiset.card eq
  simpa [decoded,l] using e

theorem rawOneToLaw (raw:RawOne):LawOne := by
  intro a b c d n h0 hz step pos deny
  let l:=decoded c d n
  let p:=partOfList l 1 (decodedPositive c d n pos) (decodedSumEq a b c d n 1 h0 hz step)
  have eq:(l:Multiset Nat)={1}:=raw p
  have en:n=1:=by
    have e:=congrArg Multiset.card eq
    simpa [decoded,l] using e
  have hm:1∈l:=Multiset.mem_coe.mp (by rw [eq];exact Multiset.mem_singleton.mpr rfl)
  obtain ⟨i,hi,e⟩:=List.mem_map.mp hm
  have hi':i<n:=List.mem_range.mp hi
  have ei:i=0:=by omega
  subst i
  exact deny en (e ▸ readCell c d 0)

theorem sumNat_eq (l:List Nat):sumNat l=l.sum := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (a+·) ih
theorem memRead {l:List Nat}{x:Nat}(h:x∈l):∃ i:Nat,i<l.length∧readNat l i=x := by
  induction h with
  | head l=>exact ⟨0,Nat.succ_pos _,rfl⟩
  | tail a h ih=>obtain ⟨i,hi,e⟩:=ih;exact ⟨i.succ,Nat.succ_lt_succ hi,e⟩

theorem withSumTable (app:AppendLaw)(l:List Nat)(z:Nat)(hs:l.sum=z)
    (go:∀ a b c d,Cell a b 0 0→Cell a b l.length z→SumStep a b c d l.length→Table c d l.length (readNat l)→False):False := by
  apply tableExists app (readNat l) l.length;intro c nc;apply nc;intro d tab
  apply tableExists app (scan l 0) (l.length+1);intro a na;apply na;intro b sums
  have first:Cell a b 0 0:=sums 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have e:scan l 0 l.length=z:=(scanEnd l 0).trans ((Nat.zero_add _).trans ((sumNat_eq l).trans hs))
  have last:Cell a b l.length z:=e ▸ sums l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have step:SumStep a b c d l.length:=by
    intro i x y hi hx hy
    have live:NLt i (l.length+1):=(nLtIff _ _).mpr (Nat.lt_succ_of_lt ((nLtIff _ _).mp hi))
    have next:NLt (i+1) (l.length+1):=(nLtIff _ _).mpr (Nat.succ_lt_succ ((nLtIff _ _).mp hi))
    have ex:=cellUnique hx (sums i live)
    have ey:=cellUnique hy (tab i hi)
    subst x;subst y
    exact sums (i+1) next
  exact go a b c d first last step tab

theorem tracePositive {l:List Nat}{c d:Nat}(hp:∀ x∈l,0<x)(tab:Table c d l.length (readNat l)):Positive c d l.length := by
  intro i x hi hx
  exact (nLeIff _ _).mpr ((cellUnique hx (tab i hi)).symm ▸ hp _ (readNatMem l i ((nLtIff _ _).mp hi)))

theorem memberList (coded:CodedMember)(l:List Nat)(n m:Nat)(hs:l.sum=n)(hm:m∈l):m≤n := by
  obtain ⟨i,hi,e⟩:=memRead hm
  apply Decidable.byContradiction;intro deny
  apply coded;intro app law
  apply withSumTable app l n hs
  intro a b c d h0 hz step tab
  have h:=law a b c d l.length n i (readNat l i) h0 hz step ((nLtIff _ _).mpr hi) (tab i ((nLtIff _ _).mpr hi))
  exact deny (e ▸ (nLeIff _ _).mp h)

theorem codedMemberToRaw (coded:CodedMember):RawMember := by
  intro n p m hm
  have aux:∀ q:Multiset Nat,q.sum=n→m∈q→m≤n:=by
    intro q
    induction q using Quotient.inductionOn with
    | h l=>
      change ((l:Multiset Nat).sum=n)→m∈(l:Multiset Nat)→m≤n
      intro hs hx
      exact memberList coded l n m (by simpa only [Multiset.sum_coe] using hs) (Multiset.mem_coe.mp hx)
  exact aux p.parts p.parts_sum hm

theorem zeroList (coded:CodedZero)(l:List Nat)(hs:l.sum=0)(hp:∀ x∈l,0<x):l=[] := by
  apply Decidable.byContradiction;intro deny
  apply coded;intro app law
  apply withSumTable app l 0 hs
  intro a b c d h0 hz step tab
  exact deny (List.length_eq_zero_iff.mp (law a b c d l.length h0 hz step (tracePositive hp tab)))

theorem codedZeroToRaw (coded:CodedZero):RawZero := by
  intro p
  have aux:∀ q:Multiset Nat,q.sum=0→(∀ x∈q,0<x)→q=0:=by
    intro q
    induction q using Quotient.inductionOn with
    | h l=>
      change ((l:Multiset Nat).sum=0)→(∀ x∈(l:Multiset Nat),0<x)→(l:Multiset Nat)=0
      intro hs hp
      have e:=zeroList coded l (by simpa only [Multiset.sum_coe] using hs) (fun x hx=>hp x (Multiset.mem_coe.mpr hx))
      simp [e]
  exact aux p.parts p.parts_sum (fun _ h=>p.parts_pos h)

theorem oneList (coded:CodedOne)(l:List Nat)(hs:l.sum=1)(hp:∀ x∈l,0<x):l=[1] := by
  apply Decidable.byContradiction;intro deny
  apply coded;intro app law
  apply withSumTable app l 1 hs
  intro a b c d h0 hz step tab
  have result:=law a b c d l.length h0 hz step (tracePositive hp tab)
  apply result;intro hlen hcell
  have hval:=cellUnique (tab 0 ((nLtIff _ _).mpr (by omega))) hcell
  obtain ⟨x,e⟩:=List.length_eq_one_iff.mp hlen
  have ex:x=1:=by simpa [e,readNat] using hval
  exact deny (e.trans (congrArg (fun x:Nat=>[x]) ex))

theorem codedOneToRaw (coded:CodedOne):RawOne := by
  intro p
  have aux:∀ q:Multiset Nat,q.sum=1→(∀ x∈q,0<x)→q={1}:=by
    intro q
    induction q using Quotient.inductionOn with
    | h l=>
      change ((l:Multiset Nat).sum=1)→(∀ x∈(l:Multiset Nat),0<x)→(l:Multiset Nat)={1}
      intro hs hp
      have e:=oneList coded l (by simpa only [Multiset.sum_coe] using hs) (fun x hx=>hp x (Multiset.mem_coe.mpr hx))
      simp [e]
  exact aux p.parts p.parts_sum (fun _ h=>p.parts_pos h)
end Peanlib.PartitionTraceBase
