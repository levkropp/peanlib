import ListUnitShape
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
namespace Peanlib.NatRangeExact
open Peanlib.FinTableBase Peanlib.FinCountClean Peanlib.ListUnitShape
abbrev CutLaw := ∀ a b:Nat,NPair (NLe a (b+1)→((a=b+1→False)→NLe a b)) (((a=b+1→False)→NLe a b)→NLe a (b+1))
abbrev RangeCert := NPair Peanlib.FinSumClean.Cert CutLaw
theorem sumCert (c:RangeCert) : Peanlib.FinSumClean.Cert := fun no=>c (fun x _=>x no)
theorem cutCert (c:RangeCert) : CutLaw := fun a b no=>c (fun _ h=>h a b no)
theorem cut (c:RangeCert) (x n:Nat) : x<n+1↔x=n ∨ x<n := by
  constructor
  · intro h
    by_cases e:x=n
    · exact Or.inl e
    · exact Or.inr ((nLtIff _ _).mp (fun no=>cutCert c (x+1) n (fun f _=>f ((nLtIff _ _).mpr h) (fun he=>e (Nat.succ.inj he)) no)))
  · intro h
    exact (nLtIff _ _).mp (fun no=>cutCert c (x+1) n (fun _ f=>f (fun ne=>h.elim (fun e=>False.elim (ne (congrArg Nat.succ e))) (fun h=>(nLtIff _ _).mpr h)) no))
theorem loopMem (c:RangeCert) (n x:Nat) (l:List Nat) : x∈List.range.loop n l↔x<n ∨ x∈l := by
  induction n generalizing l with
  | zero=>exact ⟨Or.inr,fun h=>h.elim (fun h=>False.elim (Nat.not_lt_zero _ h)) id⟩
  | succ n ih=>
    change x∈List.range.loop n (n::l)↔x<n+1 ∨ x∈l
    constructor
    · intro h
      cases (ih (n::l)).mp h with
      | inl g=>exact Or.inl ((cut c x n).mpr (Or.inr g))
      | inr g=>cases g with | head=>exact Or.inl ((cut c x x).mpr (Or.inl rfl)) | tail _ g=>exact Or.inr g
    · intro h
      apply (ih (n::l)).mpr
      cases h with
      | inl g=>cases (cut c x n).mp g with | inl e=>exact Or.inr (e.symm ▸ List.Mem.head l) | inr g=>exact Or.inl g
      | inr g=>exact Or.inr (.tail n g)
theorem mem (c:RangeCert) (n x:Nat) : x∈List.range n↔x<n :=
  ⟨fun h=>((loopMem c n x []).mp h).elim id (fun h=>nomatch h),fun h=>(loopMem c n x []).mpr (Or.inl h)⟩
theorem notSelf (c:RangeCert) (n:Nat) : n∉List.range n := fun h=>Nat.lt_irrefl n ((mem c n n).mp h)
theorem selfSucc (c:RangeCert) (n:Nat) : n∈List.range (n+1) := (mem c (n+1) n).mpr ((cut c n n).mpr (Or.inl rfl))
theorem subset (c:RangeCert) (n m:Nat) : (∀ ⦃x:Nat⦄,x∈List.range n→x∈List.range m)↔n≤m := by
  constructor
  · intro h
    by_cases e:n≤m
    · exact e
    · exact False.elim (notSelf c m (h ((mem c n m).mpr (Nat.lt_of_not_ge e))))
  · intro h x hx
    exact (mem c m x).mpr (Nat.lt_of_lt_of_le ((mem c n x).mp hx) h)
theorem subsetForward (c:RangeCert) (n m:Nat) (h:n≤m) : ∀ ⦃x:Nat⦄,x∈List.range n→x∈List.range m := (subset c n m).mpr h

theorem strictSubset (c:RangeCert) (n m:Nat) (h:n<m) : (∀ ⦃x:Nat⦄,x∈List.range n→x∈List.range m) ∧ ¬(∀ ⦃x:Nat⦄,x∈List.range m→x∈List.range n) :=
  ⟨subsetForward c n m (Nat.le_of_lt h),fun k=>Nat.not_le_of_gt h ((subset c m n).mp k)⟩
theorem memSucc (c:RangeCert) (a b:Nat) : a∈List.range b.succ↔a≤b := ⟨fun h=>Nat.le_of_lt_succ ((mem c _ _).mp h),fun h=>(mem c _ _).mpr (Nat.lt_succ_of_le h)⟩
theorem memLe (c:RangeCert) (n x:Nat) (h:x∈List.range n) : x≤n := Nat.le_of_lt ((mem c _ _).mp h)
theorem subNeZero (c:RangeCert) (n x:Nat) (h:x∈List.range n) : n-x≠0 := fun e=>
  Nat.not_le_of_gt ((mem c n x).mp h) (by
    obtain ⟨k,hk⟩:=Nat.le.dest (memLe c n x h)
    have p:=Peanlib.FinTableBase.readSub hk
    rw [e] at p
    rw [p,Nat.add_zero] at hk
    exact Nat.le_of_eq hk.symm)
theorem nonempty (c:RangeCert) (n:Nat) : (∃ x,x∈List.range n)↔n≠0 := by
  constructor
  · intro h e;subst n;obtain ⟨x,h⟩:=h;exact Nat.not_lt_zero _ ((mem c 0 x).mp h)
  · intro h;exact ⟨0,(mem c n 0).mpr (Nat.pos_of_ne_zero h)⟩
theorem nonemptySucc (c:RangeCert) (n:Nat) : ∃ x,x∈List.range (n+1) := ⟨n,selfSucc c n⟩
theorem nontrivial (c:RangeCert) (n:Nat) (hn:1<n) : ∃ x,x∈List.range n ∧ ∃ y,y∈List.range n ∧ x≠y :=
  ⟨0,(mem c n 0).mpr (Nat.lt_trans (Nat.succ_pos _) hn),1,(mem c n 1).mpr hn,(fun e=>Nat.noConfusion e)⟩
theorem loopLen (n:Nat) (l:List Nat) : (List.range.loop n l).length=tally unit n+l.length := by
  induction n generalizing l with
  | zero=>exact (Nat.zero_add _).symm
  | succ n ih=>
    change (List.range.loop n (n::l)).length=_
    rw [ih]
    change tally unit n+(l.length+1)=(tally unit n+1)+l.length
    exact (congrArg (Nat.add (tally unit n)) (Nat.add_comm l.length 1)).trans (Nat.add_assoc _ _ _).symm
theorem card (c:RangeCert) (n:Nat) : (List.range n).length=n := (loopLen n []).trans ((Nat.add_zero _).trans (unitIdentity (sumCert c) n))
theorem loopAppend (n:Nat) (l r:List Nat) : List.range.loop n (l++r)=List.range.loop n l++r := by
  induction n generalizing l with
  | zero=>rfl
  | succ n ih=>exact ih (n::l)
theorem rangeSucc (n:Nat) : List.range (n+1)=List.range n++[n] := loopAppend n [] [n]
theorem memSnoc (l:List Nat) (n x:Nat) (hx:x∈l++[n]) : x∈l ∨ x=n := by
  induction l with
  | nil=>cases hx with | head=>exact Or.inr rfl | tail _ h=>exact False.elim (nomatch h)
  | cons a l ih=>
    cases hx with
    | head=>exact Or.inl (.head _)
    | tail _ h=>cases ih h with | inl g=>exact Or.inl (.tail _ g) | inr g=>exact Or.inr g

theorem nodupSnoc (l:List Nat) (n:Nat) (h:l.Nodup) (hn:n∉l) : (l++[n]).Nodup := by
  induction l with
  | nil=>exact List.Pairwise.cons (fun x hx=>nomatch hx) List.Pairwise.nil
  | cons a l ih=>
    cases h with
    | cons ha hl=>
      apply List.Pairwise.cons
      · intro x hx
        cases memSnoc l n x hx with
        | inl g=>exact ha _ g
        | inr e=>exact fun e'=>hn ((e'.trans e).symm ▸ List.Mem.head l)
      · exact ih hl (fun h=>hn (.tail a h))
theorem nodup (c:RangeCert) (n:Nat) : (List.range n).Nodup := by
  induction n with
  | zero=>exact .nil
  | succ n ih=>rw [rangeSucc];exact nodupSnoc _ n ih (notSelf c n)
end Peanlib.NatRangeExact
#print axioms Peanlib.NatRangeExact.sumCert
#print axioms Peanlib.NatRangeExact.cutCert
#print axioms Peanlib.NatRangeExact.cut
#print axioms Peanlib.NatRangeExact.loopMem
#print axioms Peanlib.NatRangeExact.mem
#print axioms Peanlib.NatRangeExact.notSelf
#print axioms Peanlib.NatRangeExact.selfSucc
#print axioms Peanlib.NatRangeExact.subset
#print axioms Peanlib.NatRangeExact.subsetForward
#print axioms Peanlib.NatRangeExact.strictSubset
#print axioms Peanlib.NatRangeExact.memSucc
#print axioms Peanlib.NatRangeExact.memLe
#print axioms Peanlib.NatRangeExact.subNeZero
#print axioms Peanlib.NatRangeExact.nonempty
#print axioms Peanlib.NatRangeExact.nonemptySucc
#print axioms Peanlib.NatRangeExact.nontrivial
#print axioms Peanlib.NatRangeExact.loopLen
#print axioms Peanlib.NatRangeExact.card
#print axioms Peanlib.NatRangeExact.loopAppend
#print axioms Peanlib.NatRangeExact.rangeSucc
#print axioms Peanlib.NatRangeExact.memSnoc
#print axioms Peanlib.NatRangeExact.nodupSnoc
#print axioms Peanlib.NatRangeExact.nodup