-- Clean Fin.cons recursor reused from the prior finite structural tuple proof.
namespace Peanlib.FinTupleCons

def zeroAt (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
abbrev NatMot {n:Nat} (C:Fin (n+1)→Sort u) (i:Nat) := (hi:i<n+1)→C ⟨i,hi⟩
abbrev NatBelow {n:Nat} (C:Fin (n+1)→Sort u) (i:Nat) := Nat.below (motive:=NatMot C) i
def goBody {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Nat) (f:NatBelow C i) (hi:i<n+1) : C ⟨i,hi⟩ :=
  Nat.casesOn (motive:=fun i=>(hi:i<n+1)→NatBelow C i→C ⟨i,hi⟩) i
    (fun h _=>Eq.mpr (congrArg C (Fin.eq_of_val_eq (show (⟨0,h⟩:Fin (n+1)).val=(zeroAt n).val from rfl))) zero)
    (fun j h below=>step ⟨j,Nat.lt_of_succ_lt_succ h⟩ (below.1 (Nat.lt_trans (Nat.lt_succ_self j) h))) hi f
def goCF {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Nat) (hi:i<n+1) : C ⟨i,hi⟩ := Nat.brecOn (motive:=NatMot C) i (goBody zero step) hi
def inductionCF {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Fin (n+1)) : C i := Fin.casesOn (motive:=C) i (fun v hv=>goCF zero step v hv)
def consCF {n:Nat} {α:Fin (n+1)→Sort u} (x:α (zeroAt n)) (p:∀ i:Fin n,α i.succ) (i:Fin (n+1)) : α i :=
  inductionCF x (fun j _=>p j) i

end Peanlib.FinTupleCons

namespace Peanlib.ScopeListSum
universe u
theorem ofFnConsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {n:Nat} (a:α) (f:Fin n→α) :
    List.ofFn (Peanlib.FinTupleCons.consCF a f)=a::List.ofFn f := by
  rw [ofFnSuccCF]
  exact congrArg (List.cons a) (ofFnPointwisePA shift unshift zero n _ _ (fun _=>rfl))
theorem ofFnFindSomePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n→α) (p:α→Bool) (b:α) :
    (List.ofFn f).find? p=some b ↔ p b=true ∧ ∃ i:Fin n,f i=b ∧ ∀ j:Fin n,j<i→¬p (f j)=true := by
  induction n with
  | zero=>
    constructor
    · intro h;nomatch h
    · rintro ⟨_,i,_,_⟩;exact False.elim (Nat.not_lt_zero _ i.isLt)
  | succ n ih=>
    rw [ofFnSuccCF,List.find?_cons]
    by_cases e:p (f (ofFnZeroIdx n))=true
    · rw [e]
      constructor
      · intro he
        have h:=Option.some.inj he
        refine ⟨h ▸ e,ofFnZeroIdx n,h,?_⟩
        intro j hj
        exact False.elim (Nat.not_lt_zero _ hj)
      · rintro ⟨hp,i,hi,hn⟩
        obtain ⟨i,hib⟩:=i
        cases i with
        | zero=>exact congrArg some hi
        | succ i=>exact False.elim (hn (ofFnZeroIdx n) ((nLtIff _ _).mp (zero i)) e)
    · have ef:p (f (ofFnZeroIdx n))=false:=by
        cases h:p (f (ofFnZeroIdx n)) with | false=>rfl | true=>exact False.elim (e h)
      rw [ef]
      constructor
      · intro he
        obtain ⟨hb,i,hi,hn⟩:=(ih (fun j=>f j.succ)).mp he
        refine ⟨hb,i.succ,hi,?_⟩
        intro j hj
        obtain ⟨j,hjb⟩:=j
        cases j with
        | zero=>exact e
        | succ j=>
          have hj':j<n:=(nLtIff _ _).mp (unshift n j ((nLtIff _ _).mpr hjb))
          exact hn ⟨j,hj'⟩ ((nLtIff _ _).mp (unshift i.val j ((nLtIff _ _).mpr hj)))
      · rintro ⟨hb,i,hi,hn⟩
        apply (ih (fun j=>f j.succ)).mpr
        obtain ⟨i,hib⟩:=i
        cases i with
        | zero=>exact False.elim (e (hi.symm ▸ hb))
        | succ i=>
          have hi':i<n:=(nLtIff _ _).mp (unshift n i ((nLtIff _ _).mpr hib))
          refine ⟨hb,⟨i,hi'⟩,hi,?_⟩
          intro j hj
          exact hn j.succ ((nLtIff _ _).mp (shift i j.val ((nLtIff _ _).mpr hj)))
theorem ofFnFindInjectivePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n→α) (p:α→Bool) (i:Fin n) (hf:Function.Injective f) :
    (List.ofFn f).find? p=some (f i) ↔ p (f i)=true ∧ ∀ j:Fin n,j<i→¬p (f j)=true := by
  apply (ofFnFindSomePA shift unshift zero n f p (f i)).trans
  constructor
  · rintro ⟨h,j,e,g⟩;exact ⟨h,(hf e) ▸ g⟩
  · rintro ⟨h,g⟩;exact ⟨h,i,rfl,g⟩
end Peanlib.ScopeListSum
