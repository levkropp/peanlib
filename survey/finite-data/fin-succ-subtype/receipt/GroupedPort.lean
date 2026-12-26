import Lean.Util.CollectAxioms
import Mathlib.Logic.Equiv.Fin.Rotate
import Replay
namespace Peanlib.ScopeListSum
universe u
abbrev NEx (P : Nat → Prop) := (∀ x, P x → False) → False

abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)

abbrev NLt (x y : Nat) := NLe x.succ y

theorem nLeIff (x y : Nat) : NLe x y ↔ x≤y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y ↔ x<y := nLeIff _ _


end Peanlib.ScopeListSum
namespace Peanlib.ScopeListSum
universe u v

abbrev FEPair (P Q:Prop):Prop := (P→Q→False)→False
abbrev FEL := ∀ m n k:Nat,NLt k m→NLt k (m+n)
abbrev FER := ∀ m n k:Nat,NLt k n→NLt (m+k) (m+n)
abbrev FEGe := ∀ m k:Nat,NLe m (m+k)
abbrev FEDiff := ∀ m n k d:Nat,m+d=k→NLt k (m+n)→NLt d n
abbrev FECancel := ∀ m d k:Nat,m+d=m+k→d=k
abbrev FEPred := ∀ n k:Nat,NLt k (n+1)→NLe k n
abbrev FELast := ∀ n k:Nat,NLt k (n+1)→NLe n k→k=n
abbrev FESucc := ∀ n k:Nat,NLt k n→NLt (k+1) (n+1)
abbrev FEStrict := ∀ k:Nat,NLt k (k+1)
abbrev FECert := FEPair FEL (FEPair FER (FEPair FEGe (FEPair FEDiff (FEPair FECancel (FEPair FEPred (FEPair FELast (FEPair FESucc (FEStrict))))))))
theorem feLeft (c:FECert) {m n k:Nat} (h:k<m) : k<m+n := (nLtIff _ _).mp (fun no=>c (fun law _=>law m n k ((nLtIff _ _).mpr h) no))
theorem feRight (c:FECert) {m n k:Nat} (h:k<n) : m+k<m+n := (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun law _=>law m n k ((nLtIff _ _).mpr h) no)))
theorem feGe (c:FECert) (m k:Nat) : m≤m+k := (nLeIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law m k no))))
theorem feDiff (c:FECert) {m n k d:Nat} (e:m+d=k) (h:k<m+n) : d<n := (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law m n k d e ((nLtIff _ _).mpr h) no)))))
theorem feCancel (c:FECert) (m d k:Nat) (e:m+d=m+k) : d=k := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law m d k e))))))
theorem fePred (c:FECert) {n k:Nat} (h:k<n+1) : k≤n := (nLeIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law n k ((nLtIff _ _).mpr h) no)))))))
theorem feLast (c:FECert) {n k:Nat} (h:k<n+1) (ge:n≤k) : k=n := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law n k ((nLtIff _ _).mpr h) ((nLeIff _ _).mpr ge)))))))))
theorem feSucc (c:FECert) {n k:Nat} (h:k<n) : k+1<n+1 := (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law n k ((nLtIff _ _).mpr h) no)))))))))
theorem feStrict (c:FECert) (k:Nat) : k<k+1 := (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ law=>law k no)))))))))
theorem feUndoCF (x z:Nat) : x+z-x=z := by
  induction x with
  | zero=>exact Nat.zero_add z
  | succ x ih=>exact (congrArg (fun a=>a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)
theorem feAddSubCF {x y:Nat} (h:x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩:=Nat.le.dest h
  have ez:z=y-x:=(feUndoCF x z).symm.trans (congrArg (fun w=>w-x) e)
  exact (congrArg (Nat.add x) ez).symm.trans e
theorem feUndoPA (c:FECert) (m k:Nat) : m+k-m=k := feCancel c m _ k (feAddSubCF (feGe c m k))
def finNatSplitCF (n k:Nat) : Fin n⊕Nat := if h:k<n then Sum.inl ⟨k,h⟩ else Sum.inr (k-n)
def finNatJoinCF (n:Nat) (x:Fin n⊕Nat) : Nat := x.elim Fin.val (n+·)
theorem finNatSplitLtPA (c:FECert) {n k:Nat} (h:k<n) : finNatSplitCF n k=Sum.inl ⟨k,h⟩ := by
  exact dif_pos (feLeft c (n:=0) h)
theorem finNatSplitGePA (c:FECert) {n k:Nat} (h:n≤k) : finNatSplitCF n k=Sum.inr (k-n) := by
  have hg:n≤k:=feAddSubCF h ▸ feGe c n (k-n)
  exact dif_neg (Nat.not_lt_of_ge hg)
theorem finNatLeftPA (c:FECert) (n:Nat) (x:Fin n⊕Nat) : finNatSplitCF n (finNatJoinCF n x)=x := by
  cases x with
  | inl i=>exact finNatSplitLtPA c i.isLt
  | inr k=>exact (finNatSplitGePA c (feGe c n k)).trans (congrArg Sum.inr (feUndoPA c n k))
theorem finNatRightPA (c:FECert) (n k:Nat) : finNatJoinCF n (finNatSplitCF n k)=k := by
  by_cases h:k<n
  · rw [finNatSplitLtPA c h];rfl
  · rw [finNatSplitGePA c (Nat.le_of_not_lt h)];exact feAddSubCF (Nat.le_of_not_lt h)
def finNatEquivCF (c:FECert) (n:Nat) : Fin n⊕Nat≃Nat := ⟨finNatJoinCF n,finNatSplitCF n,finNatLeftPA c n,finNatRightPA c n⟩
def finJoinCF (c:FECert) {m n:Nat} : Fin m⊕Fin n→Fin (m+n) := Sum.elim (fun i=>⟨i.val,feLeft c i.isLt⟩) (fun i=>⟨m+i.val,feRight c i.isLt⟩)
def finRightIndexCF (c:FECert) {m n:Nat} (i:Fin (m+n)) (h:m≤i.val) : Fin n := ⟨i.val-m,feDiff c (feAddSubCF h) i.isLt⟩
theorem finLeftEqCF {m n:Nat} (i:Fin (m+n)) (h:i.val<m) : Fin.castAdd n (i.castLT h)=i := Fin.eq_of_val_eq rfl
theorem finRightEqCF (c:FECert) {m n:Nat} (i:Fin (m+n)) (h:m≤i.val) : Fin.natAdd m (finRightIndexCF c i h)=i := Fin.eq_of_val_eq (feAddSubCF h)
def finSplitCF (c:FECert) {m n:Nat} (i:Fin (m+n)) : Fin m⊕Fin n :=
  if h:i.val<m then @Eq.rec (Fin (m+n)) (Fin.castAdd n (i.castLT h)) (fun _ _=>Fin m⊕Fin n) (Sum.inl (i.castLT h)) i (finLeftEqCF i h)
  else @Eq.rec (Fin (m+n)) (Fin.natAdd m (finRightIndexCF c i (Nat.le_of_not_lt h))) (fun _ _=>Fin m⊕Fin n) (Sum.inr (finRightIndexCF c i (Nat.le_of_not_lt h))) i (finRightEqCF c i (Nat.le_of_not_lt h))
theorem finConstTransportCF {α:Sort u} {β:Sort v} {a b:α} (e:a=b) (x:β) : (@Eq.rec α a (fun _ _=>β) x b e)=x := by cases e;rfl
theorem finSplitLeftAtPA (c:FECert) {m n:Nat} (i:Fin (m+n)) (h:i.val<m) : finSplitCF c i=Sum.inl (i.castLT h) := by
  unfold finSplitCF
  rw [dif_pos h]
theorem finSplitRightAtPA (c:FECert) {m n:Nat} (i:Fin (m+n)) (h:m≤i.val) : finSplitCF c i=Sum.inr (finRightIndexCF c i h) := by
  unfold finSplitCF
  rw [dif_neg (Nat.not_lt_of_ge h)]
  exact finConstTransportCF _ _
theorem finSplitCastAddPA (c:FECert) {m n:Nat} (i:Fin m) : finSplitCF c (Fin.castAdd n i)=Sum.inl i := finSplitLeftAtPA c _ i.isLt
theorem finSplitNatAddPA (c:FECert) {m n:Nat} (i:Fin n) : finSplitCF c (Fin.natAdd m i)=Sum.inr i :=
  (finSplitRightAtPA c _ (feGe c m i.val)).trans (congrArg Sum.inr (Fin.eq_of_val_eq (feUndoPA c m i.val)))
theorem finSumLeftPA (c:FECert) {m n:Nat} (x:Fin m⊕Fin n) : finSplitCF c (finJoinCF c x)=x := by
  cases x with
  | inl i=>exact finSplitCastAddPA c i
  | inr i=>exact finSplitNatAddPA c i
theorem finSumRightPA (c:FECert) {m n:Nat} (i:Fin (m+n)) : finJoinCF c (finSplitCF c i)=i := by
  by_cases h:i.val<m
  · rw [finSplitLeftAtPA c i h];exact finLeftEqCF i h
  · rw [finSplitRightAtPA c i (Nat.le_of_not_lt h)];exact finRightEqCF c i (Nat.le_of_not_lt h)
def finSumEquivCF (c:FECert) (m n:Nat) : Fin m⊕Fin n≃Fin (m+n) := ⟨finJoinCF c,finSplitCF c,finSumLeftPA c,finSumRightPA c⟩
def finFlipCF (c:FECert) {m n:Nat} (i:Fin (m+n)) : Fin (n+m) := finJoinCF c (finSplitCF c i).swap
theorem finFlipCastAddPA (c:FECert) {m n:Nat} (i:Fin m) : finFlipCF c (Fin.castAdd n i)=Fin.natAdd n i := by unfold finFlipCF;rw [finSplitCastAddPA c i];rfl
theorem finFlipNatAddPA (c:FECert) {m n:Nat} (i:Fin n) : finFlipCF c (Fin.natAdd m i)=Fin.castAdd m i := by unfold finFlipCF;rw [finSplitNatAddPA c i];rfl
theorem feForwardViaInv {α:Type u} {β:Type v} (e:α≃β) (x:α) (y:β) (h:e.invFun y=x) : e.toFun x=y := (congrArg e.toFun h).symm.trans (e.right_inv y)
theorem finNatIsLeftPA (c:FECert) (n k:Nat) : (finNatSplitCF n k).isLeft=decide (k<n) := by
  by_cases h:k<n
  · rw [finNatSplitLtPA c h,decide_eq_true h];rfl
  · rw [finNatSplitGePA c (Nat.le_of_not_lt h),decide_eq_false h];rfl
theorem finNatIsRightPA (c:FECert) (n k:Nat) : (finNatSplitCF n k).isRight=decide (n≤k) := by
  by_cases h:k<n
  · rw [finNatSplitLtPA c h,decide_eq_false (Nat.not_le_of_gt h)];rfl
  · rw [finNatSplitGePA c (Nat.le_of_not_lt h),decide_eq_true (Nat.le_of_not_lt h)];rfl
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u
def finRotForwardCF (c:FECert) {n:Nat} (i:Fin (n+1)) : Fin (n+1) := Fin.cast (Nat.add_comm 1 n) (finFlipCF c i)
theorem finRotLtPA (c:FECert) {n k:Nat} (h:k<n) : finRotForwardCF c (⟨k,feLeft c (n:=1) h⟩:Fin (n+1))=⟨k+1,feSucc c h⟩ := by
  have e:=congrArg (Fin.cast (Nat.add_comm 1 n)) (finFlipCastAddPA c (n:=1) (⟨k,h⟩:Fin n))
  exact e.trans (Fin.eq_of_val_eq (Nat.add_comm 1 k))
theorem finRotLastPA (c:FECert) (n:Nat) : finRotForwardCF c (Fin.last n)=⟨0,Nat.zero_lt_succ n⟩ := by
  have e:=congrArg (Fin.cast (Nat.add_comm 1 n)) (finFlipNatAddPA c (m:=n) (⟨0,Nat.zero_lt_succ 0⟩:Fin 1))
  exact e
theorem finRotNonlastBoundPA (c:FECert) {n:Nat} (i:Fin (n+1)) (h:i≠Fin.last n) : i.val<n := by
  apply Decidable.byContradiction
  intro hn
  exact h (Fin.eq_of_val_eq (feLast c i.isLt (Nat.le_of_not_lt hn)))
theorem finRotValNonlastPA (c:FECert) {n:Nat} (i:Fin (n+1)) (h:i≠Fin.last n) : (finRotForwardCF c i).val=i.val+1 := congrArg Fin.val (finRotLtPA c (finRotNonlastBoundPA c i h))
theorem finRotValPA (c:FECert) {n:Nat} (i:Fin (n+1)) : (finRotForwardCF c i).val=if i=Fin.last n then 0 else i.val+1 := by
  by_cases h:i=Fin.last n
  · subst i;rw [if_pos rfl];exact congrArg Fin.val (finRotLastPA c n)
  · rw [if_neg h];exact finRotValNonlastPA c i h
theorem finRotLtIffPA (c:FECert) {n:Nat} (i:Fin (n+1)) : i.val<(finRotForwardCF c i).val ↔ i≠Fin.last n := by
  constructor
  · intro h e;subst i
    have e0:=congrArg Fin.val (finRotLastPA c n)
    exact Nat.not_lt_zero _ (e0 ▸ h)
  · intro h
    rw [finRotValNonlastPA c i h]
    exact feStrict c i.val
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
theorem fePredBoundPA (c:FECert) {n k:Nat} (hp:0<k) (hk:k<n+1) : k-1<n := by
  have h1:1≤k:=hp
  apply feDiff c (m:=1) (n:=n) (k:=k) (d:=k-1) (feAddSubCF h1)
  exact (Nat.add_comm n 1) ▸ hk
def feBelowIndex (c:FECert) {n:Nat} (i j:Fin (n+1)) (h:j<i) : Fin n := ⟨j.val,Nat.lt_of_lt_of_le h (fePred c i.isLt)⟩
def feAboveIndex (c:FECert) {n:Nat} (i j:Fin (n+1)) (h:i<j) : Fin n := ⟨j.val-1,fePredBoundPA c (Nat.lt_of_le_of_lt (Nat.zero_le i.val) h) j.isLt⟩
theorem fePredSplitPA (_c:FECert) {k:Nat} (hp:0<k) : (k-1)+1=k := (Nat.add_comm _ _).trans (feAddSubCF hp)
theorem feBelowEqPA (c:FECert) {n:Nat} (i j:Fin (n+1)) (h:j<i) : i.succAbove (feBelowIndex c i j h)=j := by
  unfold Fin.succAbove
  rw [if_pos (show (feBelowIndex c i j h).castSucc<i from h)]
  exact Fin.eq_of_val_eq rfl
theorem feAboveEqPA (c:FECert) {n:Nat} (i j:Fin (n+1)) (h:i<j) : i.succAbove (feAboveIndex c i j h)=j := by
  have split:=fePredSplitPA c (Nat.lt_of_le_of_lt (Nat.zero_le i.val) h)
  have hs:i.val<(j.val-1)+1:=split.symm ▸ h
  have hg:i.val≤j.val-1:=fePred c hs
  unfold Fin.succAbove
  rw [if_neg (show ¬(feAboveIndex c i j h).castSucc<i from Nat.not_lt_of_ge hg)]
  exact Fin.eq_of_val_eq split
theorem feAboveOfNeCF {n:Nat} (i j:Fin (n+1)) (h:j≠i) (hl:¬j<i) : i<j := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hl) (fun e=>h (Fin.eq_of_val_eq e.symm))
def feInsertCF (c:FECert) {n:Nat} {α:Fin (n+1)→Sort u} (i:Fin (n+1)) (x:α i) (p:∀ j:Fin n,α (i.succAbove j)) (j:Fin (n+1)) : α j :=
  if h:j=i then Eq.rec x h.symm
  else if hl:j<i then (feBelowEqPA c i j hl) ▸ p (feBelowIndex c i j hl)
  else (feAboveEqPA c i j (feAboveOfNeCF i j h hl)) ▸ p (feAboveIndex c i j (feAboveOfNeCF i j h hl))
def feRemoveCF (c:FECert) {n:Nat} (i j:Fin (n+1)) : Option (Fin n) := @feInsertCF c n (fun _=>Option (Fin n)) i none some j
def feRestoreCF {n:Nat} (i:Fin (n+1)) (o:Option (Fin n)) : Fin (n+1) := o.casesOn i (Fin.succAbove i)
theorem feRemoveAtPA (c:FECert) {n:Nat} (i:Fin (n+1)) : feRemoveCF c i i=none := by unfold feRemoveCF feInsertCF;rw [dif_pos rfl]
theorem feRemoveBelowPA (c:FECert) {n:Nat} (i j:Fin (n+1)) (h:j<i) : feRemoveCF c i j=some (feBelowIndex c i j h) := by
  have ne:j≠i:=by intro e;subst j;exact Nat.lt_irrefl _ h
  unfold feRemoveCF feInsertCF
  rw [dif_neg ne,dif_pos h]
  exact finConstTransportCF _ _
theorem feRemoveAbovePA (c:FECert) {n:Nat} (i j:Fin (n+1)) (h:i<j) : feRemoveCF c i j=some (feAboveIndex c i j h) := by
  have ne:j≠i:=by intro e;subst j;exact Nat.lt_irrefl _ h
  have nh:¬j<i:=Nat.not_lt_of_ge (Nat.le_of_lt h)
  unfold feRemoveCF feInsertCF
  rw [dif_neg ne,dif_neg nh]
  exact finConstTransportCF _ _
theorem feRemoveSuccPA (c:FECert) {n:Nat} (i:Fin (n+1)) (j:Fin n) : feRemoveCF c i (i.succAbove j)=some j := by
  by_cases h:j.val<i.val
  · have hs:i.succAbove j=j.castSucc:=if_pos (show j.castSucc<i from h)
    have hb:i.succAbove j<i:=hs.symm ▸ h
    have ev:(i.succAbove j).val=j.val:=congrArg Fin.val hs
    exact (feRemoveBelowPA c i (i.succAbove j) hb).trans (congrArg some (Fin.eq_of_val_eq ev))
  · have hs:i.succAbove j=j.succ:=if_neg (show ¬j.castSucc<i from h)
    have hb:i<i.succAbove j:=hs.symm ▸ Nat.lt_succ_of_le (Nat.le_of_not_lt h)
    exact (feRemoveAbovePA c i (i.succAbove j) hb).trans (congrArg some (Fin.eq_of_val_eq ((congrArg (fun k:Fin (n+1)=>k.val-1) hs).trans rfl)))
theorem feRemoveLeftPA (c:FECert) {n:Nat} (i j:Fin (n+1)) : feRestoreCF i (feRemoveCF c i j)=j := by
  by_cases e:j=i
  · subst j;rw [feRemoveAtPA c i];rfl
  · by_cases hl:j<i
    · rw [feRemoveBelowPA c i j hl];exact feBelowEqPA c i j hl
    · have hg:=feAboveOfNeCF i j e hl
      rw [feRemoveAbovePA c i j hg];exact feAboveEqPA c i j hg
theorem feRemoveRightPA (c:FECert) {n:Nat} (i:Fin (n+1)) (o:Option (Fin n)) : feRemoveCF c i (feRestoreCF i o)=o := by
  cases o with
  | none=>exact feRemoveAtPA c i
  | some j=>exact feRemoveSuccPA c i j
def feRemoveEquivCF (c:FECert) {n:Nat} (i:Fin (n+1)) : Fin (n+1)≃Option (Fin n) := ⟨feRemoveCF c i,feRestoreCF i,feRemoveLeftPA c i,feRemoveRightPA c i⟩
theorem feSuccBelowCF {n:Nat} {i:Fin (n+1)} {j:Fin n} (h:j.castSucc<i) : i.succAbove j=j.castSucc := if_pos h
theorem feSuccAboveCF {n:Nat} {i:Fin (n+1)} {j:Fin n} (h:i≤j.castSucc) : i.succAbove j=j.succ := if_neg (Nat.not_lt_of_ge h)
theorem feRemoveEqSomePA (c:FECert) {n:Nat} (i j:Fin (n+1)) (k:Fin n) : feRemoveCF c i j=some k ↔ j=i.succAbove k :=
  ⟨fun h=>(feRemoveLeftPA c i j).symm.trans (congrArg (feRestoreCF i) h),fun h=>h.symm ▸ feRemoveSuccPA c i k⟩
theorem feRemoveEqNonePA (c:FECert) {n:Nat} (i j:Fin (n+1)) : feRemoveCF c i j=none ↔ i=j :=
  ⟨fun h=>((feRemoveLeftPA c i j).symm.trans (congrArg (feRestoreCF i) h)).symm,fun h=>h ▸ feRemoveAtPA c i⟩
theorem feRemoveBelowCastPA (c:FECert) {n:Nat} (i:Fin (n+1)) (j:Fin n) (h:j.castSucc<i) : feRemoveCF c i j.castSucc=some j := by
  exact (feRemoveEqSomePA c i j.castSucc j).mpr (feSuccBelowCF h).symm
theorem feRemoveAboveSuccPA (c:FECert) {n:Nat} (i:Fin (n+1)) (j:Fin n) (h:i≤j.castSucc) : feRemoveCF c i j.succ=some j := by
  exact (feRemoveEqSomePA c i j.succ j).mpr (feSuccAboveCF h).symm
theorem feSuccZeroPA (c:FECert) {n:Nat} (j:Fin n) : (⟨0,Nat.zero_lt_succ n⟩:Fin (n+1)).succAbove j=j.succ := by
  have hg:0≤j.val:=by have h:=feGe c 0 j.val;rw [Nat.zero_add] at h;exact h
  exact feSuccAboveCF hg
theorem feSuccLastPA (c:FECert) {n:Nat} (j:Fin n) : (Fin.last n).succAbove j=j.castSucc := feSuccBelowCF (feLeft c (n:=0) j.isLt)
theorem feRemoveLastNonlastPA (c:FECert) {n:Nat} (i:Fin (n+1)) (h:i≠Fin.last n) : feRemoveCF c (Fin.last n) i=some (i.castLT (finRotNonlastBoundPA c i h)) := by
  exact (feRemoveEqSomePA c (Fin.last n) i _).mpr (feSuccLastPA c (i.castLT (finRotNonlastBoundPA c i h))).symm
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u
def fePredAboveCF (c:FECert) {n:Nat} (p:Fin n) (j:Fin (n+1)) : Fin n :=
  if h:p.castSucc<j then ⟨j.val-1,fePredBoundPA c (Nat.lt_of_le_of_lt (Nat.zero_le p.val) h) j.isLt⟩
  else ⟨j.val,Nat.lt_of_le_of_lt (Nat.le_of_not_lt h) p.isLt⟩
theorem feRemoveNeLastPA (c:FECert) {n:Nat} (i j:Fin (n+1)) (hi:i≠Fin.last n) (hj:j≠i) :
    feRemoveCF c i j=some (fePredAboveCF c (i.castLT (finRotNonlastBoundPA c i hi)) j) := by
  by_cases h:j<i
  · rw [feRemoveBelowPA c i j h]
    unfold fePredAboveCF
    rw [dif_neg (show ¬(i.castLT (finRotNonlastBoundPA c i hi)).castSucc<j from Nat.not_lt_of_ge (Nat.le_of_lt h))]
    rfl
  · have hh:=feAboveOfNeCF i j hj h
    rw [feRemoveAbovePA c i j hh]
    unfold fePredAboveCF
    rw [dif_pos (show (i.castLT (finRotNonlastBoundPA c i hi)).castSucc<j from hh)]
    rfl
theorem feSuccNePA (c:FECert) {n:Nat} (i:Fin (n+1)) (j:Fin n) : i.succAbove j≠i := by
  intro h
  have e:some j=none:=(feRemoveSuccPA c i j).symm.trans ((congrArg (feRemoveCF c i) h).trans (feRemoveAtPA c i))
  exact nomatch e
theorem feRemoveIsSomePA (c:FECert) {n:Nat} (i:Fin (n+1)) (j:{j:Fin (n+1) // j≠i}) : (feRemoveCF c i j.1).isSome := by
  cases h:feRemoveCF c i j.1 with
  | none=>exact False.elim (j.2 ((feRemoveEqNonePA c i j.1).mp h).symm)
  | some k=>rfl
def feSuccSubtypeGetCF (c:FECert) {n:Nat} (i:Fin (n+1)) (j:{j:Fin (n+1) // j≠i}) : Fin n := (feRemoveCF c i j.1).get (feRemoveIsSomePA c i j)
theorem feSomeGetCF {α:Type u} (o:Option α) (h:o.isSome) : some (o.get h)=o := by
  cases o with
  | none=>exact False.elim (Bool.noConfusion h)
  | some a=>rfl
theorem feSubtypeGetPA (c:FECert) {n:Nat} (i:Fin (n+1)) (j:{j:Fin (n+1) // j≠i}) {k:Fin n} (h:feRemoveCF c i j.1=some k) : feSuccSubtypeGetCF c i j=k :=
  Option.some.inj ((feSomeGetCF _ _).trans h)
def feSuccSubtypeCF (c:FECert) {n:Nat} (i:Fin (n+1)) : Fin n≃{j:Fin (n+1) // j≠i} where
  toFun:=fun j=>⟨i.succAbove j,feSuccNePA c i j⟩
  invFun:=feSuccSubtypeGetCF c i
  left_inv:=fun j=>feSubtypeGetPA c i _ (feRemoveSuccPA c i j)
  right_inv:=fun j=>Subtype.ext ((feRemoveEqSomePA c i j.1 (feSuccSubtypeGetCF c i j)).mp (feSomeGetCF _ _).symm).symm
end Peanlib.ScopeListSum

universe u v

namespace Peanlib.ScopeListSum
theorem scopeExact_fin_succ_subtype_c704e049a0130ce9 : ∀ {n:Nat} {i j:Fin (n+1)} (hi:i≠Fin.last n) (_hj:j≠i),feRemoveCF Replay.exportedNegative i j=some (fePredAboveCF Replay.exportedNegative (i.castLT (finRotNonlastBoundPA Replay.exportedNegative i hi)) j) := by
  intro n i j hi hj
  have cert : FECert := Replay.exportedNegative
  exact feRemoveNeLastPA cert i j hi hj

theorem scopeExact_fin_succ_subtype_73a5ed55b015798f : ∀ {n:Nat} (p:Fin (n+1)) (i:Fin n),(feSuccSubtypeCF Replay.exportedNegative p).toFun i=⟨p.succAbove i,feSuccNePA Replay.exportedNegative p i⟩ := by
  intro n p i
  have cert : FECert := Replay.exportedNegative
  exact feForwardViaInv (feSuccSubtypeCF Replay.exportedNegative p) i _ (feSubtypeGetPA cert p _ (feRemoveSuccPA cert p i))

theorem scopeExact_fin_succ_subtype_7e747a835661dc02 : ∀ {n:Nat} (x:{x:Fin (n+1) // x≠Fin.last n}),(feSuccSubtypeCF Replay.exportedNegative (Fin.last n)).invFun x=x.1.castLT (finRotNonlastBoundPA Replay.exportedNegative x.1 x.2) := by
  intro n x
  have cert : FECert := Replay.exportedNegative
  exact feSubtypeGetPA cert (Fin.last n) x (feRemoveLastNonlastPA cert x.1 x.2)

theorem scopeExact_fin_succ_subtype_0fe8a5cf569bfd26 : ∀ {n:Nat} {p:Fin (n+1)} (h:p≠Fin.last n) (x:{x:Fin (n+1) // x≠p}),(feSuccSubtypeCF Replay.exportedNegative p).invFun x=fePredAboveCF Replay.exportedNegative (p.castLT (finRotNonlastBoundPA Replay.exportedNegative p h)) x.1 := by
  intro n p h x
  have cert : FECert := Replay.exportedNegative
  exact feSubtypeGetPA cert p x (feRemoveNeLastPA cert p x.1 h x.2)

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_fin_succ_subtype_c704e049a0130ce9
#print axioms Peanlib.ScopeListSum.scopeExact_fin_succ_subtype_73a5ed55b015798f
#print axioms Peanlib.ScopeListSum.scopeExact_fin_succ_subtype_7e747a835661dc02
#print axioms Peanlib.ScopeListSum.scopeExact_fin_succ_subtype_0fe8a5cf569bfd26

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finSuccEquiv'_ne_last_apply
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_succ_subtype_c704e049a0130ce9
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_fin_succ_subtype_c704e049a0130ce9

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finSuccAboveEquiv_apply
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_succ_subtype_73a5ed55b015798f
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_fin_succ_subtype_73a5ed55b015798f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finSuccAboveEquiv_symm_apply_last
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_succ_subtype_7e747a835661dc02
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_fin_succ_subtype_7e747a835661dc02

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finSuccAboveEquiv_symm_apply_ne_last
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_succ_subtype_0fe8a5cf569bfd26
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_fin_succ_subtype_0fe8a5cf569bfd26
