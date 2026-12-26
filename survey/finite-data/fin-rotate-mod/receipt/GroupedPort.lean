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
abbrev FMRG (n m r:Nat):=FEPair (m=0  →  r=n) (NLt 0 m  →  FEPair (NLt r m) (NEx fun q=>m*q+r=n))
abbrev FMSmall := ∀ n k r:Nat,FMRG k n r → NLt k n → r=k
abbrev FMSelf := ∀ n r:Nat,FMRG n n r → NLt 0 n → r=0
abbrev FMAdd := ∀ n k r:Nat,FMRG (n+k) n r → NLt k n → r=k
abbrev FMZero := ∀ m r:Nat,FMRG 0 m r → r=0
abbrev FMCert := FEPair FECert (FEPair FMSmall (FEPair FMSelf (FEPair FMAdd FMZero)))
theorem fmBase (c:FMCert) : FECert := fun no=>c (fun b _=>b no)
theorem fmSplitFuel (m:Nat) (hm:0<m) (fuel n:Nat) (hn:n<fuel) : m*Nat.div.go m hm fuel n hn+Nat.modCore.go m hm fuel n hn=n := by
  induction fuel generalizing n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih=>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h:m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_*_),Nat.add_assoc]
      exact (congrArg (Nat.add m) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (feAddSubCF h)
    · rw [dif_neg h,dif_neg h];exact Nat.zero_add _
theorem fmSplitCore {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact fmSplitFuel m hm _ n _
theorem fmRemSmallCF {m n:Nat} (h:n<m) : Nat.modCore n m=n := by
  have hm:0<m:=Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]
theorem fmSplitNat {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+n%m=n := by
  have e:n%m=Nat.modCore n m:=by
    cases n with
    | zero=>exact (fmRemSmallCF hm).symm
    | succ n=>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h:m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (fmRemSmallCF (Nat.lt_of_not_ge h)).symm
  exact (congrArg (Nat.add (m*(n/m))) e).trans (fmSplitCore hm n)
theorem fmModZeroCF (n:Nat) : n%0=n := by
  cases n with
  | zero=>rfl
  | succ n=>
    change (if 0≤n.succ then Nat.modCore n.succ 0 else n.succ)=n.succ
    unfold Nat.modCore
    rw [if_pos (Nat.zero_le _),dif_neg (Nat.not_lt_zero _)]
theorem fmRemGraph (n m:Nat) : FMRG n m (n%m) := by
  intro h;apply h
  · intro e;cases e;exact fmModZeroCF n
  · intro hp no
    have hm:0<m:=(nLtIff _ _).mp hp
    apply no ((nLtIff _ _).mpr (Nat.mod_lt _ hm))
    intro reject;exact reject (n/m) (fmSplitNat hm n)
theorem fmSmallPA (c:FMCert) {n k:Nat} (h:k<n) : k%n=k := by
  apply Decidable.byContradiction;intro no
  exact c (fun _ r=>r (fun law _=>no (law n k (k%n) (fmRemGraph k n) ((nLtIff _ _).mpr h))))
theorem fmSelfPA (c:FMCert) {n:Nat} (h:0<n) : n%n=0 := by
  apply Decidable.byContradiction;intro no
  exact c (fun _ r=>r (fun _ r=>r (fun law _=>no (law n (n%n) (fmRemGraph n n) ((nLtIff _ _).mpr h)))))
theorem fmAddPA (c:FMCert) {n k:Nat} (h:k<n) : (n+k)%n=k := by
  apply Decidable.byContradiction;intro no
  exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>no (law n k ((n+k)%n) (fmRemGraph (n+k) n) ((nLtIff _ _).mpr h))))))
theorem fmZeroPA (c:FMCert) (n:Nat) : 0%n=0 := by
  apply Decidable.byContradiction;intro no
  exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ law=>no (law n (0%n) (fmRemGraph 0 n))))))
theorem feFlipInvPA (c:FECert) {m n:Nat} (i:Fin (m+n)) : finFlipCF c (finFlipCF c i)=i := by
  unfold finFlipCF
  rw [finSumLeftPA c]
  have hs:((finSplitCF c i).swap).swap=finSplitCF c i:=by cases finSplitCF c i <;> rfl
  rw [hs]
  exact finSumRightPA c i
def finRotBackCF (c:FECert) {n:Nat} (i:Fin (n+1)) : Fin (n+1) := finFlipCF c (Fin.cast (Nat.add_comm n 1) i)
theorem feRotLeftPA (c:FECert) {n:Nat} (i:Fin (n+1)) : finRotBackCF c (finRotForwardCF c i)=i := by
  exact feFlipInvPA c i
theorem feRotRightPA (c:FECert) {n:Nat} (i:Fin (n+1)) : finRotForwardCF c (finRotBackCF c i)=i := by
  exact congrArg (Fin.cast (Nat.add_comm 1 n)) (feFlipInvPA c (Fin.cast (Nat.add_comm n 1) i))
def feRotateEquivCF (c:FECert) : ∀ n:Nat,Equiv.Perm (Fin n)
  | 0=>Equiv.refl _
  | _n+1=>⟨finRotForwardCF c,finRotBackCF c,feRotLeftPA c,feRotRightPA c⟩
def feOneCF {n:Nat} (i:Fin n) : Fin n := ⟨1%n,Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩
def feZeroCF (n:Nat) (h:0<n) : Fin n := ⟨0%n,Nat.mod_lt _ h⟩
theorem feRotBackZeroPA (c:FECert) {n:Nat} (i:Fin (n+1)) (h:i.val=0) : (finRotBackCF c i).val=n := by
  have e:Fin.cast (Nat.add_comm n 1) i=Fin.castAdd n (⟨0,Nat.zero_lt_succ 0⟩:Fin 1):=Fin.eq_of_val_eq h
  unfold finRotBackCF
  rw [e,finFlipCastAddPA c]
  rfl
theorem feRotBackPosPA (c:FECert) {n:Nat} (i:Fin (n+1)) (h:0<i.val) : (finRotBackCF c i).val=i.val-1 := by
  unfold finRotBackCF finFlipCF
  rw [finSplitRightAtPA c _ (Nat.succ_le_of_lt h)]
  rfl
theorem feRotAddOnePA (c:FMCert) {n:Nat} (i:Fin n) : (feRotateEquivCF (fmBase c) n).toFun i=Fin.add i (feOneCF i) := by
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n=>
    cases n with
    | zero=>
      have hi:i=Fin.last 0:=Fin.eq_of_val_eq (feLast (fmBase c) i.isLt (Nat.zero_le _))
      subst i
      apply Fin.eq_of_val_eq
      exact congrArg Fin.val (finRotLastPA (fmBase c) 0)
    | succ n=>
      have h1:1<(n+1)+1:=feSucc (fmBase c) (Nat.zero_lt_succ n)
      have e1:=fmSmallPA c h1
      apply Fin.eq_of_val_eq
      change (finRotForwardCF (fmBase c) i).val=(i.val+(1%((n+1)+1)))%((n+1)+1)
      rw [e1]
      by_cases he:i=Fin.last (n+1)
      · subst i
        exact (congrArg Fin.val (finRotLastPA (fmBase c) (n+1))).trans (fmSelfPA c (Nat.zero_lt_succ (n+1))).symm
      · exact (finRotValNonlastPA (fmBase c) i he).trans (fmSmallPA c (feSucc (fmBase c) (finRotNonlastBoundPA (fmBase c) i he))).symm
theorem fmPredBoundPA (c:FECert) {n k:Nat} (hp:0<k) (hk:k<n+1) : k-1<n := by
  apply feDiff c (m:=1) (n:=n) (k:=k) (d:=k-1) (feAddSubCF hp)
  exact (Nat.add_comm n 1) ▸ hk
theorem feRotSubOnePA (c:FMCert) {n:Nat} (i:Fin n) : (feRotateEquivCF (fmBase c) n).invFun i=Fin.sub i (feOneCF i) := by
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n=>
    cases n with
    | zero=>
      have hi:i=Fin.last 0:=Fin.eq_of_val_eq (feLast (fmBase c) i.isLt (Nat.zero_le _))
      subst i
      exact Fin.eq_of_val_eq (feRotBackZeroPA (fmBase c) (Fin.last 0) rfl)
    | succ n=>
      have h1:1<(n+1)+1:=feSucc (fmBase c) (Nat.zero_lt_succ n)
      have e1:=fmSmallPA c h1
      apply Fin.eq_of_val_eq
      change (finRotBackCF (fmBase c) i).val=(((n+1)+1)-(1%((n+1)+1))+i.val)%((n+1)+1)
      rw [e1]
      change (finRotBackCF (fmBase c) i).val=((n+1)+i.val)%((n+1)+1)
      by_cases he:i.val=0
      · exact (feRotBackZeroPA (fmBase c) i he).trans ((congrArg (fun k=>((n+1)+k)%((n+1)+1)) he).trans (fmSmallPA c (feStrict (fmBase c) (n+1)))).symm
      · have hp:0<i.val:=Nat.pos_of_ne_zero he
        have ep:(i.val-1)+1=i.val:=(Nat.add_comm _ _).trans (feAddSubCF hp)
        have eb:i.val-1<(n+1)+1:=Nat.lt_trans (fmPredBoundPA (fmBase c) hp i.isLt) (feStrict (fmBase c) (n+1))
        have e:(n+1)+i.val=((n+1)+1)+(i.val-1):=(congrArg (Nat.add (n+1)) ep.symm).trans ((Nat.add_assoc _ _ _).symm.trans (Nat.add_right_comm _ _ 1))
        exact (feRotBackPosPA (fmBase c) i hp).trans ((congrArg (fun k=>k%((n+1)+1)) e).trans (fmAddPA c eb)).symm
theorem feRotApplyZeroPA (c:FMCert) (n:Nat) : (feRotateEquivCF (fmBase c) (n+1)).toFun (feZeroCF (n+1) (Nat.zero_lt_succ n))=feOneCF (feZeroCF (n+1) (Nat.zero_lt_succ n)) := by
  apply (feRotAddOnePA c _).trans
  apply Fin.eq_of_val_eq
  change ((0%(n+1))+(1%(n+1)))%(n+1)=1%(n+1)
  rw [fmZeroPA c (n+1),Nat.zero_add]
  exact fmSmallPA c (Nat.mod_lt _ (Nat.zero_lt_succ n))
theorem feNegOneLastPA (c:FMCert) {n:Nat} (i:Fin (n+1)) : -feOneCF i=Fin.last n := by
  cases n with
  | zero=>
    apply Fin.eq_of_val_eq
    change (1-(1%1))%1=0
    exact (congrArg (fun k:Nat=>(1-k)%1) (fmSelfPA c (Nat.zero_lt_succ 0))).trans (fmSelfPA c (Nat.zero_lt_succ 0))
  | succ n=>
    have h1:1<(n+1)+1:=feSucc (fmBase c) (Nat.zero_lt_succ n)
    apply Fin.eq_of_val_eq
    change (((n+1)+1)-(1%((n+1)+1)))%((n+1)+1)=n+1
    rw [fmSmallPA c h1]
    exact fmSmallPA c (feStrict (fmBase c) (n+1))
theorem feRotNegLastIffPA (c:FMCert) {n:Nat} (i:Fin n) : i.val<((feRotateEquivCF (fmBase c) n).toFun i).val ↔ i≠ -feOneCF i := by
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n=>rw [feNegOneLastPA c i];exact finRotLtIffPA (fmBase c) i
theorem feValPosPA (c:FMCert) {n:Nat} (i:Fin n) (hn:0<n) (h:i≠feZeroCF n hn) : 0<i.val := by
  apply Nat.pos_of_ne_zero
  intro he;exact h (Fin.eq_of_val_eq (he.trans (fmZeroPA c n).symm))
theorem feRotSymmNonzeroPA (c:FMCert) {n:Nat} (i:Fin n) (hn:0<n) (h:i≠feZeroCF n hn) : ((feRotateEquivCF (fmBase c) n).invFun i).val=i.val-1 := by
  have hp:=feValPosPA c i hn h
  cases n with
  | zero=>exact Fin.elim0 i
  | succ n=>exact feRotBackPosPA (fmBase c) i hp
theorem feRotSymmLtPA (c:FMCert) {n:Nat} (i:Fin n) (hn:0<n) : ((feRotateEquivCF (fmBase c) n).invFun i).val<i.val ↔ i≠feZeroCF n hn := by
  constructor
  · intro hl e
    have e0:i.val=0:=(congrArg Fin.val e).trans (fmZeroPA c n)
    exact Nat.not_lt_zero _ (e0 ▸ hl)
  · intro h
    rw [feRotSymmNonzeroPA c i hn h]
    have hp:=feValPosPA c i hn h
    have eqv:(i.val-1)+1=i.val:=(Nat.add_comm _ _).trans (feAddSubCF hp)
    exact eqv ▸ feStrict (fmBase c) (i.val-1)
end Peanlib.ScopeListSum

universe u v

namespace Peanlib.ScopeListSum
theorem scopeExact_fin_rotate_mod_3943e52fbcd81fd4 : ∀ {n:Nat} (i:Fin n),(feRotateEquivCF (fmBase Replay.exportedNegative) n).toFun i=Fin.add i (feOneCF i) := by
  intro n i
  have cert : FMCert := Replay.exportedNegative
  exact feRotAddOnePA cert i

theorem scopeExact_fin_rotate_mod_a049d0b63dd95291 : ∀ {n:Nat} (i:Fin (n+1)),(feRotateEquivCF (fmBase Replay.exportedNegative) (n+1)).toFun i=Fin.add i (feOneCF i) := by
  intro n i
  have cert : FMCert := Replay.exportedNegative
  exact feRotAddOnePA cert i

theorem scopeExact_fin_rotate_mod_a0979af2464ac6b4 : ∀ {n:Nat},(feRotateEquivCF (fmBase Replay.exportedNegative) (n+1)).toFun (feZeroCF (n+1) (Nat.zero_lt_succ n))=feOneCF (feZeroCF (n+1) (Nat.zero_lt_succ n)) := by
  intro n
  have cert : FMCert := Replay.exportedNegative
  exact feRotApplyZeroPA cert n

theorem scopeExact_fin_rotate_mod_89dc109e19846c27 : ∀ {n:Nat} (i:Fin n),(feRotateEquivCF (fmBase Replay.exportedNegative) n).invFun i=Fin.sub i (feOneCF i) := by
  intro n i
  have cert : FMCert := Replay.exportedNegative
  exact feRotSubOnePA cert i

theorem scopeExact_fin_rotate_mod_856fcde81d0bbc01 : ∀ {n:Nat} [NeZero n] (i:Fin n),(feRotateEquivCF (fmBase Replay.exportedNegative) n).invFun i=Fin.sub i (feOneCF i) := by
  intro n inst i
  have cert : FMCert := Replay.exportedNegative
  exact feRotSubOnePA cert i

theorem scopeExact_fin_rotate_mod_fe51e09ff0efa7a1 : ∀ {n:Nat} [NeZero n] {i:Fin n},i≠feZeroCF n (Nat.pos_of_ne_zero (NeZero.ne n)) → ((feRotateEquivCF (fmBase Replay.exportedNegative) n).invFun i).val=i.val-1 := by
  intro n inst i h
  have cert : FMCert := Replay.exportedNegative
  exact feRotSymmNonzeroPA cert i (Nat.pos_of_ne_zero (NeZero.ne n)) h

theorem scopeExact_fin_rotate_mod_2d59f240758bb7d2 : ∀ {n:Nat} [NeZero n] (i:Fin n),((feRotateEquivCF (fmBase Replay.exportedNegative) n).invFun i).val<i.val ↔ i≠feZeroCF n (Nat.pos_of_ne_zero (NeZero.ne n)) := by
  intro n inst i
  have cert : FMCert := Replay.exportedNegative
  exact feRotSymmLtPA cert i (Nat.pos_of_ne_zero (NeZero.ne n))

theorem scopeExact_fin_rotate_mod_0ee05e43d85ae5c0 : ∀ {n:Nat} [NeZero n] (i:Fin n),i.val<((feRotateEquivCF (fmBase Replay.exportedNegative) n).toFun i).val ↔ i≠ -feOneCF i := by
  intro n inst i
  have cert : FMCert := Replay.exportedNegative
  exact feRotNegLastIffPA cert i

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_3943e52fbcd81fd4
#print axioms Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_a049d0b63dd95291
#print axioms Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_a0979af2464ac6b4
#print axioms Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_89dc109e19846c27
#print axioms Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_856fcde81d0bbc01
#print axioms Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_fe51e09ff0efa7a1
#print axioms Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_2d59f240758bb7d2
#print axioms Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_0ee05e43d85ae5c0

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finRotate_apply
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_3943e52fbcd81fd4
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_3943e52fbcd81fd4

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finRotate_succ_apply
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_a049d0b63dd95291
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_a049d0b63dd95291

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finRotate_apply_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_a0979af2464ac6b4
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_a0979af2464ac6b4

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finRotate_symm_apply
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_89dc109e19846c27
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_89dc109e19846c27

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finRotate_succ_symm_apply
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_856fcde81d0bbc01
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_856fcde81d0bbc01

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `coe_finRotate_symm_of_ne_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_fe51e09ff0efa7a1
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_fe51e09ff0efa7a1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finRotate_symm_lt_iff_ne_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_2d59f240758bb7d2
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_2d59f240758bb7d2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `lt_finRotate_iff_ne_neg_one
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_0ee05e43d85ae5c0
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_rotate_mod_0ee05e43d85ae5c0
