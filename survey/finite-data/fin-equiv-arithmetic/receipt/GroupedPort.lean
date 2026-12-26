import Lean.Util.CollectAxioms
import Mathlib.Logic.Equiv.Fin.Basic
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

universe u v

namespace Peanlib.ScopeListSum
theorem scopeExact_fin_equiv_f970c33ec2504419 : ∀ {m n:Nat} (i:Fin m),(finSumEquivCF Replay.exportedNegative m n).toFun (Sum.inl i)=Fin.castAdd n i := by
  intro m n i
  have cert : FECert := Replay.exportedNegative
  exact feForwardViaInv (finSumEquivCF Replay.exportedNegative m n) (Sum.inl i) (Fin.castAdd n i) (finSplitCastAddPA cert i)

theorem scopeExact_fin_equiv_e90a84147bc4782e : ∀ {m n:Nat} (i:Fin n),(finSumEquivCF Replay.exportedNegative m n).toFun (Sum.inr i)=Fin.natAdd m i := by
  intro m n i
  have cert : FECert := Replay.exportedNegative
  exact feForwardViaInv (finSumEquivCF Replay.exportedNegative m n) (Sum.inr i) (Fin.natAdd m i) (finSplitNatAddPA cert i)

theorem scopeExact_fin_equiv_61a1c3033515624e : ∀ {m n:Nat} (i:Fin m),(finSumEquivCF Replay.exportedNegative m n).invFun (Fin.castAdd n i)=Sum.inl i := by
  intro m n i
  have cert : FECert := Replay.exportedNegative
  exact finSplitCastAddPA cert i

theorem scopeExact_fin_equiv_3e4cab95174bc816 : ∀ {m:Nat} (i:Fin m),(finSumEquivCF Replay.exportedNegative m 1).invFun i.castSucc=Sum.inl i := by
  intro m i
  have cert : FECert := Replay.exportedNegative
  exact finSplitCastAddPA cert i

theorem scopeExact_fin_equiv_433724291d7eddd5 : ∀ {m n:Nat} (i:Fin n),(finSumEquivCF Replay.exportedNegative m n).invFun (Fin.natAdd m i)=Sum.inr i := by
  intro m n i
  have cert : FECert := Replay.exportedNegative
  exact finSplitNatAddPA cert i

theorem scopeExact_fin_equiv_25804b8084a1502f : ∀ {n:Nat},(finSumEquivCF Replay.exportedNegative n 1).invFun (Fin.last n)=Sum.inr ⟨0,Nat.zero_lt_succ 0⟩ := by
  intro n
  have cert : FECert := Replay.exportedNegative
  exact finSplitNatAddPA cert (⟨0,Nat.zero_lt_succ 0⟩:Fin 1)

theorem scopeExact_fin_equiv_421451de756ee043 : ∀ {n:Nat} (i:Fin n),(finNatEquivCF Replay.exportedNegative n).toFun (Sum.inl i)=i.val := by
  intro n i
  have cert : FECert := Replay.exportedNegative
  exact feForwardViaInv (finNatEquivCF Replay.exportedNegative n) (Sum.inl i) i.val (finNatSplitLtPA cert i.isLt)

theorem scopeExact_fin_equiv_bf9e4b44becf86b3 : ∀ {n:Nat} (i:Nat),(finNatEquivCF Replay.exportedNegative n).toFun (Sum.inr i)=n+i := by
  intro n i
  have cert : FECert := Replay.exportedNegative
  exact feForwardViaInv (finNatEquivCF Replay.exportedNegative n) (Sum.inr i) (n+i) ((finNatSplitGePA cert (feGe cert n i)).trans (congrArg Sum.inr (feUndoPA cert n i)))

theorem scopeExact_fin_equiv_de28c98ca0582564 : ∀ {n i:Nat} (h:i<n),(finNatEquivCF Replay.exportedNegative n).invFun i=Sum.inl ⟨i,h⟩ := by
  intro n i h
  have cert : FECert := Replay.exportedNegative
  exact finNatSplitLtPA cert h

theorem scopeExact_fin_equiv_7e3a60922c3d6ac1 : ∀ {n i:Nat},n≤i → (finNatEquivCF Replay.exportedNegative n).invFun i=Sum.inr (i-n) := by
  intro n i h
  have cert : FECert := Replay.exportedNegative
  exact finNatSplitGePA cert h

theorem scopeExact_fin_equiv_8d095ee713e7d20a : ∀ {n:Nat} (i:Fin n),(finNatEquivCF Replay.exportedNegative n).invFun i.val=Sum.inl i := by
  intro n i
  have cert : FECert := Replay.exportedNegative
  exact finNatSplitLtPA cert i.isLt

theorem scopeExact_fin_equiv_14f04df4bbda98a8 : ∀ {n:Nat} (i:Nat),(finNatEquivCF Replay.exportedNegative n).invFun (i+n)=Sum.inr i := by
  intro n i
  have cert : FECert := Replay.exportedNegative
  rw [Nat.add_comm i n]
  exact (finNatSplitGePA cert (feGe cert n i)).trans (congrArg Sum.inr (feUndoPA cert n i))

theorem scopeExact_fin_equiv_f779b5ae4235fed7 : ∀ {n:Nat} (i:Nat),(finNatEquivCF Replay.exportedNegative n).invFun (n+i)=Sum.inr i := by
  intro n i
  have cert : FECert := Replay.exportedNegative
  exact (finNatSplitGePA cert (feGe cert n i)).trans (congrArg Sum.inr (feUndoPA cert n i))

theorem scopeExact_fin_equiv_12960871bda55b8a : ∀ {n:Nat} (i:Nat),((finNatEquivCF Replay.exportedNegative n).invFun i).isLeft=decide (i<n) := by
  intro n i
  have cert : FECert := Replay.exportedNegative
  exact finNatIsLeftPA cert n i

theorem scopeExact_fin_equiv_c342f28d623583e3 : ∀ {n:Nat} (i:Nat),((finNatEquivCF Replay.exportedNegative n).invFun i).isRight=decide (n≤i) := by
  intro n i
  have cert : FECert := Replay.exportedNegative
  exact finNatIsRightPA cert n i

theorem scopeExact_fin_equiv_08d39c22305c2e86 : ∀ {m:Nat} (i:Fin m) (n:Nat),finFlipCF Replay.exportedNegative (Fin.castAdd n i)=Fin.natAdd n i := by
  intro m i n
  have cert : FECert := Replay.exportedNegative
  exact finFlipCastAddPA cert i

theorem scopeExact_fin_equiv_c38beb8f6335ba34 : ∀ {n:Nat} (i:Fin n) (m:Nat),finFlipCF Replay.exportedNegative (Fin.natAdd m i)=Fin.castAdd m i := by
  intro n i m
  have cert : FECert := Replay.exportedNegative
  exact finFlipNatAddPA cert i

theorem scopeExact_fin_equiv_ef3435752693ebd0 : ∀ {m n k:Nat} (_h:k<m) (hk:k<m+n) (hnk:n+k<n+m),finFlipCF Replay.exportedNegative (⟨k,hk⟩:Fin (m+n))=⟨n+k,hnk⟩ := by
  intro m n k h hk hnk
  have cert : FECert := Replay.exportedNegative
  exact finFlipCastAddPA cert (⟨k,h⟩:Fin m)

theorem scopeExact_fin_equiv_71cd9687b4fd9387 : ∀ {m n k:Nat} (h1:m≤k) (h2:k<m+n),finFlipCF Replay.exportedNegative (⟨k,h2⟩:Fin (m+n))=⟨k-m,feLeft Replay.exportedNegative (n:=m) (feDiff Replay.exportedNegative (feAddSubCF h1) h2)⟩ := by
  intro m n k h1 h2
  have cert : FECert := Replay.exportedNegative
  unfold finFlipCF
  rw [finSplitRightAtPA cert _ h1]
  rfl

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_f970c33ec2504419
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_e90a84147bc4782e
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_61a1c3033515624e
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_3e4cab95174bc816
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_433724291d7eddd5
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_25804b8084a1502f
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_421451de756ee043
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_bf9e4b44becf86b3
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_de28c98ca0582564
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_7e3a60922c3d6ac1
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_8d095ee713e7d20a
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_14f04df4bbda98a8
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_f779b5ae4235fed7
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_12960871bda55b8a
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_c342f28d623583e3
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_08d39c22305c2e86
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_c38beb8f6335ba34
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_ef3435752693ebd0
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_71cd9687b4fd9387

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finSumFinEquiv_apply_left
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_f970c33ec2504419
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_f970c33ec2504419

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finSumFinEquiv_apply_right
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_e90a84147bc4782e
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_e90a84147bc4782e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finSumFinEquiv_symm_apply_castAdd
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_61a1c3033515624e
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_61a1c3033515624e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finSumFinEquiv_symm_apply_castSucc
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_3e4cab95174bc816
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_3e4cab95174bc816

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finSumFinEquiv_symm_apply_natAdd
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_433724291d7eddd5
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_433724291d7eddd5

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finSumFinEquiv_symm_last
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_25804b8084a1502f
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_25804b8084a1502f

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finSumNatEquiv_apply_left
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_421451de756ee043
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_421451de756ee043

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finSumNatEquiv_apply_right
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_bf9e4b44becf86b3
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_bf9e4b44becf86b3

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finSumNatEquiv_symm_apply_of_lt
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_de28c98ca0582564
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_de28c98ca0582564

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finSumNatEquiv_symm_apply_of_ge
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_7e3a60922c3d6ac1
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_7e3a60922c3d6ac1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finSumNatEquiv_symm_apply_fin
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_8d095ee713e7d20a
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_8d095ee713e7d20a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finSumNatEquiv_symm_apply_add_left
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_14f04df4bbda98a8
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_14f04df4bbda98a8

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finSumNatEquiv_symm_apply_add_right
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_f779b5ae4235fed7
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_f779b5ae4235fed7

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `isLeft_finSumNatEquiv_symm_apply
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_12960871bda55b8a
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_12960871bda55b8a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `isRight_finSumNatEquiv_symm_apply
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_c342f28d623583e3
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_c342f28d623583e3

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finAddFlip_apply_castAdd
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_08d39c22305c2e86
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_08d39c22305c2e86

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finAddFlip_apply_natAdd
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_c38beb8f6335ba34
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_c38beb8f6335ba34

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finAddFlip_apply_mk_left
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_ef3435752693ebd0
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_ef3435752693ebd0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `finAddFlip_apply_mk_right
  let proof := `Peanlib.ScopeListSum.scopeExact_fin_equiv_71cd9687b4fd9387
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
#print axioms Peanlib.ScopeListSum.scopeExact_fin_equiv_71cd9687b4fd9387
