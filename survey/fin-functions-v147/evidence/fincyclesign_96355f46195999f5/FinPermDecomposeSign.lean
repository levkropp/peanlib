import FinPermSignClean
import FinPermDecomposeFull
namespace Peanlib.FinPermDecomposeSign
open Peanlib.Compare Peanlib.FinPermSignCF Peanlib.FinPermDecomposeCF Peanlib.FinPermDecomposeFull
set_option linter.unusedVariables false
abbrev SwapG2 (a b r y : Nat) :=
  nPair (r = a → y = b) (nPair ((r ≠ a) → (r = b) → y = a) ((r ≠ a) → (r ≠ b) → y = r))
abbrev ShiftLaw := ∀ a b r y z : Nat, SwapG2 a b r y → SwapG2 a.succ b.succ r.succ z → z = y.succ
abbrev Cert := nPair Peanlib.FinPermDecomposeExact.Cert ShiftLaw
private theorem base (c:Cert) : Peanlib.FinPermDecomposeExact.Cert := fun no=>c (fun law _=>law no)
private theorem unitEqCF (a b:UnitCF) (hv:a.val=b.val) (hi:a.inv=b.inv) : a=b := by
  cases a; cases b; cases hv; cases hi; rfl
private theorem mulUnitProof (a b c d:Int) (hab:Int.mul a b=1) (hcd:Int.mul c d=1) :
    Int.mul (Int.mul a c) (Int.mul d b)=1 :=
  (intMulAssoc _ _ _).trans ((congrArg (Int.mul a) (intMulAssoc c d b).symm).trans
    ((congrArg (fun z=>Int.mul a (Int.mul z b)) hcd).trans ((congrArg (Int.mul a) (Int.one_mul b)).trans hab)))
def unitMulCF (a b:UnitCF) : UnitCF :=
  ⟨Int.mul a.val b.val,Int.mul b.inv a.inv,
    mulUnitProof a.val a.inv b.val b.inv a.val_inv b.val_inv,
    mulUnitProof b.inv b.val a.inv a.val b.inv_val a.inv_val⟩
def unitMulRaw (a b:Intˣ) : Intˣ := a*b
private theorem unitOneMul (a:UnitCF) : unitMulCF unitOneCF a=a :=
  unitEqCF _ _ (Int.one_mul a.val) (intMulOne a.inv)
private theorem unitNegOneMul (a:UnitCF) : unitMulCF (unitNegCF unitOneCF) a=unitNegCF a :=
  unitEqCF _ _ ((intNegMul 1 a.val).trans (congrArg Int.neg (Int.one_mul a.val)))
    ((intMulNeg a.inv 1).trans (congrArg Int.neg (intMulOne a.inv)))
theorem swapGraphCF {n:Nat} (a b r:Fin n) : SwapG2 a.val b.val r.val (swapCoreCF a b r).val := by
  unfold swapCoreCF
  by_cases h:r=a
  · subst r
    rw [if_pos rfl]
    intro deny
    exact deny (fun _=>rfl) (fun rest=>rest (fun hn _=>(hn rfl).elim) (fun hn _=>(hn rfl).elim))
  · rw [if_neg h]
    have hn : r.val ≠ a.val := fun e=>h (Fin.eq_of_val_eq e)
    by_cases e:r=b
    · rw [if_pos e]
      intro deny
      exact deny (fun he=>(hn he).elim) (fun rest=>rest (fun _ _=>rfl) (fun _ ne=>(ne (congrArg Fin.val e)).elim))
    · rw [if_neg e]
      intro deny
      exact deny (fun he=>(hn he).elim) (fun rest=>rest (fun _ he=>(e (Fin.eq_of_val_eq he)).elim) (fun _ _=>rfl))
theorem swapShift (c:Cert) {n:Nat} (a b r:Fin n) :
    swapCoreCF a.succ b.succ r.succ=(swapCoreCF a b r).succ := by
  apply Fin.eq_of_val_eq
  apply Decidable.byContradiction
  intro no
  exact c (fun _ law=>no (law a.val b.val r.val _ _ (swapGraphCF a b r) (swapGraphCF a.succ b.succ r.succ)))
abbrev LiftRel {n:Nat} (f:Equiv.Perm (Fin (n+1))) (e:Equiv.Perm (Fin n)) :=
  ∀ x:Fin n, f.toFun x.succ=(e.toFun x).succ
private theorem shiftSwapMul (c:Cert) {n:Nat} {f:Equiv.Perm (Fin (n+1))} {e:Equiv.Perm (Fin n)} (rel:LiftRel f e) (x:Fin n) :
    LiftRel (mulPermCF (swapPermCF x.succ (f.toFun x.succ)) f)
      (mulPermCF (swapPermCF x (e.toFun x)) e) := by
  intro z
  change swapCoreCF x.succ (f.toFun x.succ) (f.toFun z.succ) = (swapCoreCF x (e.toFun x) (e.toFun z)).succ
  rw [rel x,rel z]
  exact swapShift c x (e.toFun x) (e.toFun z)
private theorem signAuxLift (c:Cert) {n:Nat} (l:List (Fin n)) (f:Equiv.Perm (Fin (n+1))) (e:Equiv.Perm (Fin n)) (rel:LiftRel f e) :
    signAuxCF (l.map Fin.succ) f=signAuxCF l e := by
  induction l generalizing f e with
  | nil => rfl
  | cons x xs ih =>
    change (if x.succ=f.toFun x.succ then signAuxCF (xs.map Fin.succ) f else
        unitNegCF (signAuxCF (xs.map Fin.succ) (mulPermCF (swapPermCF x.succ (f.toFun x.succ)) f))) =
      (if x=e.toFun x then signAuxCF xs e else unitNegCF (signAuxCF xs (mulPermCF (swapPermCF x (e.toFun x)) e)))
    by_cases h:x=e.toFun x
    · have hs : x.succ=f.toFun x.succ := (congrArg Fin.succ h).trans (rel x).symm
      rw [if_pos hs,if_pos h]
      exact ih f e rel
    · have hs : x.succ ≠ f.toFun x.succ := by
        intro q
        exact h (Fin.eq_of_val_eq (Nat.succ.inj (congrArg Fin.val (q.trans (rel x)))))
      rw [if_neg hs,if_neg h]
      exact congrArg unitNegCF (ih _ _ (shiftSwapMul c rel x))
private theorem rangeLoopSucc (n i:Nat) (h:i ≤ n) (xs:List (Fin n)) :
    Fin.foldr.loop (n+1) (fun k l=>k::l) (i+1) (Nat.succ_le_succ h) (xs.map Fin.succ)=
      zeroAtCF n :: (Fin.foldr.loop n (fun k l=>k::l) i h xs).map Fin.succ := by
  induction i generalizing xs with
  | zero => rfl
  | succ i ih =>
    exact ih (Nat.le_of_succ_le h) (⟨i,h⟩::xs)
theorem finRangeSuccCF (n:Nat) : List.finRange (n+1)=zeroAtCF n::(List.finRange n).map Fin.succ :=
  rangeLoopSucc n n (Nat.le_refl n) []
private theorem swapSelfCF {n:Nat} (a r:Fin n) : swapCoreCF a a r=r := by
  unfold swapCoreCF
  by_cases h:r=a
  · rw [if_pos h]; exact h.symm
  · rw [if_neg h,if_neg h]
theorem decomposeSign (c:Cert) {n:Nat} (p:Fin (n+1)) (e:Equiv.Perm (Fin n)) :
    signCF (decompPermCF p e)=unitMulCF (if p=zeroAtCF n then unitOneCF else unitNegCF unitOneCF) (signCF e) := by
  let f := decompPermCF p e
  have hz : f.toFun (zeroAtCF n)=p := Peanlib.FinPermDecomposeExact.atZero (base c) p e
  have hs (x:Fin n) : f.toFun x.succ=swapCoreCF (zeroAtCF n) p (e.toFun x).succ :=
    Peanlib.FinPermDecomposeExact.atSucc (base c) e p x
  change signAuxCF (List.finRange (n+1)) f=_
  rw [finRangeSuccCF]
  change (if zeroAtCF n=f.toFun (zeroAtCF n) then signAuxCF ((List.finRange n).map Fin.succ) f else
    unitNegCF (signAuxCF ((List.finRange n).map Fin.succ) (mulPermCF (swapPermCF (zeroAtCF n) (f.toFun (zeroAtCF n))) f)))=_
  by_cases hp:p=zeroAtCF n
  · have hzero : zeroAtCF n=f.toFun (zeroAtCF n) := hp.symm.trans hz.symm
    rw [if_pos hzero,if_pos hp]
    have rel : LiftRel f e := by
      intro x
      rw [hs x,hp,swapSelfCF]
    exact (signAuxLift c (List.finRange n) f e rel).trans (unitOneMul _).symm
  · have hzero : zeroAtCF n ≠ f.toFun (zeroAtCF n) := fun h=>hp (hz.symm.trans h.symm)
    rw [if_neg hzero,if_neg hp]
    let f' := mulPermCF (swapPermCF (zeroAtCF n) (f.toFun (zeroAtCF n))) f
    have rel : LiftRel f' e := by
      intro x
      change swapCoreCF (zeroAtCF n) (f.toFun (zeroAtCF n)) (f.toFun x.succ)=(e.toFun x).succ
      rw [hz,hs x]
      exact swapInvCF _ _ _
    exact (congrArg unitNegCF (signAuxLift c (List.finRange n) f' e rel)).trans (unitNegOneMul _).symm
end Peanlib.FinPermDecomposeSign
#print axioms Peanlib.FinPermDecomposeSign.unitMulCF
#print axioms Peanlib.FinPermDecomposeSign.swapShift
#print axioms Peanlib.FinPermDecomposeSign.finRangeSuccCF
#print axioms Peanlib.FinPermDecomposeSign.decomposeSign
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.FinPermDecomposeSign.unitMulRaw) (mkConst `Peanlib.FinPermDecomposeSign.unitMulCF) | throwError "native Int unit multiplication mismatch"
  IO.println "kernel native Int unit multiplication identity"