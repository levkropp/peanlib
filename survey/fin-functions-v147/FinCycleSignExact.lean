import FinPermDecomposeSign
import FinRotateOrbitExact
namespace Peanlib.FinCycleSignExact
open Peanlib.Compare Peanlib.FinPermSignCF Peanlib.FinPermDecomposeSign Peanlib.CycleRangeCF Peanlib.CycleRangeExact Peanlib.CycleIntervalCF Peanlib.CycleOrbitCF Peanlib.FinRotateOrbitExact
set_option linter.unusedVariables false
abbrev CycG (l r k y:Nat) := nPair (nle k.succ l → y=k)
  (nPair (nle r.succ k → y=k) (nPair (nle l k → nle k.succ r → y=k.succ) (nle l r → k=r → y=l)))
abbrev SubG (r l d:Nat) := nPair (nle l r→l+d=r) (nle r l→d=0)
abbrev FixLaw := ∀ l r k y z:Nat, nle l.succ r→CycG l r k y→SwapG2 l l.succ y z→CycG l.succ r k z
abbrev IdleLaw := ∀ l r k y:Nat, nle r l→CycG l r k y→y=k
abbrev IdleShiftLaw := ∀ l r k y:Nat, nle r l→CycG l r k y→CycG l.succ r k y
abbrev DecLaw := ∀ l r d e:Nat, SubG r l d→SubG r l.succ e→nle l.succ r→d=e.succ
abbrev ZeroLaw := ∀ l r d:Nat, SubG r l d→nle r l→d=0
abbrev Cert := nPair Peanlib.CycleIntervalExact.Cert3 (nPair FixLaw (nPair IdleLaw (nPair IdleShiftLaw (nPair DecLaw ZeroLaw))))
private theorem base (c:Cert) : Peanlib.CycleIntervalExact.Cert3 := fun no=>c (fun law _=>law no)
private theorem unitEqCF (a b:UnitCF) (hv:a.val=b.val) (hi:a.inv=b.inv) : a=b := by
  cases a; cases b; cases hv; cases hi; rfl
private theorem powSignCases (n:Nat) : Int.pow (-1) n=1 ∨ Int.pow (-1) n=(-1) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [intPowSucc]
    cases ih with
    | inl h => rw [h]; exact Or.inr rfl
    | inr h => rw [h]; exact Or.inl rfl
private theorem powSignSq (n:Nat) : Int.mul (Int.pow (-1) n) (Int.pow (-1) n)=1 := by
  cases powSignCases n with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; rfl
def signPowCF (n:Nat) : UnitCF := ⟨Int.pow (-1) n,Int.pow (-1) n,powSignSq n,powSignSq n⟩
def signPowRaw (n:Nat) : Intˣ := (-1)^n
private theorem signPowStep (n:Nat) : unitNegCF (signPowCF n)=signPowCF n.succ := by
  have e : Int.pow (-1) n.succ=Int.neg (Int.pow (-1) n) :=
    (intPowSucc (-1) n).trans ((intMulNeg (Int.pow (-1) n) 1).trans (congrArg Int.neg (intMulOne _)))
  exact unitEqCF _ _ e.symm e.symm
private theorem subZero (c:Cert) {l r:Nat} (h:r ≤ l) : r-l=0 := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ law=>no (law l r _ ((nsubIff _ _ _).mpr rfl) ((nleIff _ _).mpr h)))))))
private theorem subDec (c:Cert) {l r:Nat} (h:l < r) : r-l=(r-l.succ).succ := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun law _=>no (law l r _ _ ((nsubIff _ _ _).mpr rfl) ((nsubIff _ _ _).mpr rfl) ((nltIff _ _).mpr h)))))))
private theorem cycLow {l r k y:Nat} (g:CycG l r k y) (h:k < l) : y=k := by
  apply Decidable.byContradiction
  intro no
  exact g (fun law _=>no (law ((nltIff _ _).mpr h)))
private theorem cycMid {l r k y:Nat} (g:CycG l r k y) (h1:l ≤ k) (h2:k < r) : y=k.succ := by
  apply Decidable.byContradiction
  intro no
  exact g (fun _ t=>t (fun _ t=>t (fun law _=>no (law ((nleIff _ _).mpr h1) ((nltIff _ _).mpr h2)))))
abbrev CycSpec {n:Nat} (l r:Nat) (f:Equiv.Perm (Fin n)) := ∀ x:Fin n, CycG l r x.val (f.toFun x).val
private theorem shiftedSpec (c:Cert) {n:Nat} {l r:Nat} (f:Equiv.Perm (Fin n)) (h:l < r) (x:Fin n) (hx:x.val=l) (spec:CycSpec l r f) :
    CycSpec l.succ r (mulPermCF (swapPermCF x (f.toFun x)) f) := by
  have hlo : l ≤ x.val := Nat.le_of_eq hx.symm
  have hhi : x.val < r := hx.symm ▸ h
  have e := (cycMid (spec x) hlo hhi).trans (congrArg Nat.succ hx)
  intro k
  have g : SwapG2 l l.succ (f.toFun k).val (swapCoreCF x (f.toFun x) (f.toFun k)).val := by
    have g0 := swapGraphCF x (f.toFun x) (f.toFun k)
    rw [hx,e] at g0
    exact g0
  intro deny
  exact c (fun _ t=>t (fun law _=>law l r k.val _ _ ((nltIff _ _).mpr h) (spec k) g deny))
private theorem idleVal (c:Cert) {n:Nat} {l r:Nat} (f:Equiv.Perm (Fin n)) (h:r ≤ l) (spec:CycSpec l r f) (x:Fin n) : (f.toFun x).val=x.val := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ t=>t (fun _ t=>t (fun law _=>no (law l r x.val _ ((nleIff _ _).mpr h) (spec x)))))
private theorem idleShiftSpec (c:Cert) {n:Nat} {l r:Nat} (f:Equiv.Perm (Fin n)) (h:r ≤ l) (spec:CycSpec l r f) :
    CycSpec l.succ r f := by
  intro x deny
  exact c (fun _ t=>t (fun _ t=>t (fun _ t=>t (fun law _=>law l r x.val _ ((nleIff _ _).mpr h) (spec x) deny))))
inductive AscRange {n:Nat} : Nat→List (Fin n)→Prop where
  | nil : AscRange n []
  | cons (a:Fin n) (xs:List (Fin n)) : AscRange a.val.succ xs→AscRange a.val (a::xs)
private theorem loopAsc (n i:Nat) (hi:i ≤ n) (xs:List (Fin n)) (h:AscRange i xs) :
    AscRange 0 (Fin.foldr.loop n (fun k l=>k::l) i hi xs) := by
  induction i generalizing xs with
  | zero => exact h
  | succ i ih => exact ih (Nat.le_of_succ_le hi) (⟨i,hi⟩::xs) (.cons ⟨i,hi⟩ xs h)
theorem finRangeAsc (n:Nat) : AscRange 0 (List.finRange n) := loopAsc n n (Nat.le_refl n) [] .nil
theorem signSuffix (c:Cert) {n k:Nat} {xs:List (Fin n)} (asc:AscRange k xs) (f:Equiv.Perm (Fin n)) (l r:Nat) (hk:k ≤ l) (hr:r < n) (spec:CycSpec l r f) :
    signAuxCF xs f=signPowCF (r-l) := by
  induction asc generalizing f l r with
  | nil =>
    have e := subZero c (Nat.le_trans (Nat.le_of_lt hr) hk)
    rw [e]; rfl
  | cons x xs tail ih =>
    change (if x=f.toFun x then signAuxCF xs f else unitNegCF (signAuxCF xs (mulPermCF (swapPermCF x (f.toFun x)) f)))=_
    by_cases hpre:x.val < l
    · have ev : x=f.toFun x := Fin.eq_of_val_eq (cycLow (spec x) hpre).symm
      rw [if_pos ev]
      exact ih f l r (Nat.succ_le_of_lt hpre) hr spec
    · have e : x.val=l := Nat.le_antisymm hk (Nat.le_of_not_lt hpre)
      by_cases hmr:l < r
      · have hv := cycMid (spec x) (Nat.le_of_eq e.symm) (e.symm ▸ hmr)
        have ne : x ≠ f.toFun x := fun q=>Nat.succ_ne_self _ (hv.symm.trans (congrArg Fin.val q).symm)
        rw [if_neg ne]
        let f' := mulPermCF (swapPermCF x (f.toFun x)) f
        have hshift : x.val.succ ≤ l.succ := Nat.succ_le_succ (Nat.le_of_eq e)
        have sub := ih f' l.succ r hshift hr (shiftedSpec c f hmr x e spec)
        exact ((congrArg unitNegCF sub).trans (signPowStep _)).trans (congrArg signPowCF (subDec c hmr).symm)
      · have hge := Nat.le_of_not_lt hmr
        have ev : x=f.toFun x := Fin.eq_of_val_eq (idleVal c f hge spec x).symm
        rw [if_pos ev]
        have hshift : x.val.succ ≤ l.succ := Nat.succ_le_succ (Nat.le_of_eq e)
        have sub := ih f l.succ r hshift hr (idleShiftSpec c f hge spec)
        exact sub.trans (congrArg signPowCF ((subZero c (Nat.le_trans hge (Nat.le_succ l))).trans (subZero c hge).symm))
theorem signSpec (c:Cert) {n:Nat} (f:Equiv.Perm (Fin n)) (l r:Nat) (hr:r < n) (spec:CycSpec l r f) :
    signCF f=signPowCF (r-l) := signSuffix c (finRangeAsc n) f l r (Nat.zero_le _) hr spec
theorem rangeSpec (c:Cert) {n:Nat} (i:Fin n) : CycSpec 0 i.val (cyclePermCF i) := by
  let rc := Peanlib.CycleIntervalExact.base (base c)
  intro k deny
  apply deny
  · intro bad
    exact False.elim (Nat.not_lt_zero _ ((nltIff _ _).mp bad))
  · intro rest
    apply rest
    · intro h
      exact congrArg Fin.val (Peanlib.CycleRangeExact.gt rc ((nltIff _ _).mp h))
    · intro last
      apply last
      · intro _ h
        exact Peanlib.CycleRangeExact.coeLt rc ((nltIff _ _).mp h)
      · intro _ he
        have e : k=i := Fin.eq_of_val_eq he
        subst k
        exact (congrArg Fin.val (Peanlib.CycleRangeExact.self rc i)).trans (zeroVal rc i)
theorem intervalSpec (c:Cert) {n:Nat} (i j:Fin n) : CycSpec i.val j.val (intervalPermCF i j) := by
  intro k deny
  apply deny
  · intro h
    exact congrArg Fin.val (Peanlib.CycleIntervalExact.ofLt (base c) (j:=j) ((nltIff _ _).mp h))
  · intro rest
    apply rest
    · intro h
      exact congrArg Fin.val (Peanlib.CycleIntervalExact.ofGt (base c) (i:=i) ((nltIff _ _).mp h))
    · intro last
      apply last
      · intro hlo hhi
        have h := Peanlib.CycleIntervalExact.ofGeLt (base c) (i:=i) (j:=j) (k:=k) ((nleIff _ _).mp hlo) ((nltIff _ _).mp hhi)
        exact (congrArg Fin.val h).trans (addVal (Peanlib.CycleIntervalExact.base (base c)) ((nltIff _ _).mp hhi))
      · intro hlo he
        have e : k=j := Fin.eq_of_val_eq he
        subst k
        exact congrArg Fin.val (Peanlib.CycleIntervalExact.ofLast (base c) ((nleIff _ _).mp hlo))
theorem rotateSpec (c:Cert) (n:Nat) : CycSpec 0 n (rotatePermCF (n+1)) := by
  intro k
  change CycG 0 n k.val (rotateFwdCF k).val
  rw [rotateFwdLastCF]
  exact rangeSpec c (Fin.last n) k
theorem rangeSign (c:Cert) {n:Nat} (i:Fin n) : signCF (cyclePermCF i)=signPowCF i.val :=
  signSpec c (cyclePermCF i) 0 i.val i.isLt (rangeSpec c i)
theorem intervalSign (c:Cert) {n:Nat} (i j:Fin n) : signCF (intervalPermCF i j)=signPowCF (j.val-i.val) :=
  signSpec c (intervalPermCF i j) i.val j.val j.isLt (intervalSpec c i j)
theorem intervalSignEq (c:Cert) {n:Nat} (i:Fin n) : signCF (intervalPermCF i i)=unitOneCF := by
  rw [intervalSign c,subZero c (Nat.le_refl _)]
  rfl
theorem intervalSignGe (c:Cert) {n:Nat} {i j:Fin n} (h:i.val≤j.val) : signCF (intervalPermCF j i)=unitOneCF := by
  rw [intervalSign c,subZero c h]
  rfl
theorem rotateSign (c:Cert) (n:Nat) : signCF (rotatePermCF n)=signPowCF (n-1) := by
  cases n with
  | zero => rfl
  | succ n => exact signSpec c (rotatePermCF (n+1)) 0 n (Nat.lt_succ_self _) (rotateSpec c n)
end Peanlib.FinCycleSignExact
#print axioms Peanlib.FinCycleSignExact.signPowCF
#print axioms Peanlib.FinCycleSignExact.signSuffix
#print axioms Peanlib.FinCycleSignExact.signSpec
#print axioms Peanlib.FinCycleSignExact.rangeSign
#print axioms Peanlib.FinCycleSignExact.intervalSign
#print axioms Peanlib.FinCycleSignExact.intervalSignEq
#print axioms Peanlib.FinCycleSignExact.intervalSignGe
#print axioms Peanlib.FinCycleSignExact.rotateSign
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Peanlib.FinCycleSignExact.signPowRaw) (mkConst `Peanlib.FinCycleSignExact.signPowCF) | throwError "actual native sign power mismatch"
  IO.println "kernel native integer Unit sign power identity"