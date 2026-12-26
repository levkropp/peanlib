import ExactCarryCount
import ExactFactorialFactorization
import KummerChoosePure
import KummerValExact
import Mathlib.Data.Nat.Choose.Factorization
namespace Peanlib.KummerExact
open Peanlib.LegendreExact Peanlib.FactorialFactorizationExact Peanlib.KummerCarryExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

abbrev chooseNat := KummerChoose.Compare.chooseNat
-- The exact checked PA components use namespace-isolated definitions of
-- the same native factorial and valuation. Kernel conversion reconciles
-- these; no original Mathlib source theorem is imported as a proof.
open Lean Elab Command in
run_cmd liftTermElabM do
  let t ← Elab.Term.elabType (← `(∀ n k:Nat, k≤n →
      chooseNat n k * cleanFac k * cleanFac (n-k)=cleanFac n))
  let t ← instantiateMVars t
  addDecl (.thmDecl {name := `Peanlib.KummerExact.chooseFacUnified,levelParams := [],type := t, value := mkConst `KummerChoose.Checked.nat_choose_mul_factorial_mul_factorial.original})
  let u ← Elab.Term.elabType (← `(∀ n:Nat, cleanFac n≠0))
  let u ← instantiateMVars u
  addDecl (.thmDecl {name := `Peanlib.KummerExact.facNonzeroUnified,levelParams := [],type := u, value := mkConst `KummerChoose.Checked.nat_factorial_ne_zero.original})
  let v ← Elab.Term.elabType (← `(∀ {p a b:Nat} [Fact (cleanPrime p)], a≠0 → b≠0 →
      cleanVal p (a*b)=cleanVal p a+cleanVal p b))
  let v ← instantiateMVars v
  addDecl (.thmDecl {name := `Peanlib.KummerExact.valMulUnified,levelParams := [],type := v, value := mkConst `KummerVal.StructuralExtra.exact})

theorem floorMono (p k n:Nat) (hp:1<p) (hkn:k≤n) :
    DigitLenPA.Compare.floorLog p k ≤ DigitLenPA.Compare.floorLog p n := by
  by_cases hk:k=0
  · subst k; rw [DigitLenPA.Compare.floorZero];exact Nat.zero_le _
  · have hkp:=Nat.pos_of_ne_zero hk
    have hnp:=Nat.lt_of_lt_of_le hkp hkn
    have lo:Nat.pow p (DigitLenPA.Compare.floorLog p k)≤k :=
      (DigitLenPA.Compare.floorBounds hp hkp).1
    have hi:n<Nat.pow p (DigitLenPA.Compare.floorLog p n).succ :=
      (DigitLenPA.Compare.floorBounds hp hnp).2
    apply Nat.le_of_not_gt
    intro bad
    have mon:=powMonoCF p (Nat.le_of_lt hp) bad
    exact Nat.not_lt_of_ge (Nat.le_trans mon (Nat.le_trans lo hkn)) hi

theorem readSubCF (n k:Nat) (h:k≤n) : k+(n-k)=n := by
  obtain ⟨d,hd⟩:=Nat.le.dest h
  exact (congrArg (k+·) (ValMulPA.Compare.readSub hd)).symm.trans hd

theorem valChoose (p n k b:Nat) (hp:cleanPrime p) (hnb:DigitLenPA.Compare.floorLog p (n+k)<b) :
    cleanVal p (chooseNat (n+k) k)=carryCount p k n b := by
  let hpFact : Fact (cleanPrime p) := ⟨hp⟩
  have hp1:=ValMulPA.MathlibView.lower p hp
  have hp0:=Nat.lt_trans (Nat.succ_pos 0) hp1
  have kn:k≤n+k:=Nat.le_add_left _ _
  have nn:n≤n+k:=Nat.le_add_right _ _
  have hbK:=Nat.lt_of_le_of_lt (floorMono p k (n+k) hp1 kn) hnb
  have hbN:=Nat.lt_of_le_of_lt (floorMono p n (n+k) hp1 nn) hnb
  let C:=chooseNat (n+k) k
  let FK:=cleanFac k
  let FN:=cleanFac n
  let FT:=cleanFac (n+k)
  have Cpos:0<C := KummerChoose.Checked.nat_choose_pos.original _ _ kn
  have C0:C≠0:=fun e=>Nat.not_lt_zero _ (e ▸ Cpos)
  have FK0:FK≠0:=facNonzeroUnified k
  have FN0:FN≠0:=facNonzeroUnified n
  have CFK0:C*FK≠0:=fun e=>Nat.not_lt_zero _ (e ▸ Nat.mul_pos Cpos (Nat.pos_of_ne_zero FK0))
  have subEq:(n+k)-k=n:= (ValMulPA.Compare.readSub (Nat.add_comm k n)).symm
  have facEq:C*FK*FN=FT:=by
    have h:=chooseFacUnified (n+k) k kn
    exact (congrArg (fun t:Nat=>C*FK*cleanFac t) subEq.symm).trans h
  have valEq : cleanVal p FT=(cleanVal p C+cleanVal p FK)+cleanVal p FN :=
    (congrArg (cleanVal p) facEq.symm).trans
      ((@valMulUnified p (C*FK) FN hpFact CFK0 FN0).trans
        (congrArg (fun v:Nat=>v+cleanVal p FN) (@valMulUnified p C FK hpFact C0 FK0)))
  have ht:=@Peanlib.LegendreExact.padicValNat_factorial p (n+k) b hpFact hnb
  have hk:=@Peanlib.LegendreExact.padicValNat_factorial p k b hpFact hbK
  have hn:=@Peanlib.LegendreExact.padicValNat_factorial p n b hpFact hbN
  have carry:(cleanVal p C+cleanVal p FK)+cleanVal p FN =
    (cleanVal p FK+cleanVal p FN)+carryCount p k n b := by
    calc
      _=cleanVal p FT:=valEq.symm
      _=cleanIcoSum p (n+k) b:=ht
      _=cleanIcoSum p (k+n) b:=congrArg (fun t:Nat=>cleanIcoSum p t b) (Nat.add_comm n k)
      _=(cleanIcoSum p k b+cleanIcoSum p n b)+carryCount p k n b:=auxSum p k n b hp0
      _=(cleanVal p FK+cleanVal p FN)+carryCount p k n b:=congrArg
            (fun t:Nat=>t+carryCount p k n b) (congrArg₂ Nat.add hk.symm hn.symm)
  have same : (cleanVal p FK+cleanVal p FN)+cleanVal p C =
      (cleanVal p FK+cleanVal p FN)+carryCount p k n b :=
    (Nat.add_comm _ _).trans ((Nat.add_assoc _ _ _).symm.trans carry)
  exact Nat.le_antisymm (ValMulPA.Compare.cancelAdd (Nat.le_of_eq same)) (ValMulPA.Compare.cancelAdd (Nat.le_of_eq same.symm))

theorem factorization_choose' {p n k b:Nat} (hp:cleanPrime p) (hnb:DigitLenPA.Compare.floorLog p (n+k)<b) :
    scalarFactor (chooseNat (n+k) k) p=carryCount p k n b :=
  (scalarFactorEq _ _ hp).trans (valChoose p n k b hp hnb)

theorem factorization_choose {p n k b:Nat} (hp:cleanPrime p) (hkn:k≤n) (hnb:DigitLenPA.Compare.floorLog p n<b) :
    scalarFactor (chooseNat n k) p=carryCount p k (n-k) b := by
  have e:(n-k)+k=n:=(Nat.add_comm _ _).trans (readSubCF n k hkn)
  have bound:DigitLenPA.Compare.floorLog p ((n-k)+k)<b :=
    Eq.mp (congrArg (fun t:Nat=>DigitLenPA.Compare.floorLog p t<b) e.symm) hnb
  exact (congrArg (fun t:Nat=>scalarFactor (chooseNat t k) p) e.symm).trans
    (factorization_choose' (n:=n-k) hp bound)

end Peanlib.KummerExact
#print axioms Peanlib.KummerExact.chooseFacUnified
#print axioms Peanlib.KummerExact.facNonzeroUnified
#print axioms Peanlib.KummerExact.valMulUnified
#print axioms Peanlib.KummerExact.floorMono
#print axioms Peanlib.KummerExact.valChoose
#print axioms Peanlib.KummerExact.factorization_choose'
#print axioms Peanlib.KummerExact.factorization_choose
