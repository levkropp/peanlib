import NativeGraphHost
import LLOmegaNativeGraphLinked
import LLOrderUniqueAux
import Lean.Util.CollectAxioms
namespace Peanlib.LLOrderSemantic
open Peanlib.ScopeListSum Peanlib.LLOmegaHost Peanlib.LLStrictOrderHost
set_option maxHeartbeats 512000000
set_option maxRecDepth 65536

abbrev TooSmall (q N:Nat) := ∀ t:Nat, NLt 0 t→NLt t N→PTrace q t 1 0→False
abbrev Coded := ∀ k e N m d q:Nat,LLPower k e→LLPower (k+2) N→m+1=N→LLSub m 2 d→LTrace m d k 0→Peanlib.LucasMinFac.MinFacGraph m q→NPair (PTrace q N 1 0) (TooSmall q N)
abbrev Raw := ∀ p:Nat, cleanLLZMod (p+2) ((p+2)-2)=llZZero (llQ (p+2)) → orderOf (LucasLehmer.ωUnit (p+2)) = Nat.pow 2 (p+2)
abbrev PowerUnique := ∀ n x y:Nat, LLPower n x→LLPower n y→x=y
abbrev ResidueBundle := NPair AppendLaw (NPair LLTraceUnique (NPair LLModulusPos (NPair LLModulusGe2 (NPair LLRemBound (NPair LLNegBound (NPair LLSmallRem (NPair LLModShift (NPair LLAddReduce (NPair LLSquareReduce (NPair LLPlainModTrace (NPair LLModulusGe3 LLRemUnique)))))))))))
abbrev MinBundle := NPair AppendLaw (NPair Peanlib.LucasMinFac.MinSearchLaws (NPair LLMinBig LLMinRem))

theorem readPair {P Q:Prop} (h:NPair P Q) : P∧Q := by
  classical
  constructor
  · by_contra no; exact h (fun p _=>no p)
  · by_contra no; exact h (fun _ q=>no q)
theorem readEx {P:Nat→Prop} (h:NEx P) : ∃ a,P a := by
  classical
  by_contra no; exact h (fun a ha=>no ⟨a,ha⟩)
structure Facts : Prop where
  app:AppendLaw
  lcUnique:LLTraceUnique
  ge2:LLModulusGe2
  small:LLSmallRem
  red:LLAddReduce
  ge3:LLModulusGe3
  rem:LLRemUnique
  search:Peanlib.LucasMinFac.MinSearchLaws
  minBig:LLMinBig
  graphUnique:UniqueLaw
  step:StepLaw
  self:SelfLaw
  powerUnique:PowerUnique
  minUnique:Peanlib.LucasMinFac.MinFacUnique

theorem facts : Facts := by
  have R : ResidueBundle := LLStrictNativeResidueLinked.exportedNegative
  obtain ⟨app,r⟩:=readPair R
  obtain ⟨uniq,r⟩:=readPair r
  obtain ⟨_pos,r⟩:=readPair r
  obtain ⟨ge2,r⟩:=readPair r
  obtain ⟨_bound,r⟩:=readPair r
  obtain ⟨_negBound,r⟩:=readPair r
  obtain ⟨small,r⟩:=readPair r
  obtain ⟨_shift,r⟩:=readPair r
  obtain ⟨red,r⟩:=readPair r
  obtain ⟨_sq,r⟩:=readPair r
  obtain ⟨_plain,r⟩:=readPair r
  obtain ⟨ge3,rem⟩:=readPair r
  have M : MinBundle := LLStrictNativeMinLinked.exportedNegative
  obtain ⟨_app,r⟩:=readPair M
  obtain ⟨search,r⟩:=readPair r
  obtain ⟨big,_rem⟩:=readPair r
  have G:NativeGraphLaw := LLOmegaNativeGraphLinked.exportedNegative
  obtain ⟨gu,r⟩:=readPair G
  obtain ⟨step,self⟩:=readPair r
  have U:NPair PowerUnique Peanlib.LucasMinFac.MinFacUnique := LLOrderUniqueAux.exportedNegative
  obtain ⟨pu,mu⟩:=readPair U
  exact ⟨app,uniq,ge2,small,red,ge3,rem,search,big,gu,step,self,pu,mu⟩

theorem residueFromTrace (f:Facts) (p:Nat) (tr:LTrace (llQ (p+2)) (llQ (p+2)-2) p 0) : cleanLLZMod (p+2) ((p+2)-2)=llZZero (llQ (p+2)) := by
  let m := llQ (p+2)
  have hp : 2≤p+2 := Nat.le_add_left 2 p
  have hm : 2≤m := llQGe2Value f.app f.ge2 _ hp
  have qm : 3≤m := llQGe3Value f.app f.ge3 _ hp
  have mpos : 0<m := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm
  obtain ⟨v,H⟩ := readEx tr
  obtain ⟨A,H⟩ := readEx H
  obtain ⟨B,H⟩ := readEx H
  obtain ⟨rem,H⟩ := readPair H
  obtain ⟨first,H⟩ := readPair H
  obtain ⟨steps,last⟩ := readPair H
  have ve := f.rem 4 m v (4%m) rem (remGraphPA 4 m)
  have first' : Cell A B 0 (4%m) := ve ▸ first
  have nz : cleanLLNat m p=0 := by
    apply Decidable.byContradiction
    intro deny
    apply llTraceWitness f.app m (cleanLLNat m) (fun _=>rfl) p
    intro a b firstB stepsB lastB
    exact deny (f.lcUnique a b A B p m (m-2) (4%m) (cleanLLNat m p) 0 firstB first' stepsB steps lastB last)
  have eqZ : cleanLLZMod (p+2) p=llZCast m (cleanLLNat m p) := llZModNatValue f.app f.lcUnique f.small f.red m p qm
  change cleanLLZMod (p+2) p=llZZero m
  exact eqZ.trans ((zeroIff f.small m _ (llNatBound m p mpos)).mpr nz)

theorem traceFromResidue (f:Facts) (p:Nat) (h:cleanLLZMod (p+2) ((p+2)-2)=llZZero (llQ (p+2))) : LTrace (llQ (p+2)) (llQ (p+2)-2) p 0 := by
  let m := llQ (p+2)
  have hp : 2≤p+2 := Nat.le_add_left 2 p
  have hm : 2≤m := llQGe2Value f.app f.ge2 _ hp
  have qm : 3≤m := llQGe3Value f.app f.ge3 _ hp
  have mpos : 0<m := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm
  have eqZ : cleanLLZMod (p+2) p=llZCast m (cleanLLNat m p) := llZModNatValue f.app f.lcUnique f.small f.red m p qm
  have nz : cleanLLNat m p=0 := (zeroIff f.small m _ (llNatBound m p mpos)).mp (eqZ.symm.trans h)
  intro deny
  apply llTraceWitness f.app m (cleanLLNat m) (fun _=>rfl) p
  intro a b first steps last
  have last0 : Cell a b p 0 := nz ▸ last
  apply deny (4%m)
  intro noV; apply noV a
  intro noA; apply noA b
  intro noB
  exact noB (remGraphPA 4 m) (fun no1=>no1 first (fun no2=>no2 steps last0))

theorem traceOfOne (f:Facts) (q n:Nat) (hq:1<q) (h:power q n=llXOne q) : PTrace q n 1 0 := by
  cases q with
  | zero=>exact False.elim (Nat.not_lt_zero _ hq)
  | succ m=>
    have tr := traceValue f.app f.step f.small m n hq
    have hx := congrArg (fun v:LucasLehmer.X (m+1)=>v.1.val) h
    have hy := congrArg (fun v:LucasLehmer.X (m+1)=>v.2.val) h
    have hx' : (power (m+1) n).1.val=1 := hx.trans (llSmallRemValue f.small 1 _ hq)
    have hy' : (power (m+1) n).2.val=0 := hy
    have tr1 : PTrace (m+1) n 1 (power (m+1) n).2.val := Eq.mp (congrArg (fun t=>PTrace (m+1) n t (power (m+1) n).2.val) hx') tr
    exact Eq.mp (congrArg (fun t=>PTrace (m+1) n 1 t) hy') tr1

theorem oneOfTrace (f:Facts) (q n:Nat) (hq:1<q) (tr:PTrace q n 1 0) : power q n=llXOne q :=
  (powerValue f.app f.graphUnique f.step f.small q n 1 0 hq hq (Nat.lt_trans (Nat.zero_lt_succ 0) hq) tr).trans (pairOne f.small q hq)

abbrev UnitPowRaw (p n:Nat) : Prop := (↑(LucasLehmer.ωUnit (p+2)) : LucasLehmer.X (LucasLehmer.q (p+2)))^n=1
abbrev UnitPowClean (p n:Nat) : Prop := power (llMinQ (p+2)) n=llXOne (llMinQ (p+2))
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let raw := mkConst `Peanlib.LLOrderSemantic.UnitPowRaw
  let clean := mkConst `Peanlib.LLOrderSemantic.UnitPowClean
  let .ok true := Kernel.isDefEq env {} raw clean | throwError "unit-power native/clean defeq failed"
  let N := mkConst ``Nat
  let r := mkApp2 raw (.bvar 1) (.bvar 0)
  let c := mkApp2 clean (.bvar 1) (.bvar 0)
  let ty := Expr.forallE `p N (Expr.forallE `n N (mkApp2 (mkConst ``Iff) r c) .default) .default
  let val := Expr.lam `p N (Expr.lam `n N (mkApp (mkConst ``Iff.rfl) r) .default) .default
  addDecl (.thmDecl {name:=`Peanlib.LLOrderSemantic.unitCleanIff,levelParams:=[],type:=ty,value:=val})

theorem unitPowIff (p n:Nat) : (LucasLehmer.ωUnit (p+2))^n=1 ↔ power (llMinQ (p+2)) n=llXOne (llMinQ (p+2)) := by
  constructor
  · intro h
    have h2:=congrArg (fun u:Units (LucasLehmer.X (LucasLehmer.q (p+2))) => (u:LucasLehmer.X (LucasLehmer.q (p+2)))) h
    have hRaw : UnitPowRaw p n := by simpa only [Units.val_pow_eq_pow_val,Units.val_one] using h2
    exact (unitCleanIff p n).mp hRaw
  · intro h
    have hRaw := (unitCleanIff p n).mpr h
    apply Units.ext
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using hRaw

theorem rawToCoded (raw:Raw) : Coded := by
  have f:=facts
  intro k e N m d q pe pn em sd tr mf
  have ee : e=Nat.pow 2 k := f.powerUnique k e _ pe (powWitness f.app k)
  have nEq : N=Nat.pow 2 (k+2) := f.powerUnique (k+2) N _ pn (powWitness f.app (k+2))
  have mEq : m=llQ (k+2) := Nat.add_right_cancel (em.trans (nEq.trans (llQAddOne _).symm))
  have hp : 2≤k+2 := Nat.le_add_left 2 k
  have hm : 2≤m := mEq.symm ▸ llQGe2Value f.app f.ge2 (k+2) hp
  have dEq : d=m-2 := readSub ((readPair sd).1 ((nLeIff _ _).mpr hm))
  have qEq : q=llMinQ (k+2) := f.minUnique m q _ mf (mEq.symm ▸ Peanlib.LucasMinFac.minFacGraphValue f.search (llQ (k+2)))
  subst e; subst N; subst q; subst d; subst m
  have hq2 := llMinQGtValue f.app f.search f.minBig k
  have hq1 : 1<llMinQ (k+2) := Nat.lt_trans (Nat.lt_succ_self 1) hq2
  have hN : 0<Nat.pow 2 (k+2) := Nat.pow_pos (Nat.zero_lt_succ 1)
  have h:=raw k (residueFromTrace f k tr)
  have hOrder := (orderOf_eq_iff (x:=LucasLehmer.ωUnit (k+2)) hN).mp h
  have result : NPair (PTrace (llMinQ (k+2)) (Nat.pow 2 (k+2)) 1 0) (TooSmall (llMinQ (k+2)) (Nat.pow 2 (k+2))) := fun no=>no (traceOfOne f _ _ hq1 ((unitPowIff k _).mp hOrder.1)) (fun t ht hp trT=>hOrder.2 t ((nLtIff _ _).mp hp) ((nLtIff _ _).mp ht) ((unitPowIff k _).mpr (oneOfTrace f _ _ hq1 trT)))
  simpa only [llQAddOne] using result

theorem codedToRaw (coded:Coded) : Raw := by
  have f:=facts
  intro p h
  let m:=llQ (p+2)
  let q:=llMinQ (p+2)
  have hq2 := llMinQGtValue f.app f.search f.minBig p
  have hq1 : 1<q := Nat.lt_trans (Nat.lt_succ_self 1) hq2
  have hN : 0<Nat.pow 2 (p+2) := Nat.pow_pos (Nat.zero_lt_succ 1)
  have result:=coded p (Nat.pow 2 p) (Nat.pow 2 (p+2)) m (m-2) q (powWitness f.app p) (powWitness f.app (p+2)) (llQAddOne _) (llSubWitness m 2) (traceFromResidue f p h) (Peanlib.LucasMinFac.minFacGraphValue f.search m)
  obtain ⟨per,short⟩:=readPair result
  apply (orderOf_eq_iff (x:=LucasLehmer.ωUnit (p+2)) hN).mpr
  exact ⟨(unitPowIff p _).mpr (oneOfTrace f q _ hq1 per),fun t ht hpos test=>short t ((nLtIff _ _).mpr hpos) ((nLtIff _ _).mpr ht) (traceOfOne f q t hq1 ((unitPowIff p t).mp test))⟩

theorem semantic : Raw ↔ Coded := ⟨rawToCoded,codedToRaw⟩
end Peanlib.LLOrderSemantic
#print axioms Peanlib.LLOrderSemantic.semantic
#print axioms Peanlib.LLOrderSemantic.rawToCoded
#print axioms Peanlib.LLOrderSemantic.codedToRaw


