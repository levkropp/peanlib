import Replay
import LTEPrimeView
import Mathlib.Data.Nat.Multiplicity
import Lean.Elab.Command
namespace Peanlib.EMulFactorial
open Peanlib.Compare Peanlib.ValuationView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev PowerTotal:=∀ a n:Nat,nEx (nTrace (fun _ x=>x*a) n)
abbrev FacTotal:=∀ n:Nat,nEx (nFac n)
abbrev CodedMul := ∀ p n:Nat,nPrime p→∀ x e y f:Nat,nFac (p*n) x→nVal p x e→nFac n y→nVal p y f→e=f+n
abbrev CodedSucc := ∀ p n:Nat,nPrime p→∀ x e y f g:Nat,nFac (p*(n+1)) x→nVal p x e→nFac (p*n) y→nVal p y f→nVal p (n+1) g→e=f+g+1
abbrev Sub (x y z:Nat) := nPair (nle y x→y+z=x) (nle x y→z=0)
abbrev CodedBound := ∀ p n:Nat,nPrime p→∀ x e t q:Nat,nFac n x→nVal p x e→Sub p 1 t→nQuot n t q→nle e q
abbrev Bundle:=nPair PowerTotal (nPair FacTotal (nPair CodedMul (nPair CodedSucc CodedBound)))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.EMulFactorial.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "extended multiplicity PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.EMulFactorial.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

theorem total : PowerTotal := fun a n no=>laws (fun t _=>t a n no)
theorem facTotal : FacTotal := fun n no=>laws (fun _ r=>r (fun t _=>t n no))
theorem codedMulTarget : CodedMul := by
  intro p n hp x e y f fx ve fy vf;apply Decidable.byContradiction;intro bad
  apply laws;intro _ r;apply r;intro _ r;apply r;intro t _;exact bad (t p n hp x e y f fx ve fy vf)
theorem codedSuccTarget : CodedSucc := by
  intro p n hp x e y f g fx ve fy vf vg;apply Decidable.byContradiction;intro bad
  apply laws;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro t _;exact bad (t p n hp x e y f g fx ve fy vf vg)
theorem codedBoundTarget : CodedBound := fun p n hp x e t q fx ve st qt no=>laws (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ h=>h p n hp x e t q fx ve st qt no))))
abbrev RawValEq := ∀ p n:Nat, _root_.padicValNat p n=Peanlib.ValuationView.padicValNat p n
theorem cleanValRefl : ∀ p n:Nat,Peanlib.ValuationView.padicValNat p n=Peanlib.ValuationView.padicValNat p n := fun _ _=>rfl
abbrev RawPrimeEq := ∀ p:Nat,Nat.Prime p↔Peanlib.MathlibView.prime p
theorem cleanPrimeRefl : ∀ p:Nat,Peanlib.MathlibView.prime p↔Peanlib.MathlibView.prime p := fun _=>Iff.rfl
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (cl,raw,out) in [(`Peanlib.EMulFactorial.cleanValRefl,`Peanlib.EMulFactorial.RawValEq,`Peanlib.EMulFactorial.rawValEq),(`Peanlib.EMulFactorial.cleanPrimeRefl,`Peanlib.EMulFactorial.RawPrimeEq,`Peanlib.EMulFactorial.rawPrimeEq)] do
    let some (.thmInfo h) := env.find? cl | throwError "missing clean theorem"
    let ty := mkConst raw
    let .ok true := Kernel.isDefEq env {} h.type ty | throwError "raw valuation or prime type mismatch"
    addDecl (.thmDecl {name:=out,levelParams:=[],type:=ty,value:=mkConst cl})

theorem primeIff (p:Nat) : Nat.Prime p↔nPrime p := (rawPrimeEq p).trans ((Peanlib.MathlibView.primeIff p).symm.trans (nPrimeIff p).symm)
theorem valIff (p n v:Nat) : nVal p n v↔v=_root_.padicValNat p n := (nValIff total p n v).trans ⟨fun h=>h.trans (rawValEq p n).symm,fun h=>h.trans (rawValEq p n)⟩

theorem nativeFac (n:Nat) : Nat.factorial n=facNat n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Nat.factorial_succ];exact congrArg (Nat.mul (n+1)) ih

theorem facIff (n z:Nat) : nFac n z↔z=Nat.factorial n := (nFactorialIff facTotal n z).trans ⟨fun e=>e.trans (nativeFac n).symm,fun e=>e.trans (nativeFac n)⟩

theorem finValue {p n:Nat} (hp:Nat.Prime p) (hn:n≠0) : emultiplicity p n=(_root_.padicValNat p n:ENat) :=
  (padicValNat_eq_emultiplicity_of_ne_one hp.ne_one hn).symm

theorem facVal {p n:Nat} (hp:Nat.Prime p) : emultiplicity p (Nat.factorial n)=(_root_.padicValNat p (Nat.factorial n):ENat) := finValue hp (Nat.ne_of_gt (Nat.factorial_pos n))

abbrev RawMul := ∀ {n p:Nat},Nat.Prime p→emultiplicity p (Nat.factorial (p*n))=emultiplicity p (Nat.factorial n)+(n:ENat)
abbrev RawSucc := ∀ {n p:Nat},Nat.Prime p→emultiplicity p (Nat.factorial (p*(n+1)))=emultiplicity p (Nat.factorial (p*n))+emultiplicity p (n+1)+1
abbrev RawBound := ∀ {p:Nat},Nat.Prime p→∀ n:Nat,emultiplicity p (Nat.factorial n)≤(n/(p-1):Nat)

theorem rawMulToCoded (h:RawMul) : CodedMul := by
  intro p n hp x e y f fx ve fy vf
  have prime := (primeIff p).mpr hp
  have eq := h (n:=n) prime
  rw [facVal prime,facVal prime,←ENat.natCast_add,ENat.natCast_inj] at eq
  have ex := (valIff p x e).mp ve
  have ef := (valIff p y f).mp vf
  rw [(facIff _ _).mp fx] at ex
  rw [(facIff _ _).mp fy] at ef
  exact ex.trans (eq.trans (congrArg (fun z=>z+n) ef.symm))
theorem codedMulToRaw (h:CodedMul) : RawMul := by
  intro n p hp
  rw [facVal hp,facVal hp,←ENat.natCast_add,ENat.natCast_inj]
  exact h p n ((primeIff p).mp hp) _ _ _ _ ((facIff _ _).mpr rfl) ((valIff _ _ _).mpr rfl) ((facIff _ _).mpr rfl) ((valIff _ _ _).mpr rfl)

theorem rawSuccToCoded (h:RawSucc) : CodedSucc := by
  intro p n hp x e y f g fx ve fy vf vg
  have prime := (primeIff p).mpr hp
  have eq := h (n:=n) prime
  rw [facVal prime,facVal prime,finValue prime (Nat.noConfusion),←ENat.natCast_add,←ENat.natCast_one,←ENat.natCast_add,ENat.natCast_inj] at eq
  have ex := (valIff p x e).mp ve
  have ef := (valIff p y f).mp vf
  have eg := (valIff p (n+1) g).mp vg
  rw [(facIff _ _).mp fx] at ex
  rw [(facIff _ _).mp fy] at ef
  rw [←ef,←eg] at eq
  exact ex.trans eq
theorem codedSuccToRaw (h:CodedSucc) : RawSucc := by
  intro n p hp
  rw [facVal hp,facVal hp,finValue hp (Nat.noConfusion),←ENat.natCast_add,←ENat.natCast_one,←ENat.natCast_add,ENat.natCast_inj]
  exact h p n ((primeIff p).mp hp) _ _ _ _ _ ((facIff _ _).mpr rfl) ((valIff _ _ _).mpr rfl) ((facIff _ _).mpr rfl) ((valIff _ _ _).mpr rfl) ((valIff _ _ _).mpr rfl)

theorem rawBoundToCoded (h:RawBound) : CodedBound := by
  intro p n hp x e t q fx ve st qt
  have prime := (primeIff p).mpr hp
  have eq := h prime n
  rw [facVal prime,ENat.natCast_le_natCast] at eq
  have ex: e=_root_.padicValNat p (Nat.factorial n) := ((valIff p x e).mp ve).trans (congrArg (_root_.padicValNat p) ((facIff _ _).mp fx))
  have qt' := (ndivIff n t q).mp qt
  have st' := (nsubIff p 1 t).mp st
  rw [st'] at qt'
  exact (nleIff _ _).mpr (ex.symm ▸ qt'.symm ▸ eq)
theorem codedBoundToRaw (h:CodedBound) : RawBound := by
  intro p hp n
  rw [facVal hp,ENat.natCast_le_natCast]
  exact (nleIff _ _).mp (h p n ((primeIff p).mp hp) _ _ _ _ ((facIff _ _).mpr rfl) ((valIff _ _ _).mpr rfl) ((nsubIff _ _ _).mpr rfl) ((ndivIff _ _ _).mpr rfl))

theorem semanticMul : RawMul↔CodedMul := ⟨rawMulToCoded,codedMulToRaw⟩
theorem semanticSucc : RawSucc↔CodedSucc := ⟨rawSuccToCoded,codedSuccToRaw⟩
theorem semanticBound : RawBound↔CodedBound := ⟨rawBoundToCoded,codedBoundToRaw⟩
end Peanlib.EMulFactorial
#print axioms Peanlib.EMulFactorial.semanticMul
#print axioms Peanlib.EMulFactorial.semanticSucc
#print axioms Peanlib.EMulFactorial.semanticBound
#print axioms Peanlib.EMulFactorial.codedMulTarget
#print axioms Peanlib.EMulFactorial.codedSuccTarget
#print axioms Peanlib.EMulFactorial.codedBoundTarget