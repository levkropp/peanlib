import Replay
import LTEPrimeView
import Mathlib.Data.Nat.Multiplicity
import Lean.Elab.Command
namespace Peanlib.EMulPowSemantic
open Peanlib.Compare Peanlib.ValuationView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev E (p n x : Nat) := nPair (n=0→x=0) (n≠0→nEx fun v=>nPair (nVal p n v) (x=v.succ))
abbrev A (x y z:Nat) := nPair (x=0→z=0) (nPair (y=0→z=0) (x≠0→y≠0→z.succ=x+y))
abbrev Pow (a n z:Nat) := nTrace (fun _ x=>x*a) n z
abbrev PowerTotal := ∀ a n,nEx (Pow a n)
abbrev M (k x z:Nat) := nPair (k=0→z=1) (nPair (k≠0→x=0→z=0) (k≠0→x≠0→z+k=(k*x).succ))
abbrev CodedPow := ∀ p m k n x z:Nat,nPrime p→Pow m k n→E p m x→E p n z→M k x z
abbrev Bundle := nPair PowerTotal CodedPow
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.EMulPowSemantic.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "extended multiplicity PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.EMulPowSemantic.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

theorem total : PowerTotal := fun a n no=>laws (fun t _=>t a n no)
theorem codedPowTarget : CodedPow := fun p m k n x z hp pow hx hz no=>laws (fun _ t=>t p m k n x z hp pow hx hz no)
abbrev RawValEq := ∀ p n:Nat, _root_.padicValNat p n=Peanlib.ValuationView.padicValNat p n
theorem cleanValRefl : ∀ p n:Nat,Peanlib.ValuationView.padicValNat p n=Peanlib.ValuationView.padicValNat p n := fun _ _=>rfl
abbrev RawPrimeEq := ∀ p:Nat,Nat.Prime p↔Peanlib.MathlibView.prime p
theorem cleanPrimeRefl : ∀ p:Nat,Peanlib.MathlibView.prime p↔Peanlib.MathlibView.prime p := fun _=>Iff.rfl
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (cl,raw,out) in [(`Peanlib.EMulPowSemantic.cleanValRefl,`Peanlib.EMulPowSemantic.RawValEq,`Peanlib.EMulPowSemantic.rawValEq),(`Peanlib.EMulPowSemantic.cleanPrimeRefl,`Peanlib.EMulPowSemantic.RawPrimeEq,`Peanlib.EMulPowSemantic.rawPrimeEq)] do
    let some (.thmInfo h) := env.find? cl | throwError "missing clean theorem"
    let ty := mkConst raw
    let .ok true := Kernel.isDefEq env {} h.type ty | throwError "raw valuation or prime type mismatch"
    addDecl (.thmDecl {name:=out,levelParams:=[],type:=ty,value:=mkConst cl})

theorem primeIff (p:Nat) : Nat.Prime p↔nPrime p := (rawPrimeEq p).trans ((Peanlib.MathlibView.primeIff p).symm.trans (nPrimeIff p).symm)
theorem valIff (p n v:Nat) : nVal p n v↔v=_root_.padicValNat p n := (nValIff total p n v).trans ⟨fun h=>h.trans (rawValEq p n).symm,fun h=>h.trans (rawValEq p n)⟩

def decode : Nat→ENat
| 0=>⊤
| n+1=>(n:ENat)

theorem decodeInj : Function.Injective decode := by
  intro x y h;cases x <;> cases y
  · rfl
  · exact False.elim (WithTop.top_ne_coe h)
  · exact False.elim (WithTop.coe_ne_top h)
  · exact congrArg Nat.succ (ENat.natCast_inj.mp h)

theorem codeGraph {p n x:Nat} (hp:Nat.Prime p) : E p n x↔decode x=emultiplicity p n := by
  classical
  by_cases hn:n=0
  · constructor
    · intro h
      have hx:x=0 := Classical.byContradiction fun deny=>h (fun zr _=>deny (zr hn))
      rw [hx,hn,emultiplicity_zero];rfl
    · intro h deny
      have hz : emultiplicity p n=decode 0 := by rw [hn,emultiplicity_zero];rfl
      have hx:x=0 := decodeInj (h.trans hz)
      exact deny (fun _=>hx) (fun contra=>False.elim (contra hn))
  · have field : emultiplicity p n=(_root_.padicValNat p n:ENat) := (padicValNat_eq_emultiplicity_of_ne_one hp.ne_one hn).symm
    constructor
    · intro h;apply Classical.byContradiction;intro bad
      apply h;intro _ r;apply r hn;intro v both;apply both;intro val hx
      exact bad (hx ▸ ((congrArg (fun z:Nat=>(z:ENat)) ((valIff p n v).mp val)).trans field.symm))
    · intro h den
      have hx : x=(_root_.padicValNat p n).succ := decodeInj (h.trans field)
      exact den (fun z=>False.elim (hn z)) (fun _ no=>no _ (fun both=>both ((valIff p n _).mpr rfl) hx))

theorem codeExists {p n:Nat} (hp:Nat.Prime p) : ∃ x,E p n x := by
  by_cases hz:n=0
  · refine ⟨0,(codeGraph hp).mpr ?_⟩;rw [hz,emultiplicity_zero];rfl
  · refine ⟨(_root_.padicValNat p n).succ,(codeGraph hp).mpr ?_⟩
    exact padicValNat_eq_emultiplicity_of_ne_one hp.ne_one hz

theorem mulIff (k x z:Nat) : M k x z↔decode z=(k:ENat)*decode x := by
  classical
  constructor
  · intro h;apply Classical.byContradiction;intro bad
    apply h;intro zero rest;apply rest;intro top finite
    cases k with
    | zero=>
      apply bad;rw [zero rfl];change (0:ENat)=0*decode x;rw [zero_mul]
    | succ k=>
      cases x with
      | zero=>
        apply bad;rw [top (Nat.noConfusion) rfl];change (⊤:ENat)=(k.succ:ENat)*⊤
        exact (ENat.mul_top (fun e=>Nat.noConfusion (ENat.natCast_inj.mp e))).symm
      | succ x=>
        have e := finite (Nat.noConfusion) (Nat.noConfusion)
        change z+k.succ=(k.succ*x.succ).succ at e
        rw [Nat.mul_succ] at e
        have ez : z=(k.succ*x).succ := by omega
        apply bad;rw [ez];exact ENat.natCast_mul k.succ x
  · intro h no;apply no
    · intro hk;apply decodeInj;rw [hk] at h;exact h.trans (zero_mul (decode x))
    · intro rest;apply rest
      · intro hk hx;apply decodeInj;rw [hx] at h
        exact h.trans (ENat.mul_top (fun e=>hk (ENat.natCast_inj.mp e)))
      · intro hk hx
        cases x with
        | zero=>exact False.elim (hx rfl)
        | succ x=>
          have e : z=(k*x).succ := decodeInj (h.trans (ENat.natCast_mul k x).symm)
          rw [e,Nat.mul_succ];omega

abbrev RawPow := ∀ {p m k:Nat},Nat.Prime p→emultiplicity p (m^k)=(k:ENat)*emultiplicity p m

theorem rawPowToCoded (h:RawPow) : CodedPow := by
  intro p m k n x z hp pow hx hz
  have prime:=(primeIff p).mpr hp
  have eq := (nPowerIff total m k n).mp pow
  apply (mulIff k x z).mpr
  rw [(codeGraph prime).mp hx,(codeGraph prime).mp hz,eq]
  exact h prime

theorem codedPowToRaw (h:CodedPow) : RawPow := by
  intro p m k hp
  obtain ⟨x,hx⟩ := codeExists (n:=m) hp
  obtain ⟨z,hz⟩ := codeExists (n:=m^k) hp
  have pow : Pow m k (m^k) := (nPowerIff total m k _).mpr rfl
  have eq := (mulIff k x z).mp (h p m k _ x z ((primeIff p).mp hp) pow hx hz)
  rw [(codeGraph hp).mp hx,(codeGraph hp).mp hz] at eq
  exact eq

theorem semanticPow : RawPow↔CodedPow := ⟨rawPowToCoded,codedPowToRaw⟩
end Peanlib.EMulPowSemantic
#print axioms Peanlib.EMulPowSemantic.semanticPow
#print axioms Peanlib.EMulPowSemantic.codedPowTarget