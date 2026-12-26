import Replay
import LTEPrimeView
import Mathlib.Data.Nat.Multiplicity
import Lean.Elab.Command
namespace Peanlib.EMulSemantic
open Peanlib.Compare Peanlib.ValuationView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev E (p n x : Nat) := nPair (n=0→x=0) (n≠0→nEx fun v=>nPair (nVal p n v) (x=v.succ))
abbrev A (x y z:Nat) := nPair (x=0→z=0) (nPair (y=0→z=0) (x≠0→y≠0→z.succ=x+y))
abbrev Pow (a n z:Nat) := nTrace (fun _ x=>x*a) n z
abbrev PowerTotal := ∀ a n,nEx (Pow a n)
abbrev CodedOne := ∀ p x:Nat,E p 1 x→x=1
abbrev CodedSelf := ∀ p x:Nat,nPrime p→E p p x→x=2
abbrev CodedPowSelf := ∀ p k n x:Nat,nPrime p→Pow p k n→E p n x→x=k.succ
abbrev CodedMul := ∀ p m n x y z:Nat,nPrime p→E p m x→E p n y→E p (m*n) z→A x y z
abbrev Bundle := nPair PowerTotal (nPair CodedOne (nPair CodedSelf (nPair CodedPowSelf CodedMul)))
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
  let ty := mkConst `Peanlib.EMulSemantic.Bundle
  let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "extended multiplicity PA bundle mismatch"
  addDecl (.thmDecl {name:=`Peanlib.EMulSemantic.laws,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})

theorem total : PowerTotal := fun a n no=>laws (fun t _=>t a n no)
theorem codedOneTarget : CodedOne := by
  intro p x h; apply Decidable.byContradiction;intro bad
  apply laws;intro _ r;apply r;intro t _;exact bad (t p x h)
theorem codedSelfTarget : CodedSelf := by
  intro p x hp h; apply Decidable.byContradiction;intro bad
  apply laws;intro _ r;apply r;intro _ r;apply r;intro t _;exact bad (t p x hp h)
theorem codedPowSelfTarget : CodedPowSelf := by
  intro p k n x hp pow h; apply Decidable.byContradiction;intro bad
  apply laws;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro t _;exact bad (t p k n x hp pow h)
theorem codedMulTarget : CodedMul := fun p m n x y z hp a b c no=>laws (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ t=>t p m n x y z hp a b c no))))

abbrev RawValEq := ∀ p n:Nat, _root_.padicValNat p n=Peanlib.ValuationView.padicValNat p n
theorem cleanValRefl : ∀ p n:Nat,Peanlib.ValuationView.padicValNat p n=Peanlib.ValuationView.padicValNat p n := fun _ _=>rfl
abbrev RawPrimeEq := ∀ p:Nat,Nat.Prime p↔Peanlib.MathlibView.prime p
theorem cleanPrimeRefl : ∀ p:Nat,Peanlib.MathlibView.prime p↔Peanlib.MathlibView.prime p := fun _=>Iff.rfl
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (cl,raw,out) in [(`Peanlib.EMulSemantic.cleanValRefl,`Peanlib.EMulSemantic.RawValEq,`Peanlib.EMulSemantic.rawValEq),(`Peanlib.EMulSemantic.cleanPrimeRefl,`Peanlib.EMulSemantic.RawPrimeEq,`Peanlib.EMulSemantic.rawPrimeEq)] do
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

theorem additionIff (x y z:Nat) : A x y z↔decode z=decode x+decode y := by
  classical
  constructor
  · intro h;apply Classical.byContradiction;intro bad
    apply h;intro zx rest;apply rest;intro zy plus
    cases x with
    | zero=>change ¬(decode z=(⊤:ENat)+decode y) at bad;rw [zx rfl,top_add] at bad;exact bad rfl
    | succ x=>cases y with
      | zero=>change ¬(decode z=decode x.succ+(⊤:ENat)) at bad;rw [zy rfl,add_top] at bad;exact bad rfl
      | succ y=>
        have he := plus (Nat.noConfusion) (Nat.noConfusion)
        cases z with
        | zero=>omega
        | succ z=>
          have heq : z=x+y := by omega
          exact bad (by change (z:ENat)=(x:ENat)+(y:ENat);rw [heq,ENat.natCast_add])
  · intro h no
    apply no
    · intro ex; apply decodeInj;rw [ex,decode,top_add] at h;exact h
    · intro den
      apply den
      · intro ey;apply decodeInj;rw [ey,decode,add_top] at h;exact h
      · intro hx hy
        cases x with
        | zero=>exact False.elim (hx rfl)
        | succ x=>cases y with
          | zero=>exact False.elim (hy rfl)
          | succ y=>
            have eq : z=(x+y).succ := decodeInj (h.trans (ENat.natCast_add x y).symm)
            omega

abbrev RawOne := ∀ {p:Nat},Nat.Prime p→emultiplicity p 1=0
abbrev RawSelf := ∀ {p:Nat},Nat.Prime p→emultiplicity p p=1
abbrev RawPowSelf := ∀ {p k:Nat},Nat.Prime p→emultiplicity p (p^k)=(k:ENat)
abbrev RawMul := ∀ {p m n:Nat},Nat.Prime p→emultiplicity p (m*n)=emultiplicity p m+emultiplicity p n
-- The explicit prime premise in the original one theorem is logically harmless,
-- but retain it in the coded proposition to match the full source domain.
abbrev One := ∀ p x:Nat,nPrime p→E p 1 x→x=1

theorem rawOneToCoded (h:RawOne) : One := by
  intro p x hp e
  have prime := (primeIff p).mpr hp
  apply decodeInj
  exact ((codeGraph prime).mp e).trans (h prime)
theorem codedOneToRaw (h:One) : RawOne := by
  intro p hp
  obtain ⟨x,hx⟩ := codeExists (n:=1) hp
  exact ((codeGraph hp).mp hx).symm.trans (congrArg decode (h p x ((primeIff p).mp hp) hx))
theorem semanticOne : RawOne↔One := ⟨rawOneToCoded,codedOneToRaw⟩
theorem codedOneProjection : One := fun p x _ e=>codedOneTarget p x e

theorem rawSelfToCoded (h:RawSelf) : CodedSelf := by
  intro p x hp e;have prime:=(primeIff p).mpr hp
  exact decodeInj (((codeGraph prime).mp e).trans (h prime))
theorem codedSelfToRaw (h:CodedSelf) : RawSelf := by
  intro p hp;obtain ⟨x,hx⟩:=codeExists (n:=p) hp
  exact ((codeGraph hp).mp hx).symm.trans (congrArg decode (h p x ((primeIff p).mp hp) hx))
theorem semanticSelf : RawSelf↔CodedSelf := ⟨rawSelfToCoded,codedSelfToRaw⟩

theorem rawPowSelfToCoded (h:RawPowSelf) : CodedPowSelf := by
  intro p k n x hp pow e
  have prime:=(primeIff p).mpr hp
  have eq := (nPowerIff total p k n).mp pow
  apply decodeInj
  exact ((codeGraph prime).mp e).trans ((congrArg (emultiplicity p) eq).trans (h (k:=k) prime))
theorem codedPowSelfToRaw (h:CodedPowSelf) : RawPowSelf := by
  intro p k hp
  obtain ⟨x,hx⟩:=codeExists (n:=p^k) hp
  have pow:Pow p k (p^k):=(nPowerIff total p k _).mpr rfl
  exact ((codeGraph hp).mp hx).symm.trans (congrArg decode (h p k _ x ((primeIff p).mp hp) pow hx))
theorem semanticPowSelf : RawPowSelf↔CodedPowSelf := ⟨rawPowSelfToCoded,codedPowSelfToRaw⟩

theorem rawMulToCoded (h:RawMul) : CodedMul := by
  intro p m n x y z hp hx hy hz
  have prime:=(primeIff p).mpr hp
  apply (additionIff x y z).mpr
  rw [(codeGraph prime).mp hx,(codeGraph prime).mp hy,(codeGraph prime).mp hz]
  exact h prime

theorem codedMulToRaw (h:CodedMul) : RawMul := by
  intro p m n hp
  obtain ⟨x,hx⟩ := codeExists (n:=m) hp
  obtain ⟨y,hy⟩ := codeExists (n:=n) hp
  obtain ⟨z,hz⟩ := codeExists (n:=m*n) hp
  have eq := (additionIff x y z).mp (h p m n x y z ((primeIff p).mp hp) hx hy hz)
  rw [(codeGraph hp).mp hx,(codeGraph hp).mp hy,(codeGraph hp).mp hz] at eq
  exact eq

theorem semanticMul : RawMul↔CodedMul := ⟨rawMulToCoded,codedMulToRaw⟩
end Peanlib.EMulSemantic
#print axioms Peanlib.EMulSemantic.semanticOne
#print axioms Peanlib.EMulSemantic.semanticSelf
#print axioms Peanlib.EMulSemantic.semanticPowSelf
#print axioms Peanlib.EMulSemantic.semanticMul
#print axioms Peanlib.EMulSemantic.codedOneProjection
#print axioms Peanlib.EMulSemantic.codedSelfTarget
#print axioms Peanlib.EMulSemantic.codedPowSelfTarget
#print axioms Peanlib.EMulSemantic.codedMulTarget