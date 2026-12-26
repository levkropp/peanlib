import Replay
import GraphBridge
import Mathlib.Tactic.NormNum.NatFactorial
import Lean.Elab.Command
namespace Peanlib.NatNormFactor
open Peanlib.Compare
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
abbrev Asc (a b c:Nat):=nOrdered (nMulti a b) b c
abbrev Desc (a b c:Nat):=nOrdered (nChoose a b) b c
abbrev T_total := ∀n:Nat,nEx (nFac n)
abbrev T_asc := ∀a b x y c:Nat,a=x→b=y→Asc x y c→Asc a b c
abbrev T_fact := ∀a x c:Nat,a=x→Asc 1 x c→nFac a c
abbrev T_desc := ∀a x b y z c:Nat,a=x→b=y→x=z+y→Asc (z+1) y c→Desc a b c
abbrev T_desczero := ∀a x b y z:Nat,a=x→b=y→y=z+x+1→Desc a b 0
abbrev Bundle := nPair T_total (nPair T_asc (nPair T_fact (nPair T_desc T_desczero)))
open Lean Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let some (.thmInfo raw) := env.find? `Replay.exportedNegative | throwError "missing PA export"
 let ty:=mkConst `Peanlib.NatNormFactor.Bundle
 let .ok true := Kernel.isDefEq env {} raw.type ty | throwError "full factorial reflection PA bundle mismatch"
 addDecl (.thmDecl {name:=`Peanlib.NatNormFactor.certified,levelParams:=[],type:=ty,value:=mkConst `Replay.exportedNegative})
theorem firstP {a b:Prop}[Stable a](h:nPair a b):a := Stable.take (fun no=>h (fun p _=>no p))
theorem tailP {a b:Prop}[Stable b](h:nPair a b):b := Stable.take (fun no=>h (fun _ p=>no p))
theorem law_total : T_total := firstP certified
theorem law_asc : T_asc := firstP (tailP certified)
theorem law_fact : T_fact := firstP (tailP (tailP certified))
theorem law_desc : T_desc := firstP (tailP (tailP (tailP certified)))
theorem law_desczero : T_desczero := tailP (tailP (tailP (tailP certified)))
@[instance_reducible] def amo : AddMonoidWithOne Nat where
  add:=Nat.add
  add_assoc:=Nat.add_assoc
  zero:=0
  zero_add:=Nat.zero_add
  add_zero:=Nat.add_zero
  nsmul:=fun n x=>Nat.mul n x
  nsmul_zero:=Nat.zero_mul
  nsmul_succ:=Nat.succ_mul
  one:=1
  natCast:=id
  natCast_zero:=rfl
  natCast_succ:=fun _=>rfl
abbrev IsN (a n:Nat):=@Mathlib.Meta.NormNum.IsNat Nat amo a n
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (a,b) in [(mkConst `Peanlib.Compare.facNat,mkConst `Nat.factorial),(mkConst `Peanlib.Compare.ascend,mkConst `Nat.ascFactorial),(mkConst `Peanlib.Compare.descend,mkConst `Nat.descFactorial)] do
    let .ok true := Kernel.isDefEq env {} a b | throwError "actual native factorial definitions mismatch: {a}"

theorem exact_asc : ∀ {n x l y:Nat},IsN n x→IsN l y→∀ a:Nat,ascend x y=a→IsN (ascend n l) a := fun h1 h2 _a p=>⟨((nAscIff law_total _ _ _).mp (law_asc _ _ _ _ _ h1.out h2.out ((nAscIff law_total _ _ _).mpr p.symm))).symm⟩
theorem exact_fact : ∀ {n x:Nat},IsN n x→∀ a:Nat,ascend 1 x=a→IsN (facNat n) a := fun h1 _a p=>⟨((nFactorialIff law_total _ _).mp (law_fact _ _ _ h1.out ((nAscIff law_total _ _ _).mpr p.symm))).symm⟩
theorem exact_desc : ∀ {n x l y:Nat},∀ z:Nat,IsN n x→IsN l y→x=Nat.add z y→∀ a:Nat,ascend (Nat.add z 1) y=a→IsN (descend n l) a := fun _z h1 h2 h3 _a p=>⟨((nDescIff law_total _ _ _).mp (law_desc _ _ _ _ _ _ h1.out h2.out h3 ((nAscIff law_total _ _ _).mpr p.symm))).symm⟩
theorem exact_desczero : ∀ {n x l y:Nat},∀ z:Nat,IsN n x→IsN l y→y=Nat.add (Nat.add z x) 1→IsN (descend n l) 0 := fun _z h1 h2 h3=>⟨((nDescIff law_total _ _ _).mp (law_desczero _ _ _ _ _ h1.out h2.out h3)).symm⟩
#print axioms certified
#print axioms amo
#print axioms exact_asc
#print axioms exact_fact
#print axioms exact_desc
#print axioms exact_desczero
end Peanlib.NatNormFactor