import FLT3ResidueReplay
import FLT3ResidueSupport
import FLT3Case1Exact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.FLT3ResidueExact
open Peanlib.FLT3ResidueSupport Peanlib.SignedEncoding Peanlib.Compare
abbrev Alt (a:Nat) := ¬MX 9 (cube a) 1→MX 9 (cube a) 8
theorem natural (a:Nat) (h:¬nDvd 3 a) : Alt a := by
  intro no k
  exact FLT3ResidueReplay.exportedNegative (fun f _=>f a h no k)
theorem signed (a:Code) (r:Nat) (hn:Normal a) (h:¬nDvd 3 (a.pos+a.neg)) (hr:SM a r) : Alt r := by
  intro no k
  exact FLT3ResidueReplay.exportedNegative (fun _ f=>f a.pos a.neg r hn h hr no k)
theorem interpret (n:Fin 9) (h:Alt n.val) : cleanPow n=f9 1∨cleanPow n=f9 8 := by
  match Nat.decEq (cube n.val%9) 1 with
  | .isTrue e=>exact Or.inl (Fin.eq_of_val_eq ((cubeVal n).trans e))
  | .isFalse e=>
    have no:¬MX 9 (cube n.val) 1:=fun h=>e ((nModEqIff _ _ _).mp h)
    have y: cube n.val%9=8:=(nModEqIff _ _ _).mp (h no)
    exact Or.inr (Fin.eq_of_val_eq ((cubeVal n).trans y))
theorem exactCast {n:Fin 9} (h:cleanCast n≠f3 0) : cleanPow n=f9 1∨cleanPow n=f9 8 :=
  interpret n (natural n.val (castNotDvd n h))
theorem exactSigned {n:Int} (h:¬(3:Int)∣n) : cleanPow (cleanInt n)=f9 1∨cleanPow (cleanInt n)=f9 8 := by
  apply interpret
  apply signed (encode n) (cleanInt n).val (encode_normal n)
  · intro nd
    apply h
    apply Peanlib.FLT3Case1Exact.dvd3FromAbs
    have d:3∣Peanlib.FLT3Case1Exact.mag (encode n):=(nDvdIff _ _).mp nd
    rw [Peanlib.FLT3Case1Exact.encMag] at d
    exact d
  · exact signedGraph n
end Peanlib.FLT3ResidueExact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[
      (Name.str (Name.num `_private.Mathlib.NumberTheory.FLT.Three 0) "cube_of_castHom_ne_zero",`Peanlib.FLT3ResidueExact.exactCast),
      (Name.str (Name.num `_private.Mathlib.NumberTheory.FLT.Three 0) "cube_of_not_dvd",`Peanlib.FLT3ResidueExact.exactSigned)] do
    let o ← getConstInfo source
    let p ← getConstInfo proof
    let mut deps:Array Name := #[]
    for d in o.type.getUsedConstants do
      for ax in ← collectAxioms d do
        unless deps.contains ax do deps:=deps.push ax
    let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}: {← ppExpr o.type} vs {← ppExpr p.type}"
    let ax ← collectAxioms proof
    unless ax.isEmpty do throwError "axioms {proof}: {ax}"
    logInfo m!"normalized exact zero-axiom {source} <- {proof}; raw source deps {deps}"
