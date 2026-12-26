import FLT3Case1Replay
import SignedEncoding
import GraphHost
import Mathlib.NumberTheory.FLT.Three
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.FLT3Case1Exact
open Peanlib.SignedEncoding Peanlib.Compare
abbrev mag (a:Code) := a.pos+a.neg
abbrev cube (a:Nat) := a*a*a
abbrev cubeC (a:Code) := rawMul (rawMul a a) a
abbrev MX (m a b:Nat) := (∀ u:Nat,((∀ v:Nat,a+m*u=b+m*v→False)→False)→False)→False
abbrev SM (a:Code) (r:Nat) := MX 9 a.pos (a.neg+r)
abbrev SAlt (a:Code) := ¬SM (cubeC a) 1→SM (cubeC a) 8
abbrev NAlt (a:Nat) := ¬MX 9 (cube a) 1→MX 9 (cube a) 8
theorem natCube (a:Nat) (h:¬nDvd 3 a) : NAlt a := by
  intro no r
  exact FLT3Case1Replay.exportedNegative (fun f _=>f a h no r)
theorem signedCube (a:Code) (hn:Normal a) (h:¬nDvd 3 (mag a)) : SAlt a := by
  intro no k
  exact FLT3Case1Replay.exportedNegative (fun _ t=>t (fun f _=>f a.pos a.neg hn h no k))
theorem fullGraph (a b c:Code) (ha:Normal a) (hb:Normal b) (hc:Normal c)
    (h:¬nDvd 3 ((mag a*mag b)*mag c)) :
    ¬ Eqv (rawAdd (cubeC a) (cubeC b)) (cubeC c) := by
  intro e
  exact FLT3Case1Replay.exportedNegative (fun _ t=>t (fun _ f=>f a.pos a.neg b.pos b.neg c.pos c.neg ha hb hc h e))
theorem encMag (a:Int) : mag (encode a)=a.natAbs :=
  (natAbs_correct _ (encode_normal a)).symm.trans (congrArg Int.natAbs (decode_encode a))
theorem absNegNat (n:Nat) : (-(Int.ofNat n)).natAbs=n := by cases n <;> rfl
theorem absMul (a b:Int) : (a*b).natAbs=a.natAbs*b.natAbs := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => rfl
    | negSucc b =>
      change (-(Int.ofNat (a*(b+1)))).natAbs=a*(b+1)
      exact absNegNat _
  | negSucc a =>
    cases b with
    | ofNat b =>
      change (-(Int.ofNat ((a+1)*b))).natAbs=(a+1)*b
      exact absNegNat _
    | negSucc b => rfl
theorem threeMulNeg (k:Nat) : (3:Int)*(-(Int.ofNat k))= -(Int.ofNat (3*k)) := by cases k <;> rfl
theorem dvd3FromAbs (a:Int) (h:3∣a.natAbs) : (3:Int)∣a := by
  obtain ⟨k,e⟩:=h
  cases a with
  | ofNat n => exact ⟨Int.ofNat k,congrArg Int.ofNat e⟩
  | negSucc n => exact ⟨-(Int.ofNat k),(congrArg (fun z:Nat=>-(Int.ofNat z)) e).trans (threeMulNeg k).symm⟩
theorem absFromDvd3 (a:Int) (h:(3:Int)∣a) : 3∣a.natAbs := by
  obtain ⟨k,e⟩:=h
  exact ⟨k.natAbs,(congrArg Int.natAbs e).trans (absMul 3 k)⟩
theorem oneMul (a:Int) : 1*a=a := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (Nat.one_mul n)
  | negSucc n =>
    change -(Int.ofNat (1*(n+1)))=Int.negSucc n
    rw [Nat.one_mul]
    rfl
theorem natCubePow (a:Nat) : Nat.pow a 3=a*a*a := by
  change 1*a*a*a=a*a*a
  rw [Nat.one_mul]
theorem cubePow (a:Int) : Int.pow a 3=a*a*a := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (natCubePow n)
  | negSucc n => exact congrArg (fun t:Nat=>-(Int.ofNat t)) (natCubePow (n+1))
theorem cubeRead (a:Int) : decode (cubeC (encode a))=Int.pow a 3 := by
  rw [rawMul_correct,rawMul_correct,decode_encode]
  exact (cubePow a).symm
theorem exactCase1 {a b c:Int} (hdvd:¬(3:Int)∣a*b*c) : Int.pow a 3+Int.pow b 3≠Int.pow c 3 := by
  intro e
  apply fullGraph (encode a) (encode b) (encode c) (encode_normal _) (encode_normal _) (encode_normal _)
  · intro h
    apply hdvd
    apply dvd3FromAbs
    have h':3∣(mag (encode a)*mag (encode b))*mag (encode c):=(nDvdIff _ _).mp h
    rw [encMag,encMag,encMag] at h'
    rw [absMul,absMul]
    exact h'
  · apply (eqv_iff _ _).mpr
    rw [rawAdd_correct,cubeRead,cubeRead,cubeRead]
    exact e
#print axioms absMul
#print axioms dvd3FromAbs
#print axioms natCubePow
#print axioms Int.pow
#print axioms Nat.pow
#print axioms cubePow
#print axioms cubeRead
#print axioms fullGraph
end Peanlib.FLT3Case1Exact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let source := (Name.str (Name.num `_private.Mathlib.NumberTheory.FLT.Three 0) "fermatLastTheoremThree_case_1")
  unless source.toString == "_private.Mathlib.NumberTheory.FLT.Three.0.fermatLastTheoremThree_case_1" do throwError "source name mismatch"
  let proof := `Peanlib.FLT3Case1Exact.exactCase1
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
