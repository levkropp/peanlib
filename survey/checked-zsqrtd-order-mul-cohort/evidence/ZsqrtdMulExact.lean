import ZsqrtdMulReplay
import ZsqrtdMulSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.ZsqrtdMulExact
open Peanlib.ZsqrtdMulSupport Peanlib.SignedEncoding Peanlib.Compare
abbrev qSub {d:Int} (a b:Zsqrtd d) : Zsqrtd d := ⟨a.re-b.re,a.im-b.im⟩
theorem fullGraph (d:Nat) (a b u v r i:Code) (ha:Normal a) (hb:Normal b) (hu:Normal u) (hv:Normal v)
    (h:NG d 1 a b) (k:NG d 1 u v) (hr:Normal r) (hi:Normal i)
    (g:Eqv (qReRaw (pc d) a b u v) r) (q:Eqv (qImRaw a b u v) i) : NG d 1 r i := by
  intro no
  exact ZsqrtdMulReplay.exportedNegative (fun _ t=>t (fun _ f=>f d a.pos a.neg b.pos b.neg u.pos u.neg v.pos v.neg r.pos r.neg i.pos i.neg ha hb hu hv h k hr hi g q no))
theorem exactMul {d:Nat} {a b:Zsqrtd (Int.ofNat d)} (ha:Zsqrtd.Nonneg a) (hb:Zsqrtd.Nonneg b) : Zsqrtd.Nonneg (a*b) := by
  apply (graphIff d 1 (a*b).re (a*b).im).mp
  exact fullGraph d (qRe a) (qIm a) (qRe b) (qIm b) (qRe (a*b)) (qIm (a*b))
    (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) ((graphIff d 1 a.re a.im).mpr ha) ((graphIff d 1 b.re b.im).mpr hb)
    (encode_normal _) (encode_normal _) (reMulGraph a b) (imMulGraph a b)
theorem positivePair (d x y:Nat) : Zsqrtd.Nonneg (⟨Int.ofNat x,Int.ofNat y⟩:Zsqrtd (Int.ofNat d)) :=
  True.intro
theorem exactScalar {d:Nat} {a:Zsqrtd (Int.ofNat d)} {n:Nat} (ha:Zsqrtd.Nonneg a) :
    Zsqrtd.Nonneg ((⟨Int.ofNat n,0⟩:Zsqrtd (Int.ofNat d))*a) :=
  exactMul (positivePair d n 0) ha
theorem exactSqrt {d:Nat} {a:Zsqrtd (Int.ofNat d)} (ha:Zsqrtd.Nonneg a) :
    Zsqrtd.Nonneg ((⟨0,1⟩:Zsqrtd (Int.ofNat d))*a) :=
  exactMul (positivePair d 0 1) ha
theorem exactPositiveLeft {d:Nat} {x y:Nat} {a:Zsqrtd (Int.ofNat d)} (ha:Zsqrtd.Nonneg a) :
    Zsqrtd.Nonneg ((⟨Int.ofNat x,Int.ofNat y⟩:Zsqrtd (Int.ofNat d))*a) :=
  exactMul (positivePair d x y) ha
theorem intSubZero (a:Int) : a-0=a := by
  rw [Int.sub_eq_add_neg]
  exact Int.add_zero a
theorem quadSubZero {d:Int} (a:Zsqrtd d) : qSub a 0=a :=
  ext (intSubZero a.re) (intSubZero a.im)
theorem exactMulNonneg {d:Nat} (a b:Zsqrtd (Int.ofNat d)) :
    Zsqrtd.Nonneg (qSub a 0)→Zsqrtd.Nonneg (qSub b 0)→Zsqrtd.Nonneg (qSub (a*b) 0) := by
  intro ha hb
  rw [quadSubZero] at ha hb
  rw [quadSubZero]
  exact exactMul ha hb
end Peanlib.ZsqrtdMulExact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[ (`Zsqrtd.nonneg_mul,`Peanlib.ZsqrtdMulExact.exactMul),(`Zsqrtd.nonneg_smul,`Peanlib.ZsqrtdMulExact.exactScalar),(`Zsqrtd.nonneg_muld,`Peanlib.ZsqrtdMulExact.exactSqrt),(`Zsqrtd.nonneg_mul_lem,`Peanlib.ZsqrtdMulExact.exactPositiveLeft),(`Zsqrtd.mul_nonneg,`Peanlib.ZsqrtdMulExact.exactMulNonneg)] do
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
