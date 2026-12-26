import ZsqrtdAddReplay
import ZsqrtdOrderExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.ZsqrtdAddExact
open Peanlib.ZsqrtdOrderExact Peanlib.ZsqrtdUnitSupport Peanlib.SignedEncoding Peanlib.Compare
theorem fullGraph (d:Nat) (a b u v r i:Code) (ha:Normal a) (hb:Normal b) (hu:Normal u) (hv:Normal v)
    (h:NG d 1 a b) (k:NG d 1 u v) (hr:Normal r) (hi:Normal i)
    (g:Eqv (rawAdd a u) r) (q:Eqv (rawAdd b v) i) : NG d 1 r i :=
  ZsqrtdAddReplay.exportedNegative d a.pos a.neg b.pos b.neg u.pos u.neg v.pos v.neg r.pos r.neg i.pos i.neg ha hb hu hv h k hr hi g q
abbrev qAdd {d:Int} (a b:Zsqrtd d) : Zsqrtd d := ⟨a.re+b.re,a.im+b.im⟩
theorem addGraph (a b:Int) : Eqv (rawAdd (encode a) (encode b)) (encode (a+b)) := by
  apply (eqv_iff _ _).mpr
  rw [rawAdd_correct,decode_encode,decode_encode,decode_encode]
theorem exactAdd {d:Nat} {a b:Zsqrtd (Int.ofNat d)} (ha:Zsqrtd.Nonneg a) (hb:Zsqrtd.Nonneg b) : Zsqrtd.Nonneg (qAdd a b) := by
  apply (graphIff d 1 (qAdd a b).re (qAdd a b).im).mp
  exact fullGraph d (qRe a) (qIm a) (qRe b) (qIm b) (qRe (qAdd a b)) (qIm (qAdd a b))
    (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) ((graphIff d 1 a.re a.im).mpr ha) ((graphIff d 1 b.re b.im).mpr hb)
    (encode_normal _) (encode_normal _) (addGraph a.re b.re) (addGraph a.im b.im)
theorem exactMixed {d:Nat} {x y z w:Nat}
    (xy:Zsqrtd.Nonneg (⟨Int.ofNat x,-Int.ofNat y⟩:Zsqrtd (Int.ofNat d)))
    (zw:Zsqrtd.Nonneg (⟨-Int.ofNat z,Int.ofNat w⟩:Zsqrtd (Int.ofNat d))) :
    Zsqrtd.Nonneg (qAdd (⟨Int.ofNat x,-Int.ofNat y⟩:Zsqrtd (Int.ofNat d)) ⟨-Int.ofNat z,Int.ofNat w⟩) :=
  exactAdd xy zw
end Peanlib.ZsqrtdAddExact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[ (`Zsqrtd.Nonneg.add,`Peanlib.ZsqrtdAddExact.exactAdd),(`Zsqrtd.nonneg_add_lem,`Peanlib.ZsqrtdAddExact.exactMixed)] do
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
