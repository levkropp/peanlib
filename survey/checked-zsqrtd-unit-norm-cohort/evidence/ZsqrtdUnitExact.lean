import ZsqrtdUnitReplay
import ZsqrtdUnitSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.ZsqrtdUnitExact
open Peanlib.ZsqrtdUnitSupport Peanlib.SignedEncoding Peanlib.Compare Peanlib.IntUnit
instance eqvStable (a b:Code) : Stable (Eqv a b) := by unfold Eqv; infer_instance
abbrev oneC : Code := ⟨1,0⟩
abbrev zeroC : Code := ⟨0,0⟩
abbrev invG (d a b c e:Code) := nPair (Eqv (qReRaw d a b c e) oneC) (Eqv (qImRaw a b c e) zeroC)
abbrev fwdG (d a b n:Code) : Prop := ∀ cp cn ep en:Nat,cp*cn=0→ep*en=0→Eqv (qReRaw d a b ⟨cp,cn⟩ ⟨ep,en⟩) oneC→
  Eqv (qImRaw a b ⟨cp,cn⟩ ⟨ep,en⟩) zeroC→n.pos+n.neg=1
abbrev revG (d a b n:Code) := nPair (n.pos=1→invG d a b a (rawNeg b)) (n.neg=1→invG d a b (rawNeg a) b)
theorem fullGraph {d:Int} (x:Zsqrtd d) : nPair (fwdG (encode d) (qRe x) (qIm x) (qNr x)) (revG (encode d) (qRe x) (qIm x) (qNr x)) :=
  ZsqrtdUnitReplay.exportedNegative (encode d).pos (encode d).neg (qRe x).pos (qRe x).neg (qIm x).pos (qIm x).neg (qNr x).pos (qNr x).neg
    (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) (normGraph x)
theorem unitForward {d:Int} {x:Zsqrtd d} (h:qUnit x) : x.norm.natAbs=1 := by
  obtain ⟨u,rfl⟩ := h
  let x:=u.val
  let y:=u.inv
  have re : Eqv (qReRaw (encode d) (qRe x) (qIm x) (qRe y) (qIm y)) oneC := by
    have g:=reMulGraph x y
    rw [show x*y=1 from u.val_inv] at g
    exact g
  have im : Eqv (qImRaw (qRe x) (qIm x) (qRe y) (qIm y)) zeroC := by
    have g:=imMulGraph x y
    rw [show x*y=1 from u.val_inv] at g
    exact g
  have hsum :(qNr x).pos+(qNr x).neg=1 :=
    Stable.take (fun k=>fullGraph x (fun f _=>k (f (qRe y).pos (qRe y).neg (qIm y).pos (qIm y).neg
      (encode_normal _) (encode_normal _) re im)))
  exact (normAbsCode x).trans hsum
theorem graphConj {d:Int} (x:Zsqrtd d) (h:(qNr x).pos=1) : invG (encode d) (qRe x) (qIm x) (qRe x) (rawNeg (qIm x)) := by
  intro bad
  exact fullGraph x (fun _ g=>g (fun f _=>f h bad))
theorem graphNegConj {d:Int} (x:Zsqrtd d) (h:(qNr x).neg=1) : invG (encode d) (qRe x) (qIm x) (rawNeg (qRe x)) (qIm x) := by
  intro bad
  exact fullGraph x (fun _ g=>g (fun _ f=>f h bad))
theorem unitReverse {d:Int} {x:Zsqrtd d} (h:x.norm.natAbs=1) : qUnit x := by
  have hsum : (qNr x).pos+(qNr x).neg=1 := (normAbsCode x).symm.trans h
  rcases normal_split (qNr x).pos (qNr x).neg (encode_normal _) with hp | hn
  · have h1 : (qNr x).neg=1 := (Nat.zero_add _).symm.trans ((congrArg (·+(qNr x).neg) hp).symm.trans hsum)
    let y:Zsqrtd d := ⟨-x.re,x.im⟩
    have yre : qRe y=rawNeg (qRe x) := encNeg x.re
    have yim : qIm y=qIm x := rfl
    obtain ⟨hr,hi⟩ := (nAndIff Iff.rfl Iff.rfl).mp (graphNegConj x h1)
    have hr' : Eqv (qReRaw (encode d) (qRe x) (qIm x) (qRe y) (qIm y)) oneC := by rw [yre,yim];exact hr
    have hi' : Eqv (qImRaw (qRe x) (qIm x) (qRe y) (qIm y)) zeroC := by rw [yre,yim];exact hi
    have e : x*y=1 := decodeProd1 hr' hi'
    exact ⟨⟨x,y,e,(qMulComm y x).trans e⟩,rfl⟩
  · have h1 : (qNr x).pos=1 := (Nat.add_zero _).symm.trans ((congrArg ((qNr x).pos+·) hn).symm.trans hsum)
    let y:Zsqrtd d := ⟨x.re,-x.im⟩
    have yre : qRe y=qRe x := rfl
    have yim : qIm y=rawNeg (qIm x) := encNeg x.im
    obtain ⟨hr,hi⟩ := (nAndIff Iff.rfl Iff.rfl).mp (graphConj x h1)
    have hr' : Eqv (qReRaw (encode d) (qRe x) (qIm x) (qRe y) (qIm y)) oneC := by rw [yre,yim];exact hr
    have hi' : Eqv (qImRaw (qRe x) (qIm x) (qRe y) (qIm y)) zeroC := by rw [yre,yim];exact hi
    have e : x*y=1 := decodeProd1 hr' hi'
    exact ⟨⟨x,y,e,(qMulComm y x).trans e⟩,rfl⟩
theorem exactNormOne {d:Int} {x:Zsqrtd d} : x.norm.natAbs=1↔qUnit x := ⟨unitReverse,unitForward⟩
theorem exactUnitNorm {d:Int} (x:Zsqrtd d) : qUnit x↔iUnit x.norm := exactNormOne.symm.trans
  (intUnitMagCF Replay_divext_auto_8023228f2c6e6f69.exportedNegative Replay_zxgcd_auto_458331cfd9516096.exportedNegative x.norm).symm
end Peanlib.ZsqrtdUnitExact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`Zsqrtd.norm_eq_one_iff,`Peanlib.ZsqrtdUnitExact.exactNormOne),(`Zsqrtd.isUnit_iff_norm_isUnit,`Peanlib.ZsqrtdUnitExact.exactUnitNorm)] do
    let o ← getConstInfo source
    let p ← getConstInfo proof
    let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}"
    let ax ← collectAxioms proof
    unless ax.isEmpty do throwError "axioms {proof}: {ax}"
    logInfo m!"normalized exact zero-axiom {source} <- {proof}"
#print axioms Peanlib.ZsqrtdUnitExact.unitForward
#print axioms Peanlib.ZsqrtdUnitExact.unitReverse
