import ZsqrtdStrictReplay
import ZsqrtdMulSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.ZsqrtdStrictExact
open Peanlib.ZsqrtdMulSupport Peanlib.SignedEncoding Peanlib.Compare
abbrev strictG (d:Nat) (a b:Code) := ¬ NG d 1 (rawNeg a) (rawNeg b)
abbrev qSub {d:Int} (a b:Zsqrtd d) : Zsqrtd d := ⟨a.re-b.re,a.im-b.im⟩
theorem encNeg (a:Int) : encode (-a)=rawNeg (encode a) := by
  cases a with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl
theorem intZeroAdd (a:Int) : 0+a=a := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat (Nat.zero_add n)
  | negSucc n => rfl
theorem intZeroSub (a:Int) : 0-a= -a := by
  rw [Int.sub_eq_add_neg]
  exact intZeroAdd _
theorem quadZeroSub {d:Int} (a:Zsqrtd d) : qSub 0 a= -a :=
  ext (intZeroSub a.re) (intZeroSub a.im)
theorem graphStrict {d:Nat} (a:Zsqrtd (Int.ofNat d)) : strictG d (qRe a) (qIm a) ↔ ¬ Zsqrtd.Nonneg (-a) := by
  have E:=graphIff d 1 (-a.re) (-a.im)
  rw [encNeg,encNeg] at E
  exact ⟨fun h k=>h (E.mpr k),fun h k=>h (E.mp k)⟩
theorem fullGraph (d:Nat) (a b c e r i:Code) (hn:∀ n:Nat,d≠n*n)
    (ha:Normal a) (hb:Normal b) (hc:Normal c) (he:Normal e) (hr:Normal r) (hi:Normal i)
    (h:strictG d a b) (k:strictG d c e)
    (re:Eqv (qReRaw (pc d) a b c e) r) (im:Eqv (qImRaw a b c e) i) : strictG d r i :=
  ZsqrtdStrictReplay.exportedNegative d a.pos a.neg b.pos b.neg c.pos c.neg e.pos e.neg r.pos r.neg i.pos i.neg
    hn ha hb hc he hr hi h k re im
theorem exactStrict {d:Nat} [dnsq:Zsqrtd.Nonsquare d] (a b:Zsqrtd (Int.ofNat d))
    (ha:¬Zsqrtd.Nonneg (qSub 0 a)) (hb:¬Zsqrtd.Nonneg (qSub 0 b)) : ¬Zsqrtd.Nonneg (qSub 0 (a*b)) := by
  rw [quadZeroSub] at ha hb
  rw [quadZeroSub]
  apply (graphStrict (a*b)).mp
  exact fullGraph d (qRe a) (qIm a) (qRe b) (qIm b) (qRe (a*b)) (qIm (a*b)) (Zsqrtd.Nonsquare.ns d)
    (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _)
    ((graphStrict a).mpr ha) ((graphStrict b).mpr hb) (reMulGraph a b) (imMulGraph a b)
#print axioms encNeg
#print axioms intZeroSub
#print axioms quadZeroSub
#print axioms graphStrict
#print axioms fullGraph
end Peanlib.ZsqrtdStrictExact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Zsqrtd.mul_pos
  let proof := `Peanlib.ZsqrtdStrictExact.exactStrict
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
