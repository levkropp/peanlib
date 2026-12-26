import ZsqrtdAntiReplay
import ZsqrtdOrderExact
import ZsqrtdScalarExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.ZsqrtdAntiExact
open Peanlib.ZsqrtdOrderExact Peanlib.ZsqrtdScalarExact Peanlib.ZsqrtdUnitSupport Peanlib.SignedEncoding Peanlib.Compare Peanlib.GaussianEuclidCoordinate Peanlib.SignedMagnitude Peanlib.SignedBits
abbrev ZeroGraph (a b:Code) := nPair (a.pos=0) (nPair (a.neg=0) (nPair (b.pos=0) (b.neg=0)))
theorem fullGraph (d:Nat) (hns:∀ n:Nat,d≠n*n) (a b:Code) (h:NG d 1 a b) (k:NG d 1 (rawNeg a) (rawNeg b)) : ZeroGraph a b :=
  ZsqrtdAntiReplay.exportedNegative d a.pos a.neg b.pos b.neg hns h k
theorem exactAnti {d:Nat} [dnsq:Zsqrtd.Nonsquare d] : ∀ {a:Zsqrtd (Int.ofNat d)},Zsqrtd.Nonneg a→Zsqrtd.Nonneg (-a)→a=0 := by
  intro a h k
  have p := (graphIff d 1 a.re a.im).mpr h
  have q := (graphIff d 1 (-a.re) (-a.im)).mpr k
  rw [encNeg,encNeg] at q
  obtain ⟨r,s,u,v⟩:=(nAndIff Iff.rfl (nAndIff Iff.rfl (nAndIff Iff.rfl Iff.rfl))).mp (fullGraph d (Zsqrtd.Nonsquare.ns d) _ _ p q)
  apply (Peanlib.ZsqrtdNonsquare.magZero a).mp
  constructor
  · rw [←encMag a.re]
    change (encode a.re).pos+(encode a.re).neg=0
    rw [r,s]
  · rw [←encMag a.im]
    change (encode a.im).pos+(encode a.im).neg=0
    rw [u,v]
theorem intNegSubSwap (a b:Int) : -(a-b)=b-a := by
  rw [Int.sub_eq_add_neg,Int.sub_eq_add_neg,negAdd,Int.neg_neg]
  exact intAddCommCF (-a) b
abbrev qSub {d:Int} (a b:Zsqrtd d) : Zsqrtd d := ⟨a.re-b.re,a.im-b.im⟩
theorem quadNegSubSwap {d:Int} (a b:Zsqrtd d) : -(qSub a b)=qSub b a :=
  ext (intNegSubSwap a.re b.re) (intNegSubSwap a.im b.im)
theorem exactLeAnti {d:Nat} [dnsq:Zsqrtd.Nonsquare d] {a b:Zsqrtd (Int.ofNat d)} (ab:Zsqrtd.Nonneg (qSub b a)) (ba:Zsqrtd.Nonneg (qSub a b)) : a=b := by
  have h:Zsqrtd.Nonneg (qSub a b):=ba
  have k:Zsqrtd.Nonneg (-(qSub a b)):=by rw [quadNegSubSwap]; exact ab
  have z:=exactAnti h k
  exact ext (subZeroEqCF (congrArg Zsqrtd.re z)) (subZeroEqCF (congrArg Zsqrtd.im z))
#print axioms intNegSubSwap
#print axioms quadNegSubSwap
#print axioms Peanlib.SignedMagnitude.subZeroEqCF
#print axioms Int.neg_neg
#print axioms Int.sub_eq_add_neg
#print axioms Peanlib.GaussianEuclidCoordinate.negAdd
end Peanlib.ZsqrtdAntiExact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[ (`Zsqrtd.nonneg_antisymm,`Peanlib.ZsqrtdAntiExact.exactAnti),(`Zsqrtd.le_antisymm,`Peanlib.ZsqrtdAntiExact.exactLeAnti)] do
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
