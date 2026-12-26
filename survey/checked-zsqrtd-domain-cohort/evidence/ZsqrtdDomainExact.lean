import ZsqrtdDomainReplay
import ZsqrtdMulSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.ZsqrtdDomainExact
open Peanlib.ZsqrtdMulSupport Peanlib.SignedEncoding Peanlib.Compare
abbrev mag (a:Code) := a.pos+a.neg
abbrev zeroC : Code := ⟨0,0⟩
abbrev pairZero (a b:Code) := nPair (mag a=0) (mag b=0)
theorem fullGraph (d:Nat) (a b c e:Code) (hn:∀ n:Nat,d≠n*n)
    (ha:Normal a) (hb:Normal b) (hc:Normal c) (he:Normal e)
    (hr:Eqv (qReRaw (pc d) a b c e) zeroC) (hi:Eqv (qImRaw a b c e) zeroC) :
    (¬pairZero a b)→pairZero c e :=
  ZsqrtdDomainReplay.exportedNegative d a.pos a.neg b.pos b.neg c.pos c.neg e.pos e.neg hn ha hb hc he hr hi
theorem encMag (a:Int) : mag (encode a)=a.natAbs :=
  (natAbs_correct _ (encode_normal a)).symm.trans (congrArg Int.natAbs (decode_encode a))
theorem absZero (a:Int) (h:a.natAbs=0) : a=0 := by
  cases a with
  | ofNat n => exact congrArg Int.ofNat h
  | negSucc n => exact False.elim (Nat.noConfusion h)
theorem readPairZero {d:Int} (a:Zsqrtd d) (h:pairZero (qRe a) (qIm a)) : a=0 := by
  obtain ⟨r,i⟩:=(nAndIff Iff.rfl Iff.rfl).mp h
  exact ext (absZero a.re ((encMag a.re).symm.trans r)) (absZero a.im ((encMag a.im).symm.trans i))
theorem exactDomain {d:Nat} [dnsq:Zsqrtd.Nonsquare d] : ∀ {a b:Zsqrtd (Int.ofNat d)}, a*b=0→a=0∨b=0 := by
  intro a b e
  have hr:Eqv (qReRaw (pc d) (qRe a) (qIm a) (qRe b) (qIm b)) zeroC := by
    have h:=reMulGraph a b
    rw [e] at h
    exact h
  have hi:Eqv (qImRaw (qRe a) (qIm a) (qRe b) (qIm b)) zeroC := by
    have h:=imMulGraph a b
    rw [e] at h
    exact h
  have p:=fullGraph d (qRe a) (qIm a) (qRe b) (qIm b) (Zsqrtd.Nonsquare.ns d)
    (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) hr hi
  match Nat.decEq (mag (qRe a)) 0,Nat.decEq (mag (qIm a)) 0 with
  | .isTrue h,.isTrue k => exact Or.inl (readPairZero a ((nAndIff Iff.rfl Iff.rfl).mpr ⟨h,k⟩))
  | .isFalse h,_ => exact Or.inr (readPairZero b (p (fun q=>h ((nAndIff Iff.rfl Iff.rfl).mp q).1)))
  | _,.isFalse k => exact Or.inr (readPairZero b (p (fun q=>k ((nAndIff Iff.rfl Iff.rfl).mp q).2)))
end Peanlib.ZsqrtdDomainExact
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Zsqrtd.eq_zero_or_eq_zero_of_mul_eq_zero
  let proof := `Peanlib.ZsqrtdDomainExact.exactDomain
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
