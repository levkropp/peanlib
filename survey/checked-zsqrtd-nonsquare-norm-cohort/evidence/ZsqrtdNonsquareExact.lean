import ZsqrtdNonsquareReplay
import ZsqrtdNonsquareSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.ZsqrtdNonsquare
open Peanlib.Compare Peanlib.SignedEncoding Peanlib.SignedMagnitude
theorem signedGraph (p q a b:Nat) (hn:p*q=0) (hs:NS p q) : NormZero p q a b↔a=0∧b=0 := by
  constructor
  · intro h
    apply (nAndIff Iff.rfl Iff.rfl).mp
    intro k
    exact ZsqrtdNonsquareReplay.exportedNegative (fun f _=>f p q a b hn hs (fun forward _=>forward h k))
  · intro h
    exact Stable.take (fun bad=>ZsqrtdNonsquareReplay.exportedNegative (fun f _=>f p q a b hn hs (fun _ backward=>bad (backward ((nAndIff Iff.rfl Iff.rfl).mpr h)))))
theorem graphNat (d a b:Nat) (hs:NSNat d) (h:a*a=d*(b*b)) : a=0∧b=0 := by
  apply (nAndIff Iff.rfl Iff.rfl).mp
  intro k
  exact ZsqrtdNonsquareReplay.exportedNegative (fun _ t=>t (fun f _=>f d a b hs h k))
theorem graphNoPositive (d a b:Nat) (hs:NSNat d) : (a+1)*(a+1)≠d*((b+1)*(b+1)) := by
  intro h
  exact ZsqrtdNonsquareReplay.exportedNegative (fun _ t=>t (fun _ u=>u (fun f _=>f d a b hs h)))
theorem graphPos (d:Nat) (hs:NSNat d) : 0<d := by
  apply (nltIff _ _).mp
  intro k
  exact ZsqrtdNonsquareReplay.exportedNegative (fun _ t=>t (fun _ u=>u (fun _ f=>f d hs k)))
theorem exactNormZero {d:Int} (h_nonsquare:∀ n:Int,d≠n*n) (a:Zsqrtd d) : a.norm=0↔a=0 :=
  (normZeroGraph a).trans ((signedGraph _ _ _ _ (encode_normal _) (nsGraph h_nonsquare)).trans (magZero a))
theorem exactNatZero {d:Nat} [dnsq:Zsqrtd.Nonsquare d] {x y:Nat} (h:x*x=d*y*y) : x=0∧y=0 :=
  graphNat d x y (Zsqrtd.Nonsquare.ns d) (h.trans (natMulAssocClean _ _ _))
theorem exactIntZero {d:Nat} [dnsq:Zsqrtd.Nonsquare d] {x y:Int} (h:x*x=Int.ofNat d*y*y) : x=0∧y=0 := by
  have e:=graphNat d x.natAbs y.natAbs (Zsqrtd.Nonsquare.ns d) (signedSquareNat h)
  exact ⟨(natAbsZeroCF _).mp e.1,(natAbsZeroCF _).mp e.2⟩
theorem exactNoPositive {d:Nat} [dnsq:Zsqrtd.Nonsquare d] (x y:Nat) : (x+1)*(x+1)≠d*(y+1)*(y+1) := by
  intro h
  exact graphNoPositive d x y (Zsqrtd.Nonsquare.ns d) (h.trans (natMulAssocClean _ _ _))
theorem exactPos {d:Nat} [dnsq:Zsqrtd.Nonsquare d] : 0<d := graphPos d (Zsqrtd.Nonsquare.ns d)
end Peanlib.ZsqrtdNonsquare
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  for (source,proof) in #[(`Zsqrtd.norm_eq_zero,`Peanlib.ZsqrtdNonsquare.exactNormZero),(`Zsqrtd.divides_sq_eq_zero,`Peanlib.ZsqrtdNonsquare.exactNatZero),(`Zsqrtd.divides_sq_eq_zero_z,`Peanlib.ZsqrtdNonsquare.exactIntZero),(`Zsqrtd.not_divides_sq,`Peanlib.ZsqrtdNonsquare.exactNoPositive),(`Zsqrtd.d_pos,`Peanlib.ZsqrtdNonsquare.exactPos)] do
    let o ← getConstInfo source
    let p ← getConstInfo proof
    let .ok true := Kernel.isDefEq env {} o.type p.type | throwError "type mismatch {source}"
    let ax ← collectAxioms proof
    unless ax.isEmpty do throwError "axioms {proof}: {ax}"
    logInfo m!"normalized exact zero-axiom {source} <- {proof}"
