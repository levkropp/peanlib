import RatFLTCleanSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.RatFLTClean
open Peanlib.RatPowerSupport Peanlib.RatPowerCompare Peanlib.SignedEncoding
abbrev ZF (n:Nat) : Prop := ∀ a b c x y z r ap an bp bn cp cn:Nat,
  a≠0→b≠0→c≠0→PowG a n x→PowG b n y→PowG c n z→nRem n 2 r→GP r x ap an→GP r y bp bn→GP r z cp cn→
  (ap+bp)+cn=(an+bn)+cp→False
abbrev IF (n:Nat) : Prop := ∀ a b c:Int, a≠0→b≠0→c≠0→Int.add (Int.pow a n) (Int.pow b n)≠Int.pow c n
theorem nativeToSigned {n:Nat} (H:IF n) : ZF n := by
  intro a b c x y z r ap an bp bn cp cn ha hb hc hx hy hz hr hap hbp hcp he
  obtain ⟨A,ha0,_,hA⟩ := signedPowerWitness a n r x ap an ha hr hx hap
  obtain ⟨B,hb0,_,hB⟩ := signedPowerWitness b n r y bp bn hb hr hy hbp
  obtain ⟨C,hc0,_,hC⟩ := signedPowerWitness c n r z cp cn hc hr hz hcp
  have eqs : Eqv (rawAdd ⟨ap,an⟩ ⟨bp,bn⟩) ⟨cp,cn⟩ := he
  have E := (eqv_iff _ _).mp eqs
  have E1 : Int.add (Int.pow A n) (Int.pow B n)=decode (rawAdd ⟨ap,an⟩ ⟨bp,bn⟩) :=
    (congrArg (·+Int.pow B n) hA.symm).trans ((congrArg (decode ⟨ap,an⟩+·) hB.symm).trans (rawAdd_correct _ _).symm)
  exact H A B C ha0 hb0 hc0 (E1.trans (E.trans hC))
theorem signedToNative {n:Nat} (H:ZF n) : IF n := by
  intro a b c ha hb hc h
  let r : Nat := n%2
  let p := encode (Int.pow a n)
  let q := encode (Int.pow b n)
  let t := encode (Int.pow c n)
  have e : Eqv (rawAdd p q) t := (eqv_iff _ _).mpr ((rawAdd_correct p q).trans
    ((congrArg (·+decode q) (decode_encode (Int.pow a n))).trans
      ((congrArg (Int.pow a n+·) (decode_encode (Int.pow b n))).trans (h.trans (decode_encode (Int.pow c n)).symm))))
  have hr : nRem n 2 r := (nmodIff _ _ _).mpr rfl
  exact H a.natAbs b.natAbs c.natAbs _ _ _ r p.pos p.neg q.pos q.neg t.pos t.neg
    (absNonzero a ha) (absNonzero b hb) (absNonzero c hc)
    (powReal a.natAbs n) (powReal b.natAbs n) (powReal c.natAbs n) hr
    (powerView a n r hr) (powerView b n r hr) (powerView c n r hr) e
end Peanlib.RatFLTClean
#print axioms Peanlib.RatFLTClean.nativeToSigned
#print axioms Peanlib.RatFLTClean.signedToNative
