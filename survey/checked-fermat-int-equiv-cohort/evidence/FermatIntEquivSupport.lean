import FermatBasicSupport
import FermatFourSupport
import SignedEncoding
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.FermatIntEquiv
open Peanlib.FermatBasic Peanlib.FermatFour Peanlib.Compare Peanlib.ENatPow Peanlib.SignedEncoding
abbrev GP (r X p q:Nat) : Prop := nPair (p+q=X) (nPair (p*q=0) (r=0→q=0))
abbrev SG (r X p q:Nat) : Prop := p+q=X ∧ p*q=0 ∧ (r=0→q=0)
theorem gpIff (r X p q:Nat) : GP r X p q↔SG r X p q := nAndIff Iff.rfl (nAndIff Iff.rfl Iff.rfl)
abbrev ZF (n:Nat) : Prop := ∀ a b c x y z r ap an bp bn cp cn:Nat,
  a≠0→b≠0→c≠0→PowG a n x→PowG b n y→PowG c n z→nRem n 2 r→GP r x ap an→GP r y bp bn→GP r z cp cn→
  (ap+bp)+cn=(an+bn)+cp→False
abbrev IF (n:Nat) : Prop := ∀ a b c:Int, a≠0→b≠0→c≠0→Int.add (Int.pow a n) (Int.pow b n)≠Int.pow c n
theorem encodePositive (r A:Nat) : GP r A (encode (Int.ofNat A)).pos (encode (Int.ofNat A)).neg :=
  (gpIff _ _ _ _).mpr ⟨Nat.add_zero _,Nat.mul_zero _,fun _=>rfl⟩
theorem encodeNegOfNat (A:Nat) : encode (-Int.ofNat A)=⟨0,A⟩ := by
  cases A <;> rfl
theorem decodeNegOfNat (A:Nat) : decode ⟨0,A⟩ = -Int.ofNat A := by
  cases A with
  | zero => rfl
  | succ a => exact Peanis.Analysis.Difference.neg a
theorem powerView (a:Int) (n r:Nat) (hr:nRem n 2 r) :
    GP r (Nat.pow a.natAbs n) (encode (Int.pow a n)).pos (encode (Int.pow a n)).neg := by
  cases a with
  | ofNat a => exact encodePositive r (Nat.pow a n)
  | negSucc a =>
    let A := Nat.pow a.succ n
    have hrem := (nmodIff n 2 r).mp hr
    cases Nat.decEq (n%2) 0 with
    | isTrue h =>
      have e : Int.pow (Int.negSucc a) n=Int.ofNat A := if_pos h
      rw [e]
      exact encodePositive r A
    | isFalse h =>
      have e : Int.pow (Int.negSucc a) n= -Int.ofNat A := if_neg h
      rw [e,encodeNegOfNat]
      exact (gpIff _ _ _ _).mpr ⟨Nat.zero_add _,Nat.zero_mul _,fun hr0=>False.elim (h (hrem.symm.trans hr0))⟩
theorem signedPowerWitness (a n r X p q:Nat) (ha:a≠0) (hr:nRem n 2 r)
    (hx:PowG a n X) (hp:GP r X p q) :
    ∃ w:Int,w≠0∧w.natAbs=a∧decode ⟨p,q⟩=Int.pow w n := by
  have H := (gpIff r X p q).mp hp
  have xeq := (powGraph a n X).mp hx
  cases Nat.decEq q 0 with
  | isTrue hq =>
    have pe : p=X := (Nat.add_zero p).symm.trans ((congrArg (p+·) hq).symm.trans H.1)
    refine ⟨Int.ofNat a,fun e=>ha (Int.ofNat.inj e),rfl,?_⟩
    subst q
    exact (Peanis.Analysis.Difference.pos p).trans (congrArg Int.ofNat (pe.trans xeq))
  | isFalse hq =>
    have hp0 : p=0 := (normal_split p q H.2.1).elim id (fun r=>False.elim (hq r))
    have qe : q=X := (Nat.zero_add q).symm.trans ((congrArg (·+q) hp0).symm.trans H.1)
    have rne : r≠0 := fun e=>hq (H.2.2 e)
    have hne : n%2≠0 := fun e=>rne (((nmodIff n 2 r).mp hr).trans e)
    subst p
    cases a with
    | zero => exact False.elim (ha rfl)
    | succ a =>
      have powE : Int.pow (Int.negSucc a) n= -Int.ofNat (Nat.pow a.succ n) := if_neg hne
      have ne : Int.negSucc a ≠ 0 := by intro h; cases h
      exact ⟨Int.negSucc a,ne,rfl,(decodeNegOfNat q).trans ((congrArg (fun t:Nat=> -Int.ofNat t) (qe.trans xeq)).trans powE.symm)⟩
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
end Peanlib.FermatIntEquiv
#print axioms Peanlib.FermatIntEquiv.gpIff
#print axioms Peanlib.FermatIntEquiv.encodePositive
#print axioms Peanlib.FermatIntEquiv.encodeNegOfNat
#print axioms Peanlib.FermatIntEquiv.decodeNegOfNat
#print axioms Peanlib.FermatIntEquiv.powerView
#print axioms Peanlib.FermatIntEquiv.signedPowerWitness
#print axioms Peanlib.FermatIntEquiv.nativeToSigned
#print axioms Peanlib.FermatIntEquiv.signedToNative
