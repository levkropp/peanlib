import PellFullSignedGenerationNative
import PellZPowerNative
import PellMinimumSupport
import Lean.Util.CollectAxioms
namespace Peanlib.PellGenerator
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedPell Peanlib.PellPowerNativeGraph Peanlib.PellZPowerSupport Peanlib.PellFundNative Peanlib.PellPositiveVariantNative Peanlib.PellZPowerNative Peanlib.PellFullSignedGenerationNative
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev GZW (D:Code) (A B:St) (E:Code) (C:St) : Prop :=
  NC (Normal E) (NC (ZP D A E C) (Either (EqState B C) (EqState B (negState C))))
abbrev GZ (D:Code) (A:St) : Prop := ∀ bp bn qp qn:Nat,
  Normal ⟨bp,bn⟩ → Normal ⟨qp,qn⟩ → NormRaw D (st bp bn qp qn) →
  NX fun ep => NX fun en => NX fun xp => NX fun xn => NX fun yp => NX fun yn => GZW D A (st bp bn qp qn) ⟨ep,en⟩ (st xp xn yp yn)
abbrev GCode (D:Code) (A:St):Prop:=NC (GtOne A.1) (NC (PPos A.2) (GZ D A))
abbrev ToFund := ∀ dp dn xp xn yp yn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) →
  GCode ⟨dp,dn⟩ (st xp xn yp yn) → FF ⟨dp,dn⟩ (st xp xn yp yn)
abbrev FromFund := ∀ dp dn xp xn yp yn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) →
  FF ⟨dp,dn⟩ (st xp xn yp yn) → GCode ⟨dp,dn⟩ (st xp xn yp yn)
abbrev UniqueG := ∀ dp dn xp xn yp yn up un vp vn:Nat,
  Normal ⟨dp,dn⟩ → Normal ⟨xp,xn⟩ → Normal ⟨yp,yn⟩ → NormRaw ⟨dp,dn⟩ (st xp xn yp yn) →
  Normal ⟨up,un⟩ → Normal ⟨vp,vn⟩ → NormRaw ⟨dp,dn⟩ (st up un vp vn) →
  GCode ⟨dp,dn⟩ (st xp xn yp yn) → GCode ⟨dp,dn⟩ (st up un vp vn) → EqState (st xp xn yp yn) (st up un vp vn)
abbrev ExistG := ∀ d t:Nat, NL 1 d → Peanlib.PellNonsquare.NS d →
  Peanlib.PellNonsquare.B d (Peanlib.PellNonsquare.count d) t →
  NX fun x => NX fun y => NC (NL x (Peanlib.PellNonsquare.Limit d t)) (NC (NL y (Peanlib.PellNonsquare.Limit d t))
    (NC (NC (Normal (natCode x)) (NC (Normal (natCode y)) (NC (NormRaw (natCode d) (natCode x,natCode y)) (GCode (natCode d) (natCode x,natCode y)))))
    (∀ up un vp vn:Nat, Normal ⟨up,un⟩ → Normal ⟨vp,vn⟩ → NormRaw (natCode d) (st up un vp vn) →
      GCode (natCode d) (st up un vp vn) → EqState (natCode x,natCode y) (st up un vp vn))))
abbrev Cert := NC Peanlib.PellMinimum.Cert (NC SBundle (NC ToFund (NC FromFund (NC UniqueG ExistG))))
theorem minCert (c:Cert):Peanlib.PellMinimum.Cert:=nleft c
theorem signedCert (c:Cert):SBundle:=nleft (nright c)
theorem toFundCert (c:Cert):ToFund:=nleft (nright (nright c))
theorem fromFundCert (c:Cert):FromFund:=nleft (nright (nright (nright c)))
theorem uniqueCert (c:Cert):UniqueG:=nleft (nright (nright (nright (nright c))))
def Generator {d:Int} (a:Sol d):Prop := 1<sx a ∧ 0<sy a ∧ ∀ b:Sol d,∃ n:Int,b=szpow a n ∨ b=sneg (szpow a n)
theorem genFromNative {d:Int} {a:Sol d} (h:Generator a) : GCode (encode d) (stateOf a.val) := by
  let D:=encode d
  let A:=stateOf a.val
  apply Peanlib.PellFundNative.nconj ((gtoneN _).mp h.1)
  apply Peanlib.PellFundNative.nconj ((posN _).mp h.2.1)
  intro bp bn qp qn hb hq hn
  let B:St:=st bp bn qp qn
  let z:Zsqrtd d:=⟨decode B.1,decode B.2⟩
  let b:Sol d:=⟨z,propertyOfRaw z (decodeNorm B hn)⟩
  have be:stateOf b.val=B:=Prod.ext (encode_decode B.1 hb) (encode_decode B.2 hq)
  obtain ⟨n,hh⟩:=h.2.2 b
  let E:=encode n
  let C:=stateOf (szpow a n).val
  have hz:ZP D A E C:=zrealize a n
  have hv:Either (EqState B C) (EqState B (negState C)) := by
    intro no
    cases hh with
    | inl e =>
      exact False.elim (no (eqState (be.symm.trans (congrArg (fun b:Sol d=>stateOf b.val) e))))
    | inr e =>
      exact eqState (be.symm.trans ((congrArg (fun b:Sol d=>stateOf b.val) e).trans (negCode (szpow a n))))
  intro no
  exact no E.pos (fun f=>f E.neg (fun f=>f C.1.pos (fun f=>f C.1.neg (fun f=>f C.2.pos (fun f=>f C.2.neg
    (Peanlib.PellFundNative.nconj (encode_normal _) (Peanlib.PellFundNative.nconj hz hv)))))))
theorem fromGen (c:Cert) {d:Int} {a:Sol d} (h:Generator a):Fund a := by
  let D:=encode d
  let A:=stateOf a.val
  have hf:=toFundCert c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a) (genFromNative h)
  refine ⟨h.1,h.2.1,?_⟩
  intro b hb
  let B:=stateOf b.val
  have hmin:MinF D A:=nright (nright hf)
  have hm:=hmin B.1.pos B.1.neg B.2.pos B.2.neg (encode_normal _) (encode_normal _) (baseNorm b) ((gtoneN _).mp hb)
  exact (magLeIff (gtonePos h.1) (gtonePos hb)).mp hm
theorem toGen (c:Cert) {d:Int} {a:Sol d} (h:Fund a):Generator a :=
  ⟨h.1,h.2.1,signedGenerate (signedCert c) h⟩
theorem genIff (c:Cert) {d:Int} (a:Sol d):Generator a ↔ Fund a := ⟨fromGen c,toGen c⟩
theorem unique (c:Cert) {d:Int} {a b:Sol d} (ha:Generator a) (hb:Generator b):a=b := by
  let D:=encode d
  let A:=stateOf a.val
  let B:=stateOf b.val
  have he:=uniqueCert c D.pos D.neg A.1.pos A.1.neg A.2.pos A.2.neg B.1.pos B.1.neg B.2.pos B.2.neg
    (encode_normal _) (encode_normal _) (encode_normal _) (baseNorm a)
    (encode_normal _) (encode_normal _) (baseNorm b) (genFromNative ha) (genFromNative hb)
  exact fromEqState he
theorem existsUnique (c:Cert) {d:Int} (hd:Int.lt 0 d) (hn:¬Peanlib.PellNonsquare.CleanSquare d):
    ∃! a:Sol d,Generator a := by
  obtain ⟨a,ha⟩:=Peanlib.PellMinimum.fundamental (minCert c) hd hn
  have hg:Generator a:=toGen c ha
  exact ⟨a,hg,fun b hb=>unique c hb hg⟩
end Peanlib.PellGenerator
#print axioms Peanlib.PellGenerator.genFromNative
#print axioms Peanlib.PellGenerator.fromGen
#print axioms Peanlib.PellGenerator.toGen
#print axioms Peanlib.PellGenerator.genIff
#print axioms Peanlib.PellGenerator.unique
#print axioms Peanlib.PellGenerator.existsUnique
