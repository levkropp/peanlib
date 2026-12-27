import TranslationClassReplay
import ZsqrtdMulSupport
namespace Peanlib.QuadOrderTranslationRecovered
open Peanlib.Compare Peanlib.SignedEncoding Peanlib.ZsqrtdMulSupport
abbrev diff (b a:Code) := rawAdd b (rawNeg a)
abbrev shiftDiff (b a c:Code) := diff (rawAdd b c) (rawAdd a c)
abbrev ShiftPart (a b c r t:Code) := nPair (Normal r) (nPair (Normal t) (nPair (Eqv (diff b a) r) (Eqv (shiftDiff b a c) t)))
abbrev ShiftLaw := ∀ d ap an bp bn cp cn up un vp vn wp wn rp rn ip iN sp sn jp jn:Nat,
 Normal ⟨rp,rn⟩→Normal ⟨sp,sn⟩→Eqv (diff ⟨bp,bn⟩ ⟨ap,an⟩) ⟨rp,rn⟩→Eqv (shiftDiff ⟨bp,bn⟩ ⟨ap,an⟩ ⟨cp,cn⟩) ⟨sp,sn⟩→
 Normal ⟨ip,iN⟩→Normal ⟨jp,jn⟩→Eqv (diff ⟨vp,vn⟩ ⟨up,un⟩) ⟨ip,iN⟩→Eqv (shiftDiff ⟨vp,vn⟩ ⟨up,un⟩ ⟨wp,wn⟩) ⟨jp,jn⟩→
 nPair (NG d 1 ⟨rp,rn⟩ ⟨ip,iN⟩→NG d 1 ⟨sp,sn⟩ ⟨jp,jn⟩) (NG d 1 ⟨sp,sn⟩ ⟨jp,jn⟩→NG d 1 ⟨rp,rn⟩ ⟨ip,iN⟩)
abbrev ZeroLaw := ∀ d ap an up un rp rn ip iN:Nat,
 Normal ⟨ap,an⟩→Normal ⟨up,un⟩→Normal ⟨rp,rn⟩→Normal ⟨ip,iN⟩→Eqv (diff ⟨ap,an⟩ ⟨0,0⟩) ⟨rp,rn⟩→Eqv (diff ⟨up,un⟩ ⟨0,0⟩) ⟨ip,iN⟩→
 nPair (NG d 1 ⟨ap,an⟩ ⟨up,un⟩→NG d 1 ⟨rp,rn⟩ ⟨ip,iN⟩) (NG d 1 ⟨rp,rn⟩ ⟨ip,iN⟩→NG d 1 ⟨ap,an⟩ ⟨up,un⟩)
abbrev Cert := nPair ShiftLaw ZeroLaw
theorem checked : Cert := TranslationClassReplay.exportedNegative
theorem lft {P Q:Prop}[Stable P](h:nPair P Q):P:=Stable.take (fun no=>h (fun p _=>no p))
theorem rgt {P Q:Prop}[Stable Q](h:nPair P Q):Q:=Stable.take (fun no=>h (fun _ q=>no q))
theorem shiftCF : ShiftLaw := lft checked
theorem zeroCF : ZeroLaw := rgt checked
def qZero {d:Int}:Zsqrtd d := ⟨0,0⟩
def qAdd {d:Int}(a b:Zsqrtd d):Zsqrtd d:=⟨a.re+b.re,a.im+b.im⟩
def qSub {d:Int}(a b:Zsqrtd d):Zsqrtd d:=⟨a.re-b.re,a.im-b.im⟩
def qLe {d:Nat}(a b:Zsqrtd (Int.ofNat d)):Prop:=Zsqrtd.Nonneg (qSub b a)
def qLt {d:Nat}(a b:Zsqrtd (Int.ofNat d)):Prop:=¬qLe b a
theorem subDecode (a b:Int):decode (diff (encode a) (encode b))=a-b := by
 calc
  _ = decode (encode a)+decode (rawNeg (encode b)) := rawAdd_correct _ _
  _ = a+ -b := congrArg₂ Int.add (decode_encode _) ((rawNeg_correct _).trans (congrArg Int.neg (decode_encode _)))
  _ = _ := Int.sub_eq_add_neg.symm
theorem subGraph (a b:Int):Eqv (diff (encode a) (encode b)) (encode (a-b)) :=
 (eqv_iff _ _).mpr ((subDecode a b).trans (decode_encode (a-b)).symm)
theorem shiftDecode (a b c:Int):decode (shiftDiff (encode a) (encode b) (encode c))=(a+c)-(b+c) := by
 unfold shiftDiff diff
 rw [rawAdd_correct,rawNeg_correct,rawAdd_correct,rawAdd_correct,decode_encode,decode_encode,decode_encode,Int.sub_eq_add_neg]
theorem shiftGraph (a b c:Int):Eqv (shiftDiff (encode a) (encode b) (encode c)) (encode ((a+c)-(b+c))) :=
 (eqv_iff _ _).mpr ((shiftDecode a b c).trans (decode_encode _).symm)
theorem intAddCommCF (a b:Int):a+b=b+a := by
 have e:rawAdd (encode a) (encode b)=rawAdd (encode b) (encode a) := congrArg₂ Code.mk (Nat.add_comm _ _) (Nat.add_comm _ _)
 exact (rawAdd_correct _ _).symm.trans ((congrArg decode e).trans (rawAdd_correct _ _)) |> fun h=>by simpa only [decode_encode] using h
theorem qAddComm {d:Int}(a b:Zsqrtd d):qAdd a b=qAdd b a := ext (intAddCommCF _ _) (intAddCommCF _ _)
theorem shiftIff {d:Nat}(a b c:Zsqrtd (Int.ofNat d)):qLe a b↔qLe (qAdd a c) (qAdd b c) := by
 let A:=encode a.re;let B:=encode b.re;let C:=encode c.re
 let U:=encode a.im;let V:=encode b.im;let W:=encode c.im
 let R:=encode (b.re-a.re);let I:=encode (b.im-a.im)
 let T:=encode ((b.re+c.re)-(a.re+c.re));let J:=encode ((b.im+c.im)-(a.im+c.im))
 have H:=shiftCF d A.pos A.neg B.pos B.neg C.pos C.neg U.pos U.neg V.pos V.neg W.pos W.neg R.pos R.neg I.pos I.neg T.pos T.neg J.pos J.neg
   (encode_normal _) (encode_normal _) (subGraph _ _) (shiftGraph _ _ _) (encode_normal _) (encode_normal _) (subGraph _ _) (shiftGraph _ _ _)
 have G:(NG d 1 R I↔NG d 1 T J):=(nBiIff Iff.rfl Iff.rfl).mp H
 exact (graphIff d 1 _ _).symm.trans (G.trans (graphIff d 1 _ _))
theorem exactRight {d:Nat}(a b:Zsqrtd (Int.ofNat d))(h:qLe a b)(c:Zsqrtd (Int.ofNat d)):qLe (qAdd a c) (qAdd b c) := (shiftIff a b c).mp h
theorem exactCancel {d:Nat}[dnsq:Zsqrtd.Nonsquare d](a b c:Zsqrtd (Int.ofNat d))(h:qLe (qAdd c a) (qAdd c b)):qLe a b := by
 rw [qAddComm c a,qAddComm c b] at h
 exact (shiftIff a b c).mpr h
theorem exactStrict {d:Nat}[dnsq:Zsqrtd.Nonsquare d](a b:Zsqrtd (Int.ofNat d))(h:qLt a b)(c:Zsqrtd (Int.ofNat d)):qLt (qAdd c a) (qAdd c b) := by
 intro h'
 exact h (exactCancel b a c h')
theorem exactZero {d:Nat}{a:Zsqrtd (Int.ofNat d)}:Zsqrtd.Nonneg a↔qLe qZero a := by
 let A:=encode a.re;let U:=encode a.im
 let R:=encode (a.re-0);let I:=encode (a.im-0)
 have H:=zeroCF d A.pos A.neg U.pos U.neg R.pos R.neg I.pos I.neg (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) (subGraph a.re (Int.ofNat 0)) (subGraph a.im (Int.ofNat 0))
 have G:(NG d 1 A U↔NG d 1 R I):=(nBiIff Iff.rfl Iff.rfl).mp H
 exact (graphIff d 1 _ _).symm.trans (G.trans (graphIff d 1 _ _))
end Peanlib.QuadOrderTranslationRecovered
#print axioms Peanlib.QuadOrderTranslationRecovered.checked
#print axioms Peanlib.QuadOrderTranslationRecovered.exactRight
#print axioms Peanlib.QuadOrderTranslationRecovered.exactCancel
#print axioms Peanlib.QuadOrderTranslationRecovered.exactStrict
#print axioms Peanlib.QuadOrderTranslationRecovered.exactZero
