import QuadNormUnitFormal
import CleanQuadMonoid
namespace Peanlib.QuadNormUnitRecovered
open Peanlib.Compare Peanlib.SignedEncoding Peanlib.ZsqrtdMulSupport Peanlib.QuadCleanRingRecovered
set_option maxHeartbeats 0
local instance eqvStable (a b:Code):Stable (Eqv a b) := by unfold Eqv;infer_instance
local instance intEqStable (a b:Int):Stable (a=b) := ⟨Decidable.byContradiction⟩
local instance quadEqStable {d:Int}(a b:Zsqrtd d):Stable (a=b) := ⟨fun h=>ext
 (Stable.take (fun no=>h (fun e=>no (congrArg Zsqrtd.re e))))
 (Stable.take (fun no=>h (fun e=>no (congrArg Zsqrtd.im e))))⟩
abbrev qN (d a b:Code):Code := rawAdd (rawMul a a) (rawNeg (rawMul (rawMul d b) b))
abbrev qNR {d:Int}(x:Zsqrtd d):Int := x.re*x.re-d*x.im*x.im
def qOne {d:Int}:Zsqrtd d := ⟨1,0⟩
def qStar {d:Int}(x:Zsqrtd d):Zsqrtd d := ⟨x.re,-x.im⟩
def qMul {d:Int}(x y:Zsqrtd d):Zsqrtd d := ⟨x.re*y.re+d*x.im*y.im,x.re*y.im+x.im*y.re⟩
abbrev qUnitary {d:Int}(x:Zsqrtd d):Prop := qMul (qStar x) x=qOne ∧ qMul x (qStar x)=qOne
abbrev PairOne (d a b c e:Code):Prop := nPair (Eqv (qReRaw d a b c e) (pc 1)) (Eqv (qImRaw a b c e) (pc 0))
abbrev BothOne (d a b:Code):Prop := nPair (PairOne d a b a (rawNeg b)) (PairOne d a (rawNeg b) a b)
abbrev Fwd := ∀ dp dn ap an bp bn np nn cp cn ep en:Nat,
 dp=0→Normal ⟨dp,dn⟩→Normal ⟨ap,an⟩→Normal ⟨bp,bn⟩→Normal ⟨np,nn⟩→
 Eqv (qN ⟨dp,dn⟩ ⟨ap,an⟩ ⟨bp,bn⟩) ⟨np,nn⟩→Normal ⟨cp,cn⟩→Normal ⟨ep,en⟩→
 Eqv (qReRaw ⟨dp,dn⟩ ⟨ap,an⟩ ⟨bp,bn⟩ ⟨cp,cn⟩ ⟨ep,en⟩) (pc 1)→
 Eqv (qImRaw ⟨ap,an⟩ ⟨bp,bn⟩ ⟨cp,cn⟩ ⟨ep,en⟩) (pc 0)→Eqv ⟨np,nn⟩ (pc 1)
abbrev Rev := ∀ dp dn ap an bp bn np nn:Nat,
 Normal ⟨dp,dn⟩→Normal ⟨ap,an⟩→Normal ⟨bp,bn⟩→Normal ⟨np,nn⟩→
 Eqv (qN ⟨dp,dn⟩ ⟨ap,an⟩ ⟨bp,bn⟩) ⟨np,nn⟩→
 Eqv ⟨np,nn⟩ (pc 1)→PairOne ⟨dp,dn⟩ ⟨ap,an⟩ ⟨bp,bn⟩ ⟨ap,an⟩ (rawNeg ⟨bp,bn⟩)
abbrev Formula := nPair Fwd Rev
theorem checked : Formula := Peanlib.QuadNormUnitFormal.exportedNegative
theorem lft {P Q:Prop}[Stable P](h:nPair P Q):P:=Stable.take (fun no=>h (fun p _=>no p))
theorem rgt {P Q:Prop}[Stable Q](h:nPair P Q):Q:=Stable.take (fun no=>h (fun _ q=>no q))
theorem checkedFwd : Fwd := lft checked
theorem checkedRev : Rev := rgt checked
theorem normGraph {d:Int}(x:Zsqrtd d):Eqv (qN (encode d) (encode x.re) (encode x.im)) (encode (qNR x)):= by
 apply (eqv_iff _ _).mpr
 simp only [rawAdd_correct,rawMul_correct,rawNeg_correct,decode_encode]
 exact Int.sub_eq_add_neg.symm
theorem encNeg (x:Int):encode (-x)=rawNeg (encode x):= by
 cases x with
 | ofNat n=>cases n <;> rfl
 | negSucc n=>rfl
theorem decodePC (n:Nat):decode (pc n)=Int.ofNat n := Peanis.Analysis.Difference.pos n
theorem pairOneIff {d:Int}(x y:Zsqrtd d):PairOne (encode d) (encode x.re) (encode x.im) (encode y.re) (encode y.im) ↔ qMul x y=qOne := by
 have reG : Eqv (qReRaw (encode d) (encode x.re) (encode x.im) (encode y.re) (encode y.im)) (pc 1) ↔ (qMul x y).re=Int.ofNat 1 := by
  refine (eqv_iff _ _).trans ?_
  simp only [qReRaw,rawAdd_correct,rawMul_correct,decode_encode,decodePC]
  rfl
 have imG : Eqv (qImRaw (encode x.re) (encode x.im) (encode y.re) (encode y.im)) (pc 0) ↔ (qMul x y).im=Int.ofNat 0 := by
  refine (eqv_iff _ _).trans ?_
  simp only [qImRaw,rawAdd_correct,rawMul_correct,decode_encode,decodePC]
  rfl
 exact (nAndIff reG imG).trans ⟨fun h=>ext h.1 h.2,fun h=>⟨congrArg Zsqrtd.re h,congrArg Zsqrtd.im h⟩⟩
theorem bothIff {d:Int}(x:Zsqrtd d):BothOne (encode d) (encode x.re) (encode x.im)↔qUnitary x := by
 have a:=pairOneIff x (qStar x);have b:=pairOneIff (qStar x) x
 change PairOne (encode d) (encode x.re) (encode x.im) (encode x.re) (encode (-x.im)) ↔ _ at a
 change PairOne (encode d) (encode x.re) (encode (-x.im)) (encode x.re) (encode x.im) ↔ _ at b
 rw [encNeg] at a b
 exact (nAndIff a b).trans ⟨fun h=>⟨h.2,h.1⟩,fun h=>⟨h.2,h.1⟩⟩
theorem oneIff (x:Int):Eqv (encode x) (pc 1)↔x=1 := by
 refine (eqv_iff _ _).trans ?_
 rw [decode_encode,decodePC]
 rfl
abbrev qUnit {d:Int}(x:Zsqrtd d):Prop := @IsUnit (Zsqrtd d) (qMonoid d) x
theorem paramZero (d:Int)(h:Int.le d 0):(encode d).pos=0 := by
 have h0:decode (encode d)≤decode (pc 0) := by
   rw [decode_encode,decodePC];exact h
 have h1:Le (encode d) (pc 0):=(le_iff _ _).mpr h0
 cases d with
 | ofNat n =>
   change n+0≤0+0 at h1
   exact Nat.eq_zero_of_le_zero ((Nat.add_zero n) ▸ h1)
 | negSucc n=>rfl
theorem normForward {d:Int}(h:Int.le d 0)(x:Zsqrtd d)(hu:qUnit x):qNR x=1 := by
 obtain ⟨u,rfl⟩:=hu
 let x:=u.val;let y:=u.inv
 let D:=encode d;let A:=encode x.re;let B:=encode x.im;let N:=encode (qNR x)
 let C:=encode y.re;let E:=encode y.im
 have hg:= (pairOneIff x y).mpr (show qMul x y=qOne from u.val_inv)
 have hr:Eqv (qReRaw D A B C E) (pc 1):=lft hg
 have hi:Eqv (qImRaw A B C E) (pc 0):=rgt hg
 exact (oneIff _).mp (checkedFwd D.pos D.neg A.pos A.neg B.pos B.neg N.pos N.neg C.pos C.neg E.pos E.neg
   (paramZero d h) (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) (normGraph x)
   (encode_normal _) (encode_normal _) hr hi)
theorem normReverse {d:Int}(x:Zsqrtd d)(h:qNR x=1):qUnit x := by
 let D:=encode d;let A:=encode x.re;let B:=encode x.im;let N:=encode (qNR x)
 have hg:=checkedRev D.pos D.neg A.pos A.neg B.pos B.neg N.pos N.neg (encode_normal _) (encode_normal _) (encode_normal _) (encode_normal _) (normGraph x) ((oneIff _).mpr h)
 let y:=qStar x
 have hg':PairOne (encode d) (encode x.re) (encode x.im) (encode y.re) (encode y.im) := by
   change PairOne (encode d) (encode x.re) (encode x.im) (encode x.re) (encode (-x.im))
   rw [encNeg]
   exact hg
 have e:= (pairOneIff x y).mp hg'
 exact ⟨⟨x,y,e,(qMulComm y x).trans e⟩,rfl⟩
theorem exactNormOne {d:Int}(h:Int.le d 0)(x:Zsqrtd d):qNR x=1↔qUnit x :=
 ⟨normReverse x,normForward h x⟩
end Peanlib.QuadNormUnitRecovered
#print axioms Peanlib.QuadNormUnitRecovered.checked
#print axioms Peanlib.QuadNormUnitRecovered.normForward
#print axioms Peanlib.QuadNormUnitRecovered.normReverse
#print axioms Peanlib.QuadNormUnitRecovered.exactNormOne
