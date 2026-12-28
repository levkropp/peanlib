/- Source-only axiom-free native interpretation reconstruction.
   Import the eventual complete formal PA root after actual stock closure.
   No theorem source credit until all gates pass. -/
import PolynomialSemanticBridgeDraft
import FaulhaberNativeExactSupport
namespace Peanlib.BernPolyCoeffRecovered
open Peanlib.BernPolyRecovered Peanlib.BernGraph Peanlib.BernRational
open Peanlib.BernInterpret Peanlib.BernoulliMirror Peanlib.BernRecExactSupport
open Peanlib.BernConvSupport Peanlib.FaulhaberGraph Peanlib.FaulhaberNativeSupport
open Peanlib.FaulhaberNativeExactSupport
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge
open Peanlib.RatSignedNormalizeBridge Peanlib.RatSignedFractionSupport
open RatCFPriorPeanis.Analysis.Difference
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev Index (n i r:Nat):Prop := NC (NL i n → i+r=n) (NL n.succ i → r=n.succ)
abbrev MaskTerm (a b n r k z:Nat):Prop :=
  NC (k=r→UTerm a b n k z) ((k=r→False)→z=0)
abbrev MaskSum (a b n r l z:Nat):Prop := Fold (MaskTerm a b n r) l z
abbrev ReflectedChoose (n i r:Nat):Prop := NX fun c=>NX fun d=>NC (Choose n i c) (NC (Choose n r d) (c=d))
abbrev CaseResult (n i r h j z w:Nat):Prop :=
  NC (NL i n→NC (z=h) (NC (w=j) (ReflectedChoose n i r)))
    (NL n.succ i→NC (z=0) (w=0))
abbrev CoeffRow (n i A B C D:Nat):Prop :=
 NX fun r=>NX fun h=>NX fun j=>NX fun z=>NX fun w=>
  NC (Index n i r) (NC (UTerm A B n r h) (NC (UTerm C D n r j)
    (NC (MaskSum A B n r n.succ z) (NC (MaskSum C D n r n.succ w) (CaseResult n i r h j z w)))))
abbrev CoeffFull := ∀ n:Nat,NX fun F=>NX fun A=>NX fun B=>NX fun C=>NX fun D=>
  NC (SignedUniform n.succ F A B C D) (∀ i:Nat,CoeffRow n i A B C D)
abbrev Complete := NC Cert CoeffFull
def weighted (a b n k:Nat):Nat := get a b k*chooseNat n k
def maskNative (a b n r k:Nat):Nat := if k=r then weighted a b n k else 0
theorem weightedVal {a b n k z:Nat}(h:UTerm a b n k z):z=weighted a b n k := by
  apply Decidable.byContradiction;intro no;apply h;intro u hu;apply hu;intro c hc;apply hc;intro he rest;apply rest;intro hd eqn
  exact no (eqn.trans (congrArg₂ Nat.mul (cellValue he) (chooseVal hd)))
theorem maskVal {a b n r k z:Nat}(h:MaskTerm a b n r k z):z=maskNative a b n r k := by
  by_cases e:k=r
  · rw [maskNative,if_pos e]
    apply Decidable.byContradiction;intro no;exact h (fun yes _=>no (weightedVal (yes e)))
  · rw [maskNative,if_neg e]
    exact nright h e
theorem maskSumVal {a b n r l z:Nat}(h:MaskSum a b n r l z):z=sumTo (maskNative a b n r) l :=
  foldVal (fun _ _ h=>maskVal h) h
theorem cancelRightCF {a b:Nat} (k:Nat) (h:a+k=b+k) : a=b := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (Nat.succ.inj h)
theorem cancelLeftCF {a b:Nat}(k:Nat)(h:k+a=k+b) : a=b :=
  cancelRightCF k ((Nat.add_comm a k).trans (h.trans (Nat.add_comm k b)))
theorem reflection {n i r k:Nat}(hr:Index n i r)(hk:k≤n):n-k=i↔k=r := by
  have base:(n-k)+k=n:=(Nat.add_comm _ _).trans (Peanlib.Compare.addSub hk)
  by_cases hi:i≤n
  · have hs:=nleft hr (nleTo hi)
    exact ⟨fun h=>cancelLeftCF i ((congrArg (·+k) h).symm.trans (base.trans hs.symm)),
      fun h=>cancelRightCF k (base.trans ((congrArg (i+·) h).trans hs).symm)⟩
  · have gt:=Nat.lt_of_not_ge hi
    have hR:=nright hr (nleTo gt)
    have hsle:n-k≤n:=Nat.sub_le _ _
    have no1:n-k≠i:=fun h=>Nat.not_lt_of_ge (h ▸ hsle) gt
    have no2:k≠r:=fun h=>Nat.not_lt_of_ge ((h.trans hR) ▸ hk) (Nat.lt_succ_self n)
    exact ⟨fun h=>False.elim (no1 h),fun h=>False.elim (no2 h)⟩
theorem chooseReflection {n i r:Nat}(h:ReflectedChoose n i r):chooseNat n i=chooseNat n r := by
  apply Decidable.byContradiction;intro no;apply h;intro c hc;apply hc;intro d hd;apply hd;intro a rest;apply rest;intro b e
  exact no ((chooseVal a).symm.trans (e.trans (chooseVal b)))
theorem coeffFoldFrac (cert:Cert){n i r F A B C D:Nat}(hu:SignedUniform n.succ F A B C D)(hr:Index n i r):
 coeffFold n i=frac (value (sumTo (maskNative A B n r) n.succ) (sumTo (maskNative C D n r) n.succ)) F := by
  let f:=fun k:Nat=>coeffTerm n i k
  unfold coeffFold
  rw [←finRangeSum n.succ f]
  change (((Fin.foldr.loop n.succ (fun k xs=>k::xs) n.succ (Nat.le_refl _) []).map (fun k:Fin n.succ=>f k.val)).foldr (radd ac) rzero)=_
  have hp:∀ k:Fin n.succ,k.val<n.succ→f k.val=frac (value (maskNative A B n r k.val) (maskNative C D n r k.val)) F := by
    intro k hk;unfold f coeffTerm
    by_cases e:k.val=r
    · rw [if_pos ((reflection hr (Nat.le_of_lt_succ hk)).mpr e),maskNative,maskNative,if_pos e,if_pos e,signedBase cert hu k.val hk,chooseNative,mulFracNatRight]
      rfl
    · have hn:n-k.val≠i:=fun q=>e ((reflection hr (Nat.le_of_lt_succ hk)).mp q)
      rw [if_neg hn,maskNative,maskNative,if_neg e,if_neg e]
      exact (zeroNum (Int.ofNat F)).symm
  have ht:((([]:List (Fin n.succ)).map (fun k:Fin n.succ=>f k.val)).foldr (radd ac) rzero)=frac (value 0 0) F := (zeroNum _).symm
  rw [genFold n.succ F (maskNative A B n r) (maskNative C D n r) (fun k:Fin n.succ=>f k.val) n.succ (Nat.le_refl _) hp [] 0 0 ht,Nat.add_zero,Nat.add_zero]

theorem exactFromPA (h:Complete):codedCoeffTarget := by
  let cert:Cert:=nleft h
  let coeff:CoeffFull:=nright h
  intro n i
  apply Decidable.byContradiction;intro no;apply coeff n
  intro F hF;apply hF;intro A hA;apply hA;intro B hB;apply hB;intro C hC;apply hC;intro D hD;apply hD;intro hu rows
  apply rows i
  intro r hr;apply hr;intro hp hhp;apply hhp;intro hn hhn;apply hhn;intro z hz;apply hz;intro w hw;apply hw
  intro idx rest;apply rest;intro ep rest;apply rest;intro en rest;apply rest;intro sp rest;apply rest;intro sn cases
  apply no
  rw [coeffFoldFrac cert hu idx,←maskSumVal sp,←maskSumVal sn]
  unfold coeffRhs
  by_cases hi:i≤n
  · rw [if_pos hi]
    have e:=nleft idx (nleTo hi)
    have rr:r=n-i:=cancelLeftCF i (e.trans (Peanlib.Compare.addSub hi).symm)
    have eqs:=nleft cases (nleTo hi)
    have ez:=nleft eqs;have ew:=nleft (nright eqs);have ch:=chooseReflection (nright (nright eqs))
    rw [ez,ew,weightedVal ep,weightedVal en,weighted,weighted,←ch,rr]
    rw [signedBase cert hu (n-i) (Nat.lt_succ_of_le (Nat.sub_le _ _)),chooseNative,mulFracNatRight]
  · rw [if_neg hi]
    have eqs:=nright cases (nleTo (Nat.lt_of_not_ge hi))
    rw [nleft eqs,nright eqs]
    exact zeroNum (Int.ofNat F)
end Peanlib.BernPolyCoeffRecovered
#print axioms Peanlib.BernPolyCoeffRecovered.reflection
#print axioms Peanlib.BernPolyCoeffRecovered.weightedVal
#print axioms Peanlib.BernPolyCoeffRecovered.maskVal
#print axioms Peanlib.BernPolyCoeffRecovered.maskSumVal
#print axioms Peanlib.BernPolyCoeffRecovered.chooseReflection
#print axioms Peanlib.BernPolyCoeffRecovered.coeffFoldFrac
#print axioms Peanlib.BernPolyCoeffRecovered.exactFromPA
