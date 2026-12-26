import BernRecExactSupport
namespace Peanlib.BernConvSupport
open Peanlib.BernGraph Peanlib.BernRational Peanlib.BernInterpret Peanlib.BernoulliMirror Peanlib.BernoulliRecursion Peanlib.BernRecExactSupport
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge Peanlib.RatSignedNormalizeBridge Peanlib.RatSignedFractionSupport
open RatCFPriorPeanis.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev Conv := ∀ n:Nat,NX fun a=>NX fun b=>NX fun d=>NX fun e=>NX fun p=>NX fun q=>NX fun f=>NX fun u=>NX fun w=>
  NC (Valid a b d e n.succ) (NC (Entry a b n p) (NC (Entry d e n q) (NC (Fact n.succ f) (NC (Sum a b n n u) (NC (Sum d e n n w) (n.succ*u+n.succ*p=(n.succ*w+n.succ*q)+n.succ*f))))))
abbrev Full := NC Cert Conv
theorem genFold (n d:Nat)(P Q:Nat→Nat)(f:Fin n→Rat)
    (i:Nat)(hi:i≤n)(h:∀ k:Fin n,k.val < i → f k=frac (value (P k.val) (Q k.val)) d)
    (tail:List (Fin n))(u w:Nat)(ht:(tail.map f).foldr (radd ac) rzero=frac (value u w) d) :
    (((Fin.foldr.loop n (fun k xs=>k::xs) i hi tail).map f).foldr (radd ac) rzero)=frac (value (sumTo P i+u) (sumTo Q i+w)) d := by
  induction i generalizing tail u w with
  | zero=>rw [sumTo,sumTo,Nat.zero_add,Nat.zero_add]; exact ht
  | succ i ih=>
    let k:Fin n:=⟨i,hi⟩
    have step : (((k::tail).map f).foldr (radd ac) rzero)=frac (value (P i+u) (Q i+w)) d := by
      change radd ac (f k) ((tail.map f).foldr (radd ac) rzero)=_
      rw [h k (Nat.lt_succ_self _),ht,addFrac]; exact congrArg (fun z=>frac z d) (add _ _ _ _).symm
    have H:=ih (Nat.le_of_lt hi) (fun k hk=>h k (Nat.lt_succ_of_lt hk)) (k::tail) (P i+u) (Q i+w) step
    change (((Fin.foldr.loop n (fun k xs=>k::xs) i (Nat.le_of_lt hi) (k::tail)).map f).foldr (radd ac) rzero)=_
    rw [H,sumTo,sumTo,Nat.add_assoc,Nat.add_assoc]
theorem sumScale (g:Nat→Nat)(n m:Nat):sumTo (fun i=>m*g i) n=m*sumTo g n := by
  induction n with
  | zero=>exact (Nat.mul_zero m).symm
  | succ n ih=>rw [sumTo,sumTo,ih,Nat.mul_add]
theorem mulNatFrac (c p q d:Nat):rmul pc (rnat c) (frac (value p q) d)=frac (value (c*p) (c*q)) d := by
  rw [natFrac c,mulRaw pc cross]
  change divSigned (Int.mul (Int.ofNat c) (value p q)) (Int.mul 1 (Int.ofNat d)) = _
  rw [intMulComm 1,intMulOne]
  exact congrArg (fun z=>frac z d) ((intMulComm _ _).trans ((scale c p q).symm.trans (congrArg₂ value (Nat.mul_comm p c) (Nat.mul_comm q c))))
theorem chooseDown (n:Nat):chooseNat n.succ n=n.succ := by
  induction n with
  | zero=>rfl
  | succ n ih=>change chooseNat n.succ n+chooseNat n.succ n.succ=n.succ.succ
               rw [ih,chooseSelf]
theorem convTerm (cert:Cert)(n i p q:Nat)(hi:i<n):
    rmul pc (rnat (Nat.choose n.succ i)) (frac (value p q) (facNat i.succ))=
      frac (value (n.succ*(coeff n i*p)) (n.succ*(coeff n i*q))) (facNat n.succ) := by
  rw [chooseNative,mulNatFrac]
  let k:=coeff n i
  have H: (n.succ*k)*facNat i.succ=chooseNat n.succ i*facNat n.succ := by
    rw [Peanlib.Compare.mulAssoc,(coeffScale cert n i hi).1]
    change n.succ*(facNat n*chooseNat n.succ i)=chooseNat n.succ i*(n.succ*facNat n)
    rw [← Peanlib.Compare.mulAssoc,Nat.mul_comm (n.succ*facNat n)]
  rw [← Peanlib.Compare.mulAssoc n.succ k p,← Peanlib.Compare.mulAssoc n.succ k q]
  apply divEqCross cross (natNZ (facPos _)) (natNZ (facPos _))
  change Int.mul (value (chooseNat n.succ i*p) (chooseNat n.succ i*q)) (Int.ofNat (facNat n.succ)) =
    Int.mul (value ((n.succ*k)*p) ((n.succ*k)*q)) (Int.ofNat (facNat i.succ))
  change value (chooseNat n.succ i*p) (chooseNat n.succ i*q) * Int.ofNat (facNat n.succ) =
    value ((n.succ*k)*p) ((n.succ*k)*q) * Int.ofNat (facNat i.succ)
  rw [← scale,← scale]
  have e (t:Nat) : chooseNat n.succ i*t*facNat n.succ=(n.succ*k)*t*facNat i.succ := by
    rw [Peanlib.Compare.mulAssoc,Peanlib.Compare.mulAssoc,Nat.mul_comm t (facNat n.succ),Nat.mul_comm t (facNat i.succ),← Peanlib.Compare.mulAssoc,← Peanlib.Compare.mulAssoc,H]
  exact congrArg₂ value (e p) (e q)
theorem convBalance (cert:Full)(n:Nat):cleanRange n.succ (fun k=>rmul pc (rnat (Nat.choose n.succ k)) (cleanBern k))=rnat n.succ := by
  let bc:Cert:=nleft cert
  have H:Conv:=nright cert
  apply Decidable.byContradiction; intro no; apply H n
  intro a ha; apply ha; intro b hb; apply hb; intro d hd; apply hd; intro e he; apply he; intro p hp; apply hp; intro q hq; apply hq; intro f hf; apply hf; intro u hu; apply hu; intro w hw; apply hw; intro valid rest; apply rest; intro ep rest; apply rest; intro eq rest; apply rest; intro F rest; apply rest; intro U rest; apply rest; intro W bal
  have fEq:=factVal F; have uEq:=sumVal U; have wEq:=sumVal W
  apply no
  let P:=fun i=>n.succ*term a b n i
  let Q:=fun i=>n.succ*term d e n i
  let g:=fun k:Fin n.succ=>rmul pc (rnat (Nat.choose n.succ k.val)) (cleanBern k.val)
  let last:Fin n.succ:=⟨n,Nat.lt_succ_self _⟩
  have gb : ∀ k:Fin n.succ,k.val<n→g k=frac (value (P k.val) (Q k.val)) (facNat n.succ) := by
    intro k hk
    unfold g P Q
    rw [interp bc k.val _ _ (cell bc a b d e n k.val (get a b k.val) (get d e k.val) valid (nleTo (Nat.le_of_lt hk)) (cellRead _ _ _) (cellRead _ _ _))]
    exact convTerm bc n k.val _ _ hk
  have endBern:=interp bc n p q (cell bc a b d e n n p q valid (nleTo (Nat.le_refl _)) ep eq)
  have gl:g last=frac (value (n.succ*p) (n.succ*q)) (facNat n.succ) := by
    change rmul pc (rnat (Nat.choose n.succ n)) (cleanBern n)=_
    rw [chooseNative,chooseDown,endBern]; exact mulNatFrac _ _ _ _
  have ht : ([last].map g).foldr (radd ac) rzero=frac (value (n.succ*p) (n.succ*q)) (facNat n.succ) := by
    change radd ac (g last) rzero=_
    rw [gl,← zeroNum (Int.ofNat (facNat n.succ))]
    change radd ac (frac (value (n.succ*p) (n.succ*q)) (facNat n.succ)) (frac (value 0 0) (facNat n.succ))=_
    rw [addFrac]
    change frac (value (n.succ*p) (n.succ*q) + value 0 0) (facNat n.succ)=_
    rw [← add,Nat.add_zero,Nat.add_zero]
  rw [← finRangeSum n.succ (fun k=>rmul pc (rnat (Nat.choose n.succ k)) (cleanBern k))]
  change ((Fin.foldr.loop n.succ (fun k xs=>k::xs) n (Nat.le_succ n) [last]).map g).foldr (radd ac) rzero=_
  rw [genFold n.succ (facNat n.succ) P Q g n (Nat.le_succ _) gb [last] _ _ ht]
  have SP:sumTo P n=n.succ*u := (sumScale _ _ _).trans (congrArg (Nat.mul n.succ) uEq.symm)
  have SQ:sumTo Q n=n.succ*w := (sumScale _ _ _).trans (congrArg (Nat.mul n.succ) wEq.symm)
  rw [SP,SQ]
  have vv:value (n.succ*u+n.succ*p) (n.succ*w+n.succ*q)=Int.ofNat (n.succ*f) := by
    rw [← pos (n.succ*f)]
    exact (RatCFPriorPeanis.Analysis.Difference.eq _ _ _ _).mpr ((Nat.add_zero _).trans bal)
  rw [vv,fEq,natFrac]
  apply divEqCross cross (natNZ (facPos _)) (natNZ Nat.zero_lt_one)
  change Int.mul (Int.ofNat (n.succ*facNat n.succ)) 1 = Int.mul (Int.ofNat n.succ) (Int.ofNat (facNat n.succ))
  rw [intMulOne]; rfl
theorem convolution (cert:Full)(n:Nat):cleanRange n (fun k=>rmul pc (rnat (Nat.choose n k)) (cleanBern k))=rnat n := by
  cases n with
  | zero=>rfl
  | succ n=>exact convBalance cert n
end Peanlib.BernConvSupport
#print axioms Peanlib.BernConvSupport.genFold
#print axioms Peanlib.BernConvSupport.convTerm
#print axioms Peanlib.BernConvSupport.convolution
