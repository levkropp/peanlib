import BernRational
namespace Peanlib.BernInterpret
open Peanlib.BernGraph Peanlib.BernRational Peanlib.BernoulliMirror Peanlib.BernoulliRecursion
open Peanlib.RatCoreBridge Peanlib.RatAdditionBridge Peanlib.RatProductBridge Peanlib.RatDivisionBridge
open Peanlib.RatSignedNormalizeBridge Peanlib.RatSignedFractionSupport
open RatCFPriorPeanis.Analysis.Difference
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev Total := ∀ n:Nat,NX fun p=>NX fun q=>Bern n p q
abbrev Unique := ∀ n p q P Q:Nat,Bern n p q→Bern n P Q→NC (p=P) (q=Q)
abbrev Cell := ∀ a b c d n i p q:Nat,Valid a b c d n.succ→NL i n→Entry a b i p→Entry c d i q→Bern i p q
abbrev Ready := ∀ n i:Nat,NL i.succ n→NX fun r=>NX fun f=>NX fun g=>NX fun a=>NX fun b=>NX fun c=>
 NC (i+r=n) (NC (Fact n f) (NC (Fact i.succ g) (NC (Choose n i a) (NC (Choose n.succ i b) (NC (Coeff n i c) (NC (c*g=f*b) (r.succ*b=n.succ*a)))))))
abbrev Cert := NC Total (NC Unique (NC Cell Ready))
theorem total (c:Cert):Total:=nleft c
theorem cell (c:Cert):Cell:=nleft (nright (nright c))
theorem ready (c:Cert):Ready:=nright (nright (nright c))
theorem coeffScale (c:Cert) (n i:Nat)(hi:i<n):
    coeff n i*facNat i.succ=facNat n*chooseNat n.succ i ∧
    (n-i+1)*chooseNat n.succ i=(n+1)*chooseNat n i := by
  have H:=ready c n i (nleTo hi)
  apply Decidable.byContradiction; intro no
  apply H; intro r hr; apply hr; intro f hf; apply hf; intro g hg; apply hg; intro a ha; apply ha; intro b hb; apply hb; intro z hz; apply hz
  intro he rest; apply rest; intro ef rest; apply rest; intro eg rest; apply rest; intro ea rest; apply rest; intro eb rest; apply rest; intro ez rest; apply rest; intro h1 h2
  have er:=Peanlib.Compare.readSub he
  have e1:=factVal ef; have e2:=factVal eg; have e3:=chooseVal ea; have e4:=chooseVal eb; have e5:=coeffVal ez
  exact no ⟨by rw [← e5,← e2,← e1,← e4]; exact h1,by rw [← er,← e4,← e3]; exact h2⟩
theorem weighted (c:Cert)(n i p q:Nat)(hi:i<n):
    rmul pc (cleanCoeff n i) (frac (value p q) (facNat i.succ))=
      frac (value (coeff n i*p) (coeff n i*q)) (facNat n.succ) := by
  let h:=coeffScale c n i hi
  rw [scaledTerm n i (coeff n i) (value p q) hi h.1 h.2]
  apply congrArg (fun z=>frac z (facNat n.succ))
  exact (intMulComm _ _).trans ((scale (coeff n i) p q).symm.trans (congrArg₂ value (Nat.mul_comm p _) (Nat.mul_comm q _)))
theorem foldLoop (_c:Cert)(a b d e n:Nat)(f:Fin n→Rat)
    (h:∀ k,f k=frac (value (term a b n k.val) (term d e n k.val)) (facNat n.succ))
    (i:Nat)(hi:i≤n)(tail:List (Fin n))(u w:Nat)
    (ht:(tail.map f).foldr (radd ac) rzero=frac (value u w) (facNat n.succ)) :
  (((Fin.foldr.loop n (fun k xs=>k::xs) i hi tail).map f).foldr (radd ac) rzero)=
    frac (value (sumTo (term a b n) i+u) (sumTo (term d e n) i+w)) (facNat n.succ) := by
  induction i generalizing tail u w with
  | zero=>rw [sumTo,sumTo,Nat.zero_add,Nat.zero_add]; exact ht
  | succ i ih=>
    let k:Fin n:=⟨i,hi⟩
    have step : (((k::tail).map f).foldr (radd ac) rzero)=frac (value (term a b n i+u) (term d e n i+w)) (facNat n.succ) := by
      change radd ac (f k) ((tail.map f).foldr (radd ac) rzero)=_
      rw [h k,ht,addFrac]; exact congrArg (fun z=>frac z (facNat n.succ)) (add _ _ _ _).symm
    have H:=ih (Nat.le_of_lt hi) (k::tail) (term a b n i+u) (term d e n i+w) step
    change (((Fin.foldr.loop n (fun k xs=>k::xs) i (Nat.le_of_lt hi) (k::tail)).map f).foldr (radd ac) rzero)=_
    rw [H,sumTo,sumTo,Nat.add_assoc,Nat.add_assoc]
theorem foldValue (c:Cert)(a b d e n:Nat)(f:Fin n→Rat)
    (h:∀ k,f k=frac (value (term a b n k.val) (term d e n k.val)) (facNat n.succ)):
    cleanFin n f=frac (value (sumTo (term a b n) n) (sumTo (term d e n) n)) (facNat n.succ) := by
  change (((Fin.foldr.loop n (fun k xs=>k::xs) n (Nat.le_refl n) []).map f).foldr (radd ac) rzero)=_
  have z : ((([]:List (Fin n)).map f).foldr (radd ac) rzero)=frac (value 0 0) (facNat n.succ) := (zeroNum _).symm
  have E:=foldLoop c a b d e n f h n (Nat.le_refl _) [] 0 0 z
  rw [E,Nat.add_zero,Nat.add_zero]
theorem unitFraction (d:Nat)(h:0<d):rone=frac (Int.ofNat d) d := by
  change rint (Int.ofNat 1)=_
  rw [← oneFrac (Int.ofNat 1)]
  apply divEqCross cross (natNZ Nat.zero_lt_one) (natNZ h)
  change Int.mul 1 (Int.ofNat d)=Int.mul (Int.ofNat d) 1
  exact intMulComm _ _
theorem rowFraction (a b d e n p q:Nat)(h:Row a b d e n p q):
    rsub ac rone (frac (value (sumTo (term a b n) n) (sumTo (term d e n) n)) (facNat n.succ))=
      frac (value p q) (facNat n.succ) := by
  let P:=sumTo (term a b n) n
  let Q:=sumTo (term d e n) n
  let F:=facNat n.succ
  rw [unitFraction F (facPos _),subFrac _ _ F (facPos _)]
  apply congrArg (fun z=>frac z F)
  change Int.add (Int.ofNat F) (Int.neg (value P Q))=value p q
  change (Int.ofNat F)+( -(value P Q))=value p q
  rw [← pos F,← flip P Q,← add]
  change value (F+Q) (0+P)=value p q
  apply (eq _ _ _ _).mpr
  rw [Nat.zero_add,Nat.add_comm F Q,Nat.add_comm (Q+F) q,Nat.add_comm Q F]
  exact (rowVal h).symm.trans (Nat.add_comm p P)
-- Actual PA-certified integer numerator trace describes the original Mathlib computational rational.
theorem interp (c:Cert)(n:Nat):∀ p q, Bern n p q→cleanBern n=frac (value p q) (facNat n.succ) := by
  induction n using Nat.strongRecOn with
  | ind n ih=>
    intro p q h
    apply Decidable.byContradiction; intro no
    apply h; intro a ha; apply ha; intro b hb; apply hb; intro d hd; apply hd; intro e he; apply he; intro valid rest; apply rest; intro ep eq
    apply no
    rw [unfoldBern]
    have H : ∀ k:Fin n,rmul pc (cleanCoeff n k.val) (cleanBern k.val)=frac (value (term a b n k.val) (term d e n k.val)) (facNat n.succ) := by
      intro k
      have hc:=cell c a b d e n k.val (get a b k.val) (get d e k.val) valid (nleTo (Nat.le_of_lt k.isLt)) (cellRead _ _ _) (cellRead _ _ _)
      rw [ih k.val k.isLt _ _ hc]
      exact weighted c n k.val _ _ k.isLt
    rw [foldValue c a b d e n _ H]
    exact rowFraction a b d e n p q (valid n p q (nleTo (Nat.le_refl _)) ep eq)
end Peanlib.BernInterpret
#print axioms Peanlib.BernInterpret.coeffScale
#print axioms Peanlib.BernInterpret.weighted
#print axioms Peanlib.BernInterpret.foldLoop
#print axioms Peanlib.BernInterpret.foldValue
#print axioms Peanlib.BernInterpret.rowFraction
#print axioms Peanlib.BernInterpret.interp
