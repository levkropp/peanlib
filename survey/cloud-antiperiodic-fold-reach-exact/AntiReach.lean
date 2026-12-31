import PowOrderPort
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
namespace Peanlib.CloudAntiReach
open Peanlib.CloudNatCastMapPrime Function
universe u v
variable {A:Type u} {B:Type v} {f:A→B} {c x:A}
private def Per [Add A] (f:A→B) (c:A) := ∀ x:A,f (x+c)=f x
private def Anti [Add A] [Neg B] (f:A→B) (c:A) := ∀ x:A,f (x+c)= -(f x)
private theorem scalarAdd [AddMonoid A] (a:A) (m n:Nat) : (m+n)•a=m•a+n•a := by
  refine propagate (fun k=>(m+k)•a=m•a+k•a) ?_ ?_ n
  · rw [Nat.add_zero,zero_nsmul,add_zero]
  · intro k ih;rw [Nat.add_succ,succ_nsmul,succ_nsmul,ih,add_assoc]
theorem doublePer [AddMonoid A] [s:InvolutiveNeg B] (h:Anti f c) : Per f (2•c) := by
  intro x
  rw [show (2:Nat)=1+1 by rfl,scalarAdd,one_nsmul,←add_assoc,h,h,s.neg_neg]
private theorem scalarMulNat [NonAssocSemiring A] (n:Nat) (a:A) : n•a=(n:A)*a := by
  refine propagate (fun k=>k•a=(k:A)*a) ?_ ?_ n
  · rw [zero_nsmul,Nat.cast_zero,zero_mul]
  · intro k ih;rw [succ_nsmul,ih,Nat.cast_succ,add_mul,one_mul]
theorem doubleMulPer [NonAssocSemiring A] [InvolutiveNeg B] (h:Anti f c) : Per f (((2:Nat):A)*c) := by
  have q:=doublePer h
  rw [scalarMulNat] at q;exact q
private theorem evenPer [AddMonoid A] [InvolutiveNeg B] (h:Anti f c) (n:Nat) : Per f ((2*n)•c) := by
  refine propagate (fun k=>Per f ((2*k)•c)) ?_ ?_ n
  · intro x;rw [Nat.mul_zero,zero_nsmul,add_zero]
  · intro k ih x;rw [Nat.mul_succ,scalarAdd,←add_assoc,doublePer h,ih]
private theorem oddAnti [AddMonoid A] [InvolutiveNeg B] (h:Anti f c) (n:Nat) : Anti f ((2*n+1)•c) := by
  intro x;rw [scalarAdd,one_nsmul,←add_assoc,h,evenPer h n]
private theorem subAdd : ∀ a b:Nat,a≤b→b-a+a=b
  | 0,b,_=>by rw [Nat.sub_zero,Nat.add_zero]
  | a+1,0,h=>False.elim (Nat.not_succ_le_zero _ h)
  | a+1,b+1,h=>by rw [Nat.succ_sub_succ_eq_sub,Nat.add_succ,subAdd a b (Nat.le_of_succ_le_succ h)]
private theorem fmSplitFuel (m:Nat) (hm:0<m) (fuel n:Nat) (hn:n<fuel) : m*Nat.div.go m hm fuel n hn+Nat.modCore.go m hm fuel n hn=n := by
  induction fuel generalizing n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih=>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h:m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_*_),Nat.add_assoc]
      exact (congrArg (Nat.add m) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans ((Nat.add_comm _ _).trans (subAdd _ _ h))
    · rw [dif_neg h,dif_neg h];exact Nat.zero_add _
private theorem fmSplitCore {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact fmSplitFuel m hm _ n _
private theorem fmRemSmallCF {m n:Nat} (h:n<m) : Nat.modCore n m=n := by
  have hm:0<m:=Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]
private theorem fmSplitNat {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+n%m=n := by
  have e:n%m=Nat.modCore n m:=by
    cases n with
    | zero=>exact (fmRemSmallCF hm).symm
    | succ n=>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h:m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (fmRemSmallCF (Nat.lt_of_not_ge h)).symm
  exact (congrArg (Nat.add (m*(n/m))) e).trans (fmSplitCore hm n)
private theorem fmModZeroCF (n:Nat) : n%0=n := by
  cases n with
  | zero=>rfl
  | succ n=>
    change (if 0≤n.succ then Nat.modCore n.succ 0 else n.succ)=n.succ
    unfold Nat.modCore
    rw [if_pos (Nat.zero_le _),dif_neg (Nat.not_lt_zero _)]
private theorem onePow (n:Nat) : Nat.pow 1 n=1 := by
  refine propagate (fun k=>Nat.pow 1 k=1) ?_ ?_ n
  · rfl
  · intro k h;change Nat.pow 1 k*1=1;rw [h]
private theorem intSign (n:Nat) : (n%2=0→Int.pow (Int.negSucc 0) n=1) ∧ (n%2=1→Int.pow (Int.negSucc 0) n= Int.negSucc 0) := by
  constructor
  · intro h
    change (if n%2=0 then Int.ofNat (Nat.pow 1 n) else Int.neg (Int.ofNat (Nat.pow 1 n)))=1
    rw [if_pos h,onePow];rfl
  · intro h
    change (if n%2=0 then Int.ofNat (Nat.pow 1 n) else Int.neg (Int.ofNat (Nat.pow 1 n)))= Int.negSucc 0
    rw [if_neg (fun e=>Nat.noConfusion (h.symm.trans e)),onePow];rfl
section NaturalSign
variable [a:AddMonoid A] [s:SubtractionMonoid B]
local instance (priority:=4000) betaNeg : Neg B := s.toSubNegMonoid.toNeg
local instance (priority:=4000) betaZsmul : ZSMul B := s.toSubNegMonoid.toZSMul
local instance (priority:=4000) betaSMul : SMul Int B := ZSMul.toSMul
local instance (priority:=4000) betaInvNeg : InvolutiveNeg B := s.toInvolutiveNeg
private theorem oneScale (y:B) : (Int.ofNat 1)•y=y := by
  have e:=s.toSubNegMonoid.zsmul_succ' 0 y
  change (Int.ofNat 1)•y=(Int.ofNat 0)•y+y at e
  exact e.trans ((congrArg (fun z:B=>z+y) (s.toSubNegMonoid.zsmul_zero' y)).trans (zero_add y))
private theorem negOneScale (y:B) : (Int.negSucc 0)•y= -y := by
  have e:=s.toSubNegMonoid.zsmul_neg' 0 y
  change (Int.negSucc 0)•y= -((Int.ofNat 1)•y) at e
  rw [oneScale] at e;exact e
theorem antiAddNat (h:Anti f c) (n:Nat) : f (x+n•c)=(Int.pow (Int.negSucc 0) n)•f x := by
  have modLt: n%2<2:=Nat.mod_lt _ (by decide)
  have split:=fmSplitNat (m:=2) (by decide) n
  cases hm:n%2 with
  | zero=>
    have e:2*(n/2)=n:=by rw [hm,Nat.add_zero] at split;exact split
    rw [(intSign n).1 hm]
    change f (x+n•c)=(Int.ofNat 1)•f x
    rw [oneScale,←e]
    exact evenPer h (n/2) x
  | succ k=>
    have hlt : k.succ<2 := by first | exact modLt | rw [hm] at modLt; exact modLt
    have z:k=0:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hlt))
    subst k
    have e:2*(n/2)+1=n:=by rw [hm] at split;exact split
    rw [(intSign n).2 hm]
    change f (x+n•c)=(Int.negSucc 0)•f x
    rw [negOneScale,←e]
    exact oddAnti h (n/2) x
end NaturalSign
section NaturalSub
variable [g:AddGroup A] [s:SubtractionMonoid B]
local instance (priority:=4000) subalphaNeg : Neg A := g.toSubNegMonoid.toNeg
local instance (priority:=4000) subalphaSub : Sub A := g.toSubNegMonoid.toSub
local instance (priority:=4000) subbetaNeg : Neg B := s.toSubNegMonoid.toNeg
local instance (priority:=4000) subbetaZsmul : ZSMul B := s.toSubNegMonoid.toZSMul
local instance (priority:=4000) subbetaSMul : SMul Int B := ZSMul.toSMul
local instance (priority:=4000) subbetaInvNeg : InvolutiveNeg B := s.toInvolutiveNeg
theorem antiSubNat (h:Anti f c) (n:Nat) : f (x-n•c)=(Int.pow (Int.negSucc 0) n)•f x := by
  have q:=antiAddNat (x:=x-n•c) h n
  have shift : x-n•c+n•c=x := by
    rw [g.toSubNegMonoid.sub_eq_add_neg,add_assoc,g.neg_add_cancel,add_zero]
  rw [shift] at q
  have modLt:n%2<2:=Nat.mod_lt _ (by decide)
  cases hm:n%2 with
  | zero=>
    rw [(intSign n).1 hm] at q ⊢
    change f x=(Int.ofNat 1)•f (x-n•c) at q
    change f (x-n•c)=(Int.ofNat 1)•f x
    rw [oneScale] at q ⊢;exact q.symm
  | succ k=>
    have hlt:k.succ<2 := by first | exact modLt | rw [hm] at modLt;exact modLt
    have z:k=0:=Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hlt))
    subst k
    rw [(intSign n).2 hm] at q ⊢
    change f x=(Int.negSucc 0)•f (x-n•c) at q
    change f (x-n•c)=(Int.negSucc 0)•f x
    rw [negOneScale] at q ⊢
    have e:=congrArg Neg.neg q
    rw [s.toInvolutiveNeg.neg_neg] at e
    exact e.symm
end NaturalSub
section NaturalSubComm
variable [g:AddCommGroup A] [s:SubtractionMonoid B]
local instance (priority:=4000) commalphaNeg : Neg A := g.toAddGroup.toSubNegMonoid.toNeg
local instance (priority:=4000) commalphaSub : Sub A := g.toAddGroup.toSubNegMonoid.toSub
local instance (priority:=4000) commbetaNeg : Neg B := s.toSubNegMonoid.toNeg
local instance (priority:=4000) commbetaZsmul : ZSMul B := s.toSubNegMonoid.toZSMul
local instance (priority:=4000) commbetaSMul : SMul Int B := ZSMul.toSMul
theorem antiNatSub (h:Anti f c) (n:Nat) : f (n•c-x)=(Int.pow (Int.negSucc 0) n)•f (-x) := by
  rw [g.toAddGroup.toSubNegMonoid.sub_eq_add_neg,add_comm]
  exact antiAddNat h n
end NaturalSubComm
section ListProd
variable [Add A] [MulOneClass B]
theorem periodicProd (l:List (A→B)) (hl:∀ f∈l,Per f c) : Per l.prod c := by
  refine propagate (fun k=>∀ l:List (A→B),l.length=k→(∀ f∈l,Per f c)→Per l.prod c) ?_ ?_ l.length l rfl hl
  · intro l he h
    cases l with
    | nil=>intro x;rfl
    | cons a l=>exact False.elim (Nat.noConfusion he)
  · intro k ih l he h
    cases l with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons a l=>
      have pa:=h a (List.Mem.head _)
      have pl:=ih l (Nat.succ.inj he) (fun f hf=>h f (List.Mem.tail _ hf))
      intro x
      change a (x+c)*l.prod (x+c)=a x*l.prod x
      rw [pa,pl]
end ListProd
section ListSum
variable [Add A] [AddZeroClass B]
theorem periodicSum (l:List (A→B)) (hl:∀ f∈l,Per f c) : Per l.sum c := by
  refine propagate (fun k=>∀ l:List (A→B),l.length=k→(∀ f∈l,Per f c)→Per l.sum c) ?_ ?_ l.length l rfl hl
  · intro l he h
    cases l with
    | nil=>intro x;rfl
    | cons a l=>exact False.elim (Nat.noConfusion he)
  · intro k ih l he h
    cases l with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons a l=>
      have pa:=h a (List.Mem.head _)
      have pl:=ih l (Nat.succ.inj he) (fun f hf=>h f (List.Mem.tail _ hf))
      intro x
      change a (x+c)+l.sum (x+c)=a x+l.sum x
      rw [pa,pl]
end ListSum
section MapProdOne
variable {I:Type u} {M:Type v} [MulOneClass M]
theorem listMapOne {l:List I} : (l.map fun _=>(1:M)).prod=1 := by
  refine propagate (fun k=>∀ l:List I,l.length=k→(l.map fun _=>(1:M)).prod=1) ?_ ?_ l.length l rfl
  · intro l h;cases l with | nil=>rfl | cons a l=>exact False.elim (Nat.noConfusion h)
  · intro k ih l h
    cases l with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons a l=>change (1:M)*(l.map fun _=>(1:M)).prod=1;rw [ih l (Nat.succ.inj h),one_mul]
end MapProdOne
section MapSumZero
variable {I:Type u} {M:Type v} [AddZeroClass M]
theorem listMapZero {l:List I} : (l.map fun _=>(0:M)).sum=0 := by
  refine propagate (fun k=>∀ l:List I,l.length=k→(l.map fun _=>(0:M)).sum=0) ?_ ?_ l.length l rfl
  · intro l h;cases l with | nil=>rfl | cons a l=>exact False.elim (Nat.noConfusion h)
  · intro k ih l h
    cases l with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons a l=>change (0:M)+(l.map fun _=>(0:M)).sum=0;rw [ih l (Nat.succ.inj h),zero_add]
end MapSumZero
section Replicate
variable {M:Type u}
theorem multiProdRep [CommMonoid M] (n:Nat) (a:M) : (List.replicate n a).prod=a^n := by
  refine propagate (fun k=>(List.replicate k a).prod=a^k) ?_ ?_ n
  · rw [pow_zero];rfl
  · intro k h
    change a*(List.replicate k a).prod=a^(k+1)
    rw [h,pow_succ,mul_comm a]
theorem multiSumRep [AddCommMonoid M] (n:Nat) (a:M) : (List.replicate n a).sum=n•a := by
  refine propagate (fun k=>(List.replicate k a).sum=k•a) ?_ ?_ n
  · rw [zero_nsmul];rfl
  · intro k h
    change a+(List.replicate k a).sum=(k+1)•a
    rw [h,succ_nsmul,add_comm a]
end Replicate
end Peanlib.CloudAntiReach
