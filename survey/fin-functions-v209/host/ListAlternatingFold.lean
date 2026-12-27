import ListAntiFold
open Peanlib.ListAntiFold Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.ListAlternatingFold
universe u
set_option maxHeartbeats 0

-- Clean native Euclidean parity interpretation, reused from v169.
theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) : m*a+r < m*b+s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m*a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r<m) (hs : s<m) (he : m*a+r=m*b+s) : a=b ∧ r=s := by
  have e : a=b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (smaller h hs))
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (smaller h hr))
  subst b
  exact ⟨rfl,(readSub he).trans (undo _ _)⟩

theorem addSub {x y : Nat} (h : x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩ := Nat.le.dest h
  exact (congrArg (fun v => x+v) (readSub e)).symm.trans e

theorem splitFuel (m : Nat) (hm : 0<m) (fuel n : Nat) (hn : n<fuel) :
    m * Nat.div.go m hm fuel n hn + Nat.modCore.go m hm fuel n hn = n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h : m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_ * _),Nat.add_assoc]
      exact (congrArg (fun r => m+r) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h,dif_neg h]; exact Nat.zero_add _

theorem splitCore {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact splitFuel m hm _ n _

theorem remSmall {m n : Nat} (h : n<m) : Nat.modCore n m=n := by
  have hm : 0<m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]

theorem splitNat {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+n%m=n := by
  have e : n%m=Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h : m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (fun r => m*(n/m)+r) e).trans (splitCore hm n)


theorem residueOneCF (n:Nat)(h:n%2≠0) : n%2=1 := by
  have hr:n%2<2:=Nat.mod_lt n (Nat.succ_pos 1)
  have hh : n%2≤1:=Nat.le_of_lt_succ hr
  cases e:n%2 with
  | zero=>exact False.elim (h e)
  | succ a=>have en:a=0:=Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Eq.mp (congrArg (fun t:Nat=>t≤1) e) hh));exact congrArg Nat.succ en

theorem modSuccEven (n:Nat)(h:n%2=0) : (n+1)%2=1 := by
  have e:2*(n/2)+n%2=n:=splitNat (Nat.succ_pos 1) n
  have en:n+1=2*(n/2)+1:=congrArg (·+1) (e.symm.trans (congrArg (2*(n/2)+·) h))
  exact (splitUnique (Nat.mod_lt (n+1) (Nat.succ_pos 1)) (Nat.lt_succ_self 1) ((splitNat (Nat.succ_pos 1) (n+1)).trans en)).2

theorem modSuccOdd (n:Nat)(h:n%2≠0) : (n+1)%2=0 := by
  have e:2*(n/2)+n%2=n:=splitNat (Nat.succ_pos 1) n
  have en:n+1=2*(n/2+1)+0 := by
    calc
      _=(2*(n/2)+1)+1:=congrArg (·+1) (e.symm.trans (congrArg (2*(n/2)+·) (residueOneCF n h)))
      _=2*(n/2)+2:=Nat.add_assoc _ _ _
      _=2*(n/2+1)+0:=(Nat.mul_succ 2 (n/2)).symm
  exact (splitUnique (Nat.mod_lt (n+1) (Nat.succ_pos 1)) (Nat.succ_pos 1) ((splitNat (Nat.succ_pos 1) (n+1)).trans en)).2


theorem natOnePowCF (n:Nat):Nat.pow 1 n=1 := by
  induction n with
  | zero=>rfl
  | succ n ih=>change Nat.pow 1 n*1=1;rw [ih,Nat.mul_one]

def signPowCF (n:Nat):Int := Int.pow (Int.negSucc 0) n

theorem signPosCF (n:Nat)(h:n%2=0):signPowCF n=Int.ofNat 1 := by
  change (if n%2=0 then Int.ofNat (Nat.pow 1 n) else Int.neg (Int.ofNat (Nat.pow 1 n)))=Int.ofNat 1
  rw [if_pos h,natOnePowCF]

theorem signNegCF (n:Nat)(h:n%2≠0):signPowCF n=Int.negSucc 0 := by
  change (if n%2=0 then Int.ofNat (Nat.pow 1 n) else Int.neg (Int.ofNat (Nat.pow 1 n)))=Int.negSucc 0
  rw [if_neg h,natOnePowCF];rfl

-- Head selector transport uses the full PA certified finite index path directly.
theorem ofFnHeadPA {A:Type u}(n:Nat)(f:Fin (n+1)→A):List.ofFn f=f (zeroAt n)::List.ofFn (fun i:Fin n=>f i.succ) := by
  let r:=List.ofFn (fun i:Fin n=>f i.succ)
  have hr:r.length=n:=ofFnLenCF n _
  have hl:(List.ofFn f).length=n+1:=ofFnLenCF (n+1) f
  have he:(f (zeroAt n)::r).length=n+1:=congrArg Nat.succ hr
  apply basicExtGetPA (shiftC C) (zeroC C) _ _ (hl.trans he.symm)
  intro i hi hj
  have hn:i<n+1:=hl ▸ hi
  cases i with
  | zero=>exact ofFnGetPA (unshiftC C) (n+1) f 0 hi hn
  | succ i=>
    have h0:i<n:=(nLtIff _ _).mp (unshiftC C n i ((nLtIff _ _).mpr hn))
    have h1:i<r.length:=hr.symm ▸ h0
    exact (ofFnGetPA (unshiftC C) (n+1) f (i+1) hi hn).trans (ofFnGetPA (unshiftC C) n (fun i:Fin n=>f i.succ) i h1 h0).symm

section Mul
variable {G:Type u}[CommGroup G]
local instance (priority:=10000) cleanInv : Inv G := (groupDivCF (G:=G)).toInv
local instance (priority:=10000) cleanOne : One G := (groupDivCF (G:=G)).toMonoid.toMulOneClass.toOne
local instance (priority:=10000) cleanMul : Mul G := (groupDivCF (G:=G)).toMonoid.toMulOneClass.toMul
local instance (priority:=10000) cleanZPow : ZPow G := (groupDivCF (G:=G)).toZPow

theorem zpowOneCF (a:G):a^(Int.ofNat 1)=a :=
  (DivInvMonoid.zpow_succ' 0 a).trans ((congrArg (·*a) (DivInvMonoid.zpow_zero' a)).trans (one_mul _))
theorem zpowNegOneCF (a:G):a^(Int.negSucc 0)=a⁻¹ :=
  (DivInvMonoid.zpow_neg' 0 a).trans (congrArg (fun z:G=>z⁻¹) (zpowOneCF a))

theorem signStepCF (a:G)(n:Nat):a^signPowCF (n+1)=(a^signPowCF n)⁻¹ := by
  by_cases h:n%2=0
  · have h1:(n+1)%2≠0:=fun e=>Nat.noConfusion ((modSuccEven n h).symm.trans e)
    rw [signPosCF n h,signNegCF _ h1,zpowOneCF,zpowNegOneCF]
  · rw [signNegCF n h,signPosCF _ (modSuccOdd n h),zpowNegOneCF,zpowOneCF,inv_inv]

theorem altConsCF (a:G)(l:List G):List.alternatingProd (a::l)=a*(List.alternatingProd l)⁻¹ := by
  induction l generalizing a with
  | nil=>change a=a*((1:G)⁻¹);rw [invOneCF,mul_one]
  | cons b l ih=>
    change a*b⁻¹*List.alternatingProd l=a*(List.alternatingProd (b::l))⁻¹
    rw [ih b,mulInvRevCF,inv_inv]
    exact (mul_assoc _ _ _).trans (congrArg (a*·) (mul_comm _ _))

theorem altAppendOfFnPA (n:Nat)(f:Fin n→G)(r:List G):List.alternatingProd (List.ofFn f++r)=List.alternatingProd (List.ofFn f)*(List.alternatingProd r)^signPowCF n := by
  induction n with
  | zero=>change List.alternatingProd r=1*(List.alternatingProd r)^signPowCF 0;rw [signPosCF 0 rfl,zpowOneCF,one_mul]
  | succ n ih=>
    let a:=f (zeroAt n);let l:=List.ofFn (fun i:Fin n=>f i.succ)
    rw [ofFnHeadPA n f]
    change List.alternatingProd (a::(l++r))=List.alternatingProd (a::l)*(List.alternatingProd r)^signPowCF (n+1)
    rw [altConsCF a (l++r),altConsCF a l,ih (fun i:Fin n=>f i.succ),mulInvRevCF,signStepCF]
    exact (congrArg (a*·) (mul_comm _ _)).trans (mul_assoc _ _ _).symm

theorem exact_alternatingProd_append (l r:List G):List.alternatingProd (l++r)=List.alternatingProd l*(List.alternatingProd r)^signPowCF l.length :=
  by
    have h:=altAppendOfFnPA l.length l.get r
    rw [ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l] at h
    exact h

theorem altReverseStepCF (a b:G)(n:Nat):b^signPowCF (n+1)*a^signPowCF n=(a*b⁻¹)^signPowCF (n+2) := by
  rw [show n+2=(n+1)+1 from rfl,signStepCF (a*b⁻¹) (n+1),signStepCF (a*b⁻¹) n,inv_inv,signStepCF b n]
  by_cases h:n%2=0
  · rw [signPosCF n h,zpowOneCF b,zpowOneCF a,zpowOneCF (a*b⁻¹)]
    exact mul_comm _ _
  · rw [signNegCF n h,zpowNegOneCF b,zpowNegOneCF a,zpowNegOneCF (a*b⁻¹),inv_inv,mulInvRevCF,inv_inv]

theorem altReverseOfFnPA (n:Nat)(f:Fin n→G):List.alternatingProd (List.ofFn f).reverse=(List.alternatingProd (List.ofFn f))^signPowCF (n+1) := by
  induction n with
  | zero=>change (1:G)=((1:G)^signPowCF 1);rw [signNegCF 1 (fun h=>Nat.noConfusion h),zpowNegOneCF,invOneCF]
  | succ n ih=>
    let a:=f (zeroAt n);let l:=List.ofFn (fun i:Fin n=>f i.succ)
    rw [ofFnHeadPA n f,rotReverseCons,exact_alternatingProd_append,ih (fun i:Fin n=>f i.succ)]
    change (List.alternatingProd l)^signPowCF (n+1)*(a^signPowCF l.reverse.length)=(List.alternatingProd (a::l))^signPowCF (n+1+1)
    have hlen:l.reverse.length=n:=(rotRevLen l).trans (ofFnLenCF n _)
    rw [hlen,altConsCF]
    exact altReverseStepCF _ _ _

theorem exact_alternatingProd_reverse (l:List G):List.alternatingProd l.reverse=(List.alternatingProd l)^signPowCF (l.length+1) :=
  by
    have h:=altReverseOfFnPA l.length l.get
    rw [ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l] at h
    exact h
end Mul

section Add
variable {G:Type u}[AddCommGroup G]
local instance (priority:=10000) cleanNeg : Neg G := (groupSubCF (G:=G)).toNeg
local instance (priority:=10000) cleanZero : Zero G := (groupSubCF (G:=G)).toAddMonoid.toAddZeroClass.toZero
local instance (priority:=10000) cleanAdd : Add G := (groupSubCF (G:=G)).toAddMonoid.toAddZeroClass.toAdd
local instance (priority:=10000) cleanZSMul : ZSMul G := (groupSubCF (G:=G)).toZSMul

theorem zsmulOneCF (a:G):(Int.ofNat 1)•a=a :=
  (SubNegMonoid.zsmul_succ' 0 a).trans ((congrArg (·+a) (SubNegMonoid.zsmul_zero' a)).trans (zero_add _))
theorem zsmulNegOneCF (a:G):(Int.negSucc 0)•a=-a :=
  (SubNegMonoid.zsmul_neg' 0 a).trans (congrArg (fun z:G=>-z) (zsmulOneCF a))

theorem signStepAddCF (a:G)(n:Nat):signPowCF (n+1)•a= -(signPowCF n•a) := by
  by_cases h:n%2=0
  · have h1:(n+1)%2≠0:=fun e=>Nat.noConfusion ((modSuccEven n h).symm.trans e)
    rw [signPosCF n h,signNegCF _ h1,zsmulOneCF,zsmulNegOneCF]
  · rw [signNegCF n h,signPosCF _ (modSuccOdd n h),zsmulNegOneCF,zsmulOneCF,neg_neg]

theorem altConsAddCF (a:G)(l:List G):List.alternatingSum (a::l)=a+(-List.alternatingSum l) := by
  induction l generalizing a with
  | nil=>change a=a+(-(0:G));rw [negZeroCF,add_zero]
  | cons b l ih=>
    change a+(-b)+List.alternatingSum l=a+(-List.alternatingSum (b::l))
    rw [ih b,negAddRevCF,neg_neg]
    exact (add_assoc _ _ _).trans (congrArg (a+·) (add_comm _ _))

theorem altAppendAddOfFnPA (n:Nat)(f:Fin n→G)(r:List G):List.alternatingSum (List.ofFn f++r)=List.alternatingSum (List.ofFn f)+signPowCF n•(List.alternatingSum r) := by
  induction n with
  | zero=>change List.alternatingSum r=0+signPowCF 0•(List.alternatingSum r);rw [signPosCF 0 rfl,zsmulOneCF,zero_add]
  | succ n ih=>
    let a:=f (zeroAt n);let l:=List.ofFn (fun i:Fin n=>f i.succ)
    rw [ofFnHeadPA n f]
    change List.alternatingSum (a::(l++r))=List.alternatingSum (a::l)+signPowCF (n+1)•(List.alternatingSum r)
    rw [altConsAddCF a (l++r),altConsAddCF a l,ih (fun i:Fin n=>f i.succ),negAddRevCF,signStepAddCF]
    exact (congrArg (a+·) (add_comm _ _)).trans (add_assoc _ _ _).symm

theorem exact_alternatingSum_append (l r:List G):List.alternatingSum (l++r)=List.alternatingSum l+signPowCF l.length•(List.alternatingSum r) := by
  have h:=altAppendAddOfFnPA l.length l.get r
  rw [ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l] at h
  exact h

theorem altReverseStepAddCF (a b:G)(n:Nat):signPowCF (n+1)•b+signPowCF n•a=signPowCF (n+2)•(a+(-b)) := by
  rw [show n+2=(n+1)+1 from rfl,signStepAddCF (a+(-b)) (n+1),signStepAddCF (a+(-b)) n,neg_neg,signStepAddCF b n]
  by_cases h:n%2=0
  · rw [signPosCF n h,zsmulOneCF b,zsmulOneCF a,zsmulOneCF (a+(-b))]
    exact add_comm _ _
  · rw [signNegCF n h,zsmulNegOneCF b,zsmulNegOneCF a,zsmulNegOneCF (a+(-b)),neg_neg,negAddRevCF,neg_neg]

theorem altReverseAddOfFnPA (n:Nat)(f:Fin n→G):List.alternatingSum (List.ofFn f).reverse=signPowCF (n+1)•(List.alternatingSum (List.ofFn f)) := by
  induction n with
  | zero=>change (0:G)=signPowCF 1•(0:G);rw [signNegCF 1 (fun h=>Nat.noConfusion h),zsmulNegOneCF,negZeroCF]
  | succ n ih=>
    let a:=f (zeroAt n);let l:=List.ofFn (fun i:Fin n=>f i.succ)
    rw [ofFnHeadPA n f,rotReverseCons,exact_alternatingSum_append,ih (fun i:Fin n=>f i.succ)]
    change signPowCF (n+1)•(List.alternatingSum l)+signPowCF l.reverse.length•a=signPowCF (n+1+1)•(List.alternatingSum (a::l))
    have hlen:l.reverse.length=n:=(rotRevLen l).trans (ofFnLenCF n _)
    rw [hlen,altConsAddCF]
    exact altReverseStepAddCF _ _ _

theorem exact_alternatingSum_reverse (l:List G):List.alternatingSum l.reverse=signPowCF (l.length+1)•(List.alternatingSum l) := by
  have h:=altReverseAddOfFnPA l.length l.get
  rw [ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l] at h
  exact h
end Add
end Peanlib.ListAlternatingFold
#print axioms Peanlib.ListAlternatingFold.exact_alternatingProd_append
#print axioms Peanlib.ListAlternatingFold.exact_alternatingProd_reverse
#print axioms Peanlib.ListAlternatingFold.exact_alternatingSum_append
#print axioms Peanlib.ListAlternatingFold.exact_alternatingSum_reverse
