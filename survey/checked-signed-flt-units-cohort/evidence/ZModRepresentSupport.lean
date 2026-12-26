import FinSignedSupport
namespace Peanlib.ZModInt
open Peanlib.FinSigned Peanlib.SignedBits Peanlib.SignedEncoding Peanlib.SignedDiv Peanlib.SignedCongr Peanlib.Compare
open Peanlib.ZModBridge Peanlib.ZModExtBridge

def zcastZ (m n:Nat) : ZMod m→ZMod n :=
  Nat.casesOn m (zint n) (fun m a=>zcast n a.val)

theorem zcastZIntCF (m n:Nat) (a:ZMod m) : zcastZ m n a=zint n (zout m a) := by
  cases m with
  | zero => rfl
  | succ m => exact (signedCastNatCF n a.val).symm

theorem zcastIdCF (S:NatSplitCert) (n:Nat) (a:ZMod n) : zcastZ n n a=a :=
  (zcastZIntCF n n a).trans (castRightInverseCF S n a)

theorem zcastInjectiveCF (S:NatSplitCert) (m n:Nat) (hm:m≠0) (h:m≤n) (a b:ZMod m) :
    zcastZ m n a=zcastZ m n b→a=b := by
  cases m with
  | zero => exact False.elim (hm rfl)
  | succ m =>
    intro e
    have E:= (natCastEqCF S n a.val b.val).mp e
    rw [smallModPACF S n a.val (Nat.lt_of_lt_of_le a.isLt h),smallModPACF S n b.val (Nat.lt_of_lt_of_le b.isLt h)] at E
    exact finEqCF _ _ E

theorem zcastZeroCF (S:NatSplitCert) (m n:Nat) : zcastZ m n (zzero m)=zzero n := by
  cases m with
  | zero => exact zintZeroCF n
  | succ m =>
    change zcast n ((0%m.succ))=zzero n
    rw [smallModPACF S _ 0 (Nat.succ_pos m)]
    cases n <;> rfl

theorem zcastEqZeroCF (S:NatSplitCert) (m n:Nat) (hm:m≠0) (h:m≤n) (a:ZMod m) :
    zcastZ m n a=zzero n↔a=zzero m := by
  constructor
  · intro e
    exact zcastInjectiveCF S m n hm h _ _ (e.trans (zcastZeroCF S m n).symm)
  · intro e
    rw [e,zcastZeroCF S]

theorem zcastCastCF (S:NatSplitCert) (m n:Nat) (hm:m≠0) (h:m≤n) (a:ZMod m) :
    zcastZ n m (zcastZ m n a)=a := by
  cases m with
  | zero => exact False.elim (hm rfl)
  | succ m =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n =>
      change zcast m.succ (a.val%n.succ)=a
      rw [smallModPACF S n.succ a.val (Nat.lt_of_lt_of_le a.isLt h)]
      exact (signedCastNatCF _ _).symm.trans (castRightInverseCF S m.succ a)

theorem zmodValInjCF (S:NatSplitCert) (n:Nat) (hn:n≠0) (a b:ZMod n) (h:a.val=b.val) : a=b := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ m =>
    exact (castRightInverseCF S m.succ a).symm.trans ((congrArg (fun v=>zint m.succ (Int.ofNat v)) h).trans (castRightInverseCF S m.succ b))

theorem natCastToNatCF (S:NatSplitCert) (n:Nat) (a:Int) (ha:0≤a) : zcast n a.toNat=zint n a := by
  cases a with
  | ofNat a =>
    apply (signedCastNatCF _ _).symm.trans
    exact (signedCastEqCF S n _ _).mpr rfl
  | negSucc a => cases ha

theorem zcastNatEqDecompCF (S:NatSplitCert) (m a:Nat) (z:ZMod m) (hm:m≠0) :
    zcast m a=z ↔ ∃ k:Nat, a=z.val+m*k := by
  cases m with
  | zero => exact False.elim (hm rfl)
  | succ m =>
    constructor
    · intro e
      have E:a%m.succ=z.val := congrArg Fin.val e
      refine ⟨a/m.succ,?_⟩
      exact (splitNat (Nat.succ_pos m) a).symm.trans ((Nat.add_comm _ _).trans (congrArg (fun r=>r+m.succ*(a/m.succ)) E))
    · rintro ⟨k,e⟩
      apply finEqCF
      change a%m.succ=z.val
      have E:m.succ*(a/m.succ)+a%m.succ=m.succ*k+z.val:=(splitNat (Nat.succ_pos m) a).trans (e.trans (Nat.add_comm _ _))
      exact (((recoverSplit m.succ (a/m.succ) k (a%m.succ) z.val).mp
        (S m.succ (a/m.succ) k (a%m.succ) z.val ((nltIff _ _).mpr (Nat.mod_lt _ (Nat.succ_pos m))) ((nltIff _ _).mpr z.isLt))).mp E).2

theorem castAddIteCF (S:NatSplitCert) (n:Nat) (a b:ZMod n) :
    zout n (zadd n a b)=if (n:Int)≤zout n a+zout n b then zout n a+zout n b-(n:Int) else zout n a+zout n b := by
  cases n with
  | zero =>
    change Int.add a b=if (0:Int)≤Int.add a b then Int.sub (Int.add a b) 0 else Int.add a b
    cases Int.decLe 0 (Int.add a b) with
    | isTrue h => rw [if_pos h];exact (addZeroCF (Int.add a b)).symm
    | isFalse h => rw [if_neg h]
  | succ m =>
    have E:=finAddIteCF S m.succ a b
    change Int.ofNat (Fin.val (Fin.add a b))=if a.val+b.val<m.succ then Int.ofNat (a.val+b.val) else Int.ofNat (a.val+b.val)-Int.ofNat m.succ at E
    change Int.ofNat (Fin.val (Fin.add a b))=if Int.ofNat m.succ≤Int.ofNat (a.val+b.val) then Int.ofNat (a.val+b.val)-Int.ofNat m.succ else Int.ofNat (a.val+b.val)
    cases Nat.decLt (a.val+b.val) m.succ with
    | isTrue h =>
      have hn:¬Int.ofNat m.succ≤Int.ofNat (a.val+b.val) := fun he=>Nat.not_lt_of_ge ((intNatLeCF _ _).mp he) h
      rw [if_neg hn]
      rw [if_pos h] at E
      exact E
    | isFalse h =>
      have hn:Int.ofNat m.succ≤Int.ofNat (a.val+b.val):=(intNatLeCF _ _).mpr (Nat.le_of_not_gt h)
      rw [if_pos hn]
      rw [if_neg h] at E
      exact E

theorem zmodNatAbsMinCF (S:NatSplitCert) (B:HalfBoundCert) (n:Nat) (x y:Int)
    (he:zint n x=zint n y) (hl:x.natAbs≤n/2) : x.natAbs≤y.natAbs := by
  cases n with
  | zero => exact Nat.le_of_eq (congrArg Int.natAbs he)
  | succ m =>
    have E:(zmin m.succ (zint m.succ x)).natAbs=x.natAbs := by
      cases x with
      | ofNat k =>
        have L:k≤m.succ/2:=hl
        change (zmin m.succ (zint m.succ (Int.ofNat k))).natAbs=k
        rw [show zint m.succ (Int.ofNat k)=zcast m.succ k from signedCastNatCF m.succ k,zminNatLeHalfCF S _ _ L]
        rfl
      | negSucc k =>
        have L:k.succ≤m.succ/2:=hl
        change (zmin m.succ (zint m.succ (-(Int.ofNat k.succ)))).natAbs=k.succ
        rw [zintNegCF S,zminAbsNegCF S B,show zint m.succ (Int.ofNat k.succ)=zcast m.succ k.succ from signedCastNatCF m.succ k.succ,zminNatLeHalfCF S _ _ L]
        rfl
    rw [←E]
    exact zminLowerBoundCF S B m.succ Nat.noConfusion _ y he.symm

theorem zmodCastSelfSuccCF (S:NatSplitCert) (n:Nat) : zcast n.succ n.succ=zzero n.succ := by
  apply finEqCF
  change n.succ%n.succ=0%n.succ
  rw [modSelfPACF S _ (Nat.succ_pos n),smallModPACF S _ _ (Nat.succ_pos n)]

theorem zmodCastAddSelfSuccCF (S:NatSplitCert) (n:Nat) : zadd n.succ (zcast n.succ n) (zone n.succ)=zzero n.succ := by
  cases n with
  | zero => rfl
  | succ n =>
    apply finEqCF
    change (n.succ%n.succ.succ+1%n.succ.succ)%n.succ.succ=0%n.succ.succ
    rw [smallModPACF S _ n.succ (Nat.lt_succ_self _),smallModPACF S _ 1 (Nat.succ_lt_succ (Nat.succ_pos n)),smallModPACF S _ 0 (Nat.succ_pos _)]
    exact modSelfPACF S _ (Nat.succ_pos _)

theorem zmodOneZeroCF (S:NatSplitCert) (n:Nat) : zone n=zzero n ↔ n=1 := by
  cases n with
  | zero =>
    constructor
    · intro h;exact False.elim (Nat.noConfusion (Int.ofNat.inj h))
    · intro h;exact False.elim (Nat.noConfusion h)
  | succ m =>
    cases m with
    | zero =>
      exact ⟨fun _=>rfl, fun _=>finEqCF _ _ rfl⟩
    | succ m =>
      constructor
      · intro h
        have E:1%m.succ.succ=0%m.succ.succ:=congrArg Fin.val h
        rw [smallModPACF S _ 1 (Nat.succ_lt_succ (Nat.succ_pos m)),smallModPACF S _ 0 (Nat.succ_pos _)] at E
        exact False.elim (Nat.noConfusion E)
      · intro h;exact False.elim (Nat.noConfusion (Nat.succ.inj h))

theorem zmodSubsingletonCF (S:NatSplitCert) (n:Nat) : Subsingleton (ZMod n) ↔ n=1 := by
  constructor
  · intro h
    exact (zmodOneZeroCF S n).mp (@Subsingleton.elim _ h (zone n) (zzero n))
  · intro h
    cases h
    refine ⟨fun a b=>finEqCF _ _ ?_⟩
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt)).trans (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ b.isLt)).symm

theorem zmodNontrivialCF (S:NatSplitCert) (n:Nat) : Nontrivial (ZMod n) ↔ n≠1 := by
  constructor
  · intro h e
    obtain ⟨a,b,ne⟩:=h.exists_pair_ne
    exact ne (@Subsingleton.elim _ ((zmodSubsingletonCF S n).mpr e) a b)
  · intro h
    exact ⟨⟨zone n,zzero n,fun e=>h ((zmodOneZeroCF S n).mp e)⟩⟩

theorem zmodValNegOneCF (S:NatSplitCert) (n:Nat) : (zneg n.succ (zone n.succ)).val=n := by
  cases n with
  | zero => rfl
  | succ m =>
    change (m.succ.succ-1%m.succ.succ)%m.succ.succ=m.succ
    rw [smallModPACF S _ 1 (Nat.succ_lt_succ (Nat.succ_pos m))]
    exact smallModPACF S _ _ (Nat.lt_succ_self m.succ)

theorem zmodNegOneNeOneCF (S:NatSplitCert) (n:Nat) (h:2<n) : zneg n (zone n)≠zone n := by
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ m =>
    intro E
    have F:=congrArg Fin.val E
    have G:m=1%m.succ:=(zmodValNegOneCF S m).symm.trans F
    rw [smallModPACF S _ 1 (Nat.lt_trans (Nat.lt_succ_self 1) h)] at G
    have H:2<2:=by rw [G] at h;exact h
    exact Nat.lt_irrefl 2 H

theorem znegZeroCF (S:NatSplitCert) (n:Nat) : zneg n (zzero n)=zzero n := by
  cases n with
  | zero => rfl
  | succ m =>
    apply finEqCF
    change (m.succ-0%m.succ)%m.succ=0%m.succ
    rw [smallModPACF S _ 0 (Nat.succ_pos m),Nat.sub_zero,modSelfPACF S _ (Nat.succ_pos m)]

theorem znegSelfIffCF (S:NatSplitCert) (n:Nat) (a:ZMod n) : zneg n a=a ↔ a=zzero n ∨ 2*a.val=n := by
  constructor
  · intro h
    cases n with
    | zero =>
      cases a with
      | ofNat a =>
        cases a with
        | zero => exact Or.inl rfl
        | succ a =>
          change Int.negSucc a=Int.ofNat a.succ at h
          exact False.elim (Int.noConfusion h)
      | negSucc a =>
        change Int.ofNat a.succ=Int.negSucc a at h
        exact False.elim (Int.noConfusion h)
    | succ m =>
      cases Nat.decEq a.val 0 with
      | isTrue E => exact Or.inl ((valZeroCF S m.succ a).mp E)
      | isFalse E =>
        have hp:0<a.val:=Nat.pos_of_ne_zero E
        have lt:m.succ-a.val<m.succ:=Nat.sub_lt (Nat.succ_pos m) hp
        have F:(m.succ-a.val)%m.succ=a.val:=congrArg Fin.val h
        rw [smallModPACF S _ _ lt] at F
        right
        rw [natDoubleCF]
        exact (congrArg (fun r=>a.val+r) F.symm).trans (addSub (Nat.le_of_lt a.isLt))
  · intro h
    cases h with
    | inl e => rw [e,znegZeroCF S]
    | inr e => exact znegHalfCF S n a e

theorem zmodTwoNegCF (S:NatSplitCert) (a:ZMod 2) : zneg 2 a=a := by
  apply (znegSelfIffCF S 2 a).mpr
  cases E:a.val with
  | zero => exact Or.inl ((valZeroCF S 2 a).mp E)
  | succ k =>
    cases k with
    | zero => exact Or.inr rfl
    | succ k =>
      have h:a.val<2:=a.isLt
      rw [E] at h
      exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) h)

theorem zmodNatAbsTwoCF (S:NatSplitCert) (a:Int) : zcast 2 a.natAbs=zint 2 a := by
  cases a with
  | ofNat a => exact (signedCastNatCF 2 a).symm.trans ((signedCastEqCF S 2 _ _).mpr rfl)
  | negSucc a =>
    change zcast 2 a.succ=zint 2 (-(Int.ofNat a.succ))
    rw [zintNegCF S,zmodTwoNegCF S]
    exact (signedCastNatCF _ _).symm

theorem zmodAbsTwoCF (S:NatSplitCert) (a:Int) : zint 2 (iabsCF a)=zint 2 a := by
  rw [iabsNatAbsCF]
  exact (signedCastNatCF _ _).trans (zmodNatAbsTwoCF S a)

theorem noDoubleOddCF (S:NatSplitCert) (n a:Nat) (odd:∃ k:Nat,n=2*k+1) : 2*a≠n := by
  intro h
  have E:zcast 2 (2*a)=zzero 2:=(natEvenCF S _).mpr ⟨a,natDoubleCF a⟩
  have F:= (natOddCF S n).mpr odd
  rw [h] at E
  exact Nat.noConfusion (Nat.succ.inj ((zmodOneZeroCF S 2).mp (F.symm.trans E)))

theorem zmodNeNegOddCF (S:NatSplitCert) (n:Nat) (odd:∃ k:Nat,n=2*k+1) (a:ZMod n) (ha:a≠zzero n) :
    a≠zneg n a := by
  intro e
  cases (znegSelfIffCF S n a).mp e.symm with
  | inl z => exact ha z
  | inr h => exact noDoubleOddCF S _ _ odd h

theorem zmodAddSelfOddCF (S:NatSplitCert) (n:Nat) (odd:∃ k:Nat,n=2*k+1) (a:ZMod n) :
    zadd n a a=zzero n↔a=zzero n := by
  cases n with
  | zero =>
    obtain ⟨k,e⟩:=odd
    exact False.elim (Nat.noConfusion e)
  | succ m =>
    constructor
    · intro e
      have E:(a.val+a.val)%m.succ=0%m.succ:=congrArg Fin.val e
      rw [smallModPACF S _ 0 (Nat.succ_pos m)] at E
      cases Nat.decLt (a.val+a.val) m.succ with
      | isTrue h =>
        rw [smallModPACF S _ _ h] at E
        have F:a.val=0:=Nat.eq_zero_of_le_zero (E ▸ Nat.le_add_right a.val a.val)
        exact (valZeroCF S m.succ a).mp F
      | isFalse h =>
        have hm:m.succ≤a.val+a.val:=Nat.le_of_not_gt h
        have F:m.succ+(a.val+a.val-m.succ)=a.val+a.val:=addSub hm
        have hh:a.val+a.val-m.succ<m.succ:=Nat.lt_of_add_lt_add_left (F.symm ▸ Nat.add_lt_add a.isLt a.isLt)
        have Z:(a.val+a.val-m.succ)=0:=(modOnceCF S m.succ _ hh).symm.trans ((congrArg (fun x=>x%m.succ) F).trans E)
        have EQ:2*a.val=m.succ:=(natDoubleCF a.val).trans (F.symm.trans ((congrArg (fun x=>m.succ+x) Z).trans (Nat.add_zero _)))
        exact False.elim (noDoubleOddCF S m.succ a.val odd EQ)
    · intro e
      rw [e]
      apply finEqCF
      change (0%m.succ+0%m.succ)%m.succ=0%m.succ
      rw [smallModPACF S _ 0 (Nat.succ_pos m)]
      rfl

end Peanlib.ZModInt
#print axioms Peanlib.ZModInt.zmodNeNegOddCF
#print axioms Peanlib.ZModInt.zmodAddSelfOddCF
#print axioms Peanlib.ZModInt.znegSelfIffCF
#print axioms Peanlib.ZModInt.zmodTwoNegCF
#print axioms Peanlib.ZModInt.zmodNatAbsTwoCF
#print axioms Peanlib.ZModInt.zmodAbsTwoCF
#print axioms Peanlib.ZModInt.zmodNatAbsMinCF
#print axioms Peanlib.ZModInt.zmodCastSelfSuccCF
#print axioms Peanlib.ZModInt.zmodCastAddSelfSuccCF
#print axioms Peanlib.ZModInt.zmodOneZeroCF
#print axioms Peanlib.ZModInt.zmodSubsingletonCF
#print axioms Peanlib.ZModInt.zmodNontrivialCF
#print axioms Peanlib.ZModInt.zmodValNegOneCF
#print axioms Peanlib.ZModInt.zmodNegOneNeOneCF
#print axioms Peanlib.ZModInt.zcastIdCF
#print axioms Peanlib.ZModInt.zcastInjectiveCF
#print axioms Peanlib.ZModInt.zcastEqZeroCF
#print axioms Peanlib.ZModInt.zcastCastCF
#print axioms Peanlib.ZModInt.zmodValInjCF
#print axioms Peanlib.ZModInt.natCastToNatCF
#print axioms Peanlib.ZModInt.zcastNatEqDecompCF
#print axioms Peanlib.ZModInt.castAddIteCF
#print axioms Peanlib.ZModBridge.zone
#print axioms Peanlib.ZModBridge.zzero
#print axioms Nat.succ_lt_succ
