import ListFormPermNative
import ReplayModulo
open Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.ListFormPermNative
namespace Peanlib.FormPermModuloSupport
universe u v
abbrev FEPair (P Q:Prop):Prop := (P→Q→False)→False
abbrev FEL := ∀ m n k:Nat,NLt k m→NLt k (m+n)
abbrev FER := ∀ m n k:Nat,NLt k n→NLt (m+k) (m+n)
abbrev FEGe := ∀ m k:Nat,NLe m (m+k)
abbrev FEDiff := ∀ m n k d:Nat,m+d=k→NLt k (m+n)→NLt d n
abbrev FECancel := ∀ m d k:Nat,m+d=m+k→d=k
abbrev FEPred := ∀ n k:Nat,NLt k (n+1)→NLe k n
abbrev FELast := ∀ n k:Nat,NLt k (n+1)→NLe n k→k=n
abbrev FESucc := ∀ n k:Nat,NLt k n→NLt (k+1) (n+1)
abbrev FEStrict := ∀ k:Nat,NLt k (k+1)
abbrev FECert := FEPair FEL (FEPair FER (FEPair FEGe (FEPair FEDiff (FEPair FECancel (FEPair FEPred (FEPair FELast (FEPair FESucc (FEStrict))))))))
theorem feLeft (c:FECert) {m n k:Nat} (h:k<m) : k<m+n := (nLtIff _ _).mp (fun no=>c (fun law _=>law m n k ((nLtIff _ _).mpr h) no))
theorem feRight (c:FECert) {m n k:Nat} (h:k<n) : m+k<m+n := (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun law _=>law m n k ((nLtIff _ _).mpr h) no)))
theorem feGe (c:FECert) (m k:Nat) : m≤m+k := (nLeIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law m k no))))
theorem feDiff (c:FECert) {m n k d:Nat} (e:m+d=k) (h:k<m+n) : d<n := (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law m n k d e ((nLtIff _ _).mpr h) no)))))
theorem feCancel (c:FECert) (m d k:Nat) (e:m+d=m+k) : d=k := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law m d k e))))))
theorem fePred (c:FECert) {n k:Nat} (h:k<n+1) : k≤n := (nLeIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law n k ((nLtIff _ _).mpr h) no)))))))
theorem feLast (c:FECert) {n k:Nat} (h:k<n+1) (ge:n≤k) : k=n := by
  apply Decidable.byContradiction
  intro no
  exact c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law n k ((nLtIff _ _).mpr h) ((nLeIff _ _).mpr ge)))))))))
theorem feSucc (c:FECert) {n k:Nat} (h:k<n) : k+1<n+1 := (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>law n k ((nLtIff _ _).mpr h) no)))))))))
theorem feStrict (c:FECert) (k:Nat) : k<k+1 := (nLtIff _ _).mp (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ law=>law k no)))))))))
theorem feUndoCF (x z:Nat) : x+z-x=z := by
  induction x with
  | zero=>exact Nat.zero_add z
  | succ x ih=>exact (congrArg (fun a=>a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)
theorem feAddSubCF {x y:Nat} (h:x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩:=Nat.le.dest h
  have ez:z=y-x:=(feUndoCF x z).symm.trans (congrArg (fun w=>w-x) e)
  exact (congrArg (Nat.add x) ez).symm.trans e
theorem feUndoPA (c:FECert) (m k:Nat) : m+k-m=k := feCancel c m _ k (feAddSubCF (feGe c m k))
abbrev FMRG (n m r:Nat):=FEPair (m=0  →  r=n) (NLt 0 m  →  FEPair (NLt r m) (NEx fun q=>m*q+r=n))
abbrev FMSmall := ∀ n k r:Nat,FMRG k n r → NLt k n → r=k
abbrev FMSelf := ∀ n r:Nat,FMRG n n r → NLt 0 n → r=0
abbrev FMAdd := ∀ n k r:Nat,FMRG (n+k) n r → NLt k n → r=k
abbrev FMZero := ∀ m r:Nat,FMRG 0 m r → r=0
abbrev FMCert := FEPair FECert (FEPair FMSmall (FEPair FMSelf (FEPair FMAdd FMZero)))
theorem fmBase (c:FMCert) : FECert := fun no=>c (fun b _=>b no)
theorem fmSplitFuel (m:Nat) (hm:0<m) (fuel n:Nat) (hn:n<fuel) : m*Nat.div.go m hm fuel n hn+Nat.modCore.go m hm fuel n hn=n := by
  induction fuel generalizing n with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih=>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h:m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_*_),Nat.add_assoc]
      exact (congrArg (Nat.add m) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (feAddSubCF h)
    · rw [dif_neg h,dif_neg h];exact Nat.zero_add _
theorem fmSplitCore {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact fmSplitFuel m hm _ n _
theorem fmRemSmallCF {m n:Nat} (h:n<m) : Nat.modCore n m=n := by
  have hm:0<m:=Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]
theorem fmSplitNat {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+n%m=n := by
  have e:n%m=Nat.modCore n m:=by
    cases n with
    | zero=>exact (fmRemSmallCF hm).symm
    | succ n=>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h:m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (fmRemSmallCF (Nat.lt_of_not_ge h)).symm
  exact (congrArg (Nat.add (m*(n/m))) e).trans (fmSplitCore hm n)
theorem fmModZeroCF (n:Nat) : n%0=n := by
  cases n with
  | zero=>rfl
  | succ n=>
    change (if 0≤n.succ then Nat.modCore n.succ 0 else n.succ)=n.succ
    unfold Nat.modCore
    rw [if_pos (Nat.zero_le _),dif_neg (Nat.not_lt_zero _)]
theorem fmRemGraph (n m:Nat) : FMRG n m (n%m) := by
  intro h;apply h
  · intro e;cases e;exact fmModZeroCF n
  · intro hp no
    have hm:0<m:=(nLtIff _ _).mp hp
    apply no ((nLtIff _ _).mpr (Nat.mod_lt _ hm))
    intro reject;exact reject (n/m) (fmSplitNat hm n)
theorem fmSmallPA (c:FMCert) {n k:Nat} (h:k<n) : k%n=k := by
  apply Decidable.byContradiction;intro no
  exact c (fun _ r=>r (fun law _=>no (law n k (k%n) (fmRemGraph k n) ((nLtIff _ _).mpr h))))
theorem fmSelfPA (c:FMCert) {n:Nat} (h:0<n) : n%n=0 := by
  apply Decidable.byContradiction;intro no
  exact c (fun _ r=>r (fun _ r=>r (fun law _=>no (law n (n%n) (fmRemGraph n n) ((nLtIff _ _).mpr h)))))
theorem fmAddPA (c:FMCert) {n k:Nat} (h:k<n) : (n+k)%n=k := by
  apply Decidable.byContradiction;intro no
  exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>no (law n k ((n+k)%n) (fmRemGraph (n+k) n) ((nLtIff _ _).mpr h))))))
theorem fmZeroPA (c:FMCert) (n:Nat) : 0%n=0 := by
  apply Decidable.byContradiction;intro no
  exact c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ law=>no (law n (0%n) (fmRemGraph 0 n))))))
end Peanlib.FormPermModuloSupport
