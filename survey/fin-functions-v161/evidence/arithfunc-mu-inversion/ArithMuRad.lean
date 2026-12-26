import ArithMu
namespace Peanlib.ArithMuRad
open Peanlib.ScopeListSum Peanlib.ArithFactorization Peanlib.ArithLcm Peanlib.ArithPrimeFold Peanlib.ArithExpansion Peanlib.ArithMu
universe u

abbrev subNegCF {R:Type u} [AddCommGroup R] : SubNegMonoid R := (inferInstance : AddCommGroup R).toAddGroup.toSubNegMonoid

local instance (priority:=10000) cleanGroupZero (R:Type u) [AddCommGroup R] : Zero R := (subNegCF (R:=R)).toAddMonoid.toAddZeroClass.toZero
local instance (priority:=10000) cleanGroupNeg (R:Type u) [AddCommGroup R] : Neg R := (subNegCF (R:=R)).toNeg
def gNeg {R:Type u} [AddCommGroup R] (x:R) : R := @Neg.neg R (subNegCF (R:=R)).toNeg x

def actCF {R:Type u} [AddCommGroup R] (a:Int) (x:R) : R := @ZSMul.zsmul R (subNegCF (R:=R)).toZSMul a x

theorem actZero {R:Type u} [AddCommGroup R] (v:R) : actCF 0 v=0 := @zero_zsmul R subNegCF v

theorem actOne {R:Type u} [AddCommGroup R] (v:R) : actCF 1 v=v := @one_zsmul R subNegCF v

theorem actNegOne {R:Type u} [AddCommGroup R] (v:R) : actCF (Int.negSucc 0) v=gNeg v := @neg_one_zsmul R subNegCF v

theorem gNegCancel {R:Type u} [AddCommGroup R] (v:R) : gNeg v+v=0 := AddGroup.neg_add_cancel v

theorem gNegZero {R:Type u} [AddCommGroup R] : gNeg (0:R)=0 := (add_zero _).symm.trans (gNegCancel (0:R))

theorem gNegNeg {R:Type u} [AddCommGroup R] (v:R) : gNeg (gNeg v)=v :=
  @neg_neg R ((inferInstance : AddCommGroup R).toAddGroup.toSubtractionMonoid.toInvolutiveNeg) v

theorem gNegAdd {R:Type u} [AddCommGroup R] (v w:R) : gNeg (v+w)=gNeg v+gNeg w :=
  (@SubtractionMonoid.neg_add_rev R (inferInstance : AddCommGroup R).toAddGroup.toSubtractionMonoid v w).trans (add_comm _ _)

theorem actNegSmall {R:Type u} [AddCommGroup R] (a:Int) (h:a=Int.ofNat 0∨a=Int.ofNat 1∨a=Int.negSucc 0) (v:R) : actCF (Int.neg a) v=gNeg (actCF a v) := by
  rcases h with rfl | rfl | rfl
  · change actCF 0 v=gNeg (actCF 0 v)
    rw [actZero,gNegZero]
  · change actCF (Int.negSucc 0) v=gNeg (actCF 1 v);rw [actNegOne,actOne]
  · change actCF 1 v=gNeg (actCF (Int.negSucc 0) v)
    rw [actOne,actNegOne,gNegNeg]

theorem actAddSmall {R:Type u} [AddCommGroup R] (a:Int) (h:a=Int.ofNat 0∨a=Int.ofNat 1∨a=Int.negSucc 0) (v w:R) : actCF a (v+w)=actCF a v+actCF a w := by
  rcases h with rfl | rfl | rfl
  · change actCF 0 (v+w)=actCF 0 v+actCF 0 w;rw [actZero,actZero,actZero,zero_add]
  · change actCF 1 (v+w)=actCF 1 v+actCF 1 w;rw [actOne,actOne,actOne]
  · rw [actNegOne,actNegOne,actNegOne,gNegAdd]

theorem mu1 : mu 1=1 := MuNative.ScopeListSum.digits_exact_mult.1

theorem muZeroNotSq (n:Nat) (h:¬cleanSquarefree n) : mu n=0 := by
  change MuNative.ScopeListSum.cleanMoebius n=0
  unfold MuNative.ScopeListSum.cleanMoebius
  have hs : ¬MuNative.ScopeListSum.cleanSquarefree n := h
  exact if_neg hs

theorem muScaleNeg (p d:Nat) (hp:factorPrime p) (h:Nat.Coprime p d) : mu (p*d)= Int.neg (mu d) := by
  have he : mu (p*d)=mu p*mu d := MuNative.ScopeListSum.digits_exact_mult.2 h
  rw [he,certMuPrime p hp]
  rcases certMuRange d with h0|h1|h2
  · rw [h0];rfl
  · rw [h1];rfl
  · rw [h2];rfl

theorem certFactorProduct (n:Nat) (hn:n≠0) : prodNat (cleanPrimeFactorsList n)=n := by
  apply Decidable.byContradiction
  intro bad
  apply OldProjection.exportedNegative
  intro app rest
  apply rest
  intro product rest
  apply rest
  intro member rest
  apply rest
  intro base rest
  apply rest
  intro evenLaw rest
  apply rest
  intro advance rest
  apply rest
  intro terminal rest
  apply rest
  intro leastPrime rest
  apply rest
  intro occurs rest
  apply rest
  intro cancel rest
  apply rest
  intro total rest
  apply rest
  intro unique rest
  apply rest
  intro next sorted
  exact bad (cleanFactorsProductValue app product n hn)

theorem certDvdPrimeMem {n p:Nat} (hn:n≠0) (hp:factorPrime p) (hd:p∣n) : p∈cleanPrimeFactorsList n := by
  let _ : Decidable (p∈cleanPrimeFactorsList n) := factorsMemDec _ _
  apply Decidable.byContradiction
  intro bad
  apply OldProjection.exportedNegative
  intro app rest
  apply rest
  intro product rest
  apply rest
  intro member rest
  apply rest
  intro base rest
  apply rest
  intro evenLaw rest
  apply rest
  intro advance rest
  apply rest
  intro terminal rest
  apply rest
  intro leastPrime rest
  apply rest
  intro occurs rest
  apply rest
  intro cancel rest
  apply rest
  intro total rest
  apply rest
  intro unique rest
  apply rest
  intro next sorted
  exact bad (factorPrimeDvdMemberValue app product base evenLaw advance terminal leastPrime occurs hn hp hd)

theorem certSqCount (n p:Nat) (h:cleanSquarefree n) : permCount p (cleanPrimeFactorsList n)≤1 := by
  apply Decidable.byContradiction
  intro bad
  apply OldProjection.exportedNegative
  intro app rest
  apply rest
  intro product rest
  apply rest
  intro member rest
  apply rest
  intro base rest
  apply rest
  intro evenLaw rest
  apply rest
  intro advance rest
  apply rest
  intro terminal rest
  apply rest
  intro leastPrime rest
  apply rest
  intro occurs rest
  apply rest
  intro cancel rest
  apply rest
  intro total rest
  apply rest
  intro unique rest
  apply rest
  intro next sorted
  exact bad (factorSquarefreeCount app product base evenLaw advance terminal leastPrime n p (cleanSquarefreeNonzero h) h)

theorem nodupProdDvd (l r:List Nat) (nd:l.Nodup) (sub:∀ p∈l,p∈r) : prodNat l∣prodNat r := by
  induction l generalizing r with
  | nil=>exact ⟨prodNat r,(Nat.one_mul _).symm⟩
  | cons a l ih=>
    obtain ⟨s,perm,_⟩:=permSplitMember (sub a (.head _))
    have sub' : ∀ p∈l,p∈s := by
      intro p hp
      have hm := permMemValue perm (sub p (.tail _ hp))
      cases hm with | head=>exact False.elim ((ndPair nd).1 hp) | tail _ h=>exact h
    obtain ⟨k,e⟩:=ih s (ndPair nd).2 sub'
    refine ⟨k,?_⟩
    change prodNat r=(a*prodNat l)*k
    exact (prodPermValue perm).trans ((congrArg (a*·) e).trans (Peanlib.ScopeListSum.mulAssoc _ _ _).symm)

def radCF (n:Nat) := prodNat (cleanPrimeFactorsList n).dedup

theorem radDvd {n:Nat} (hn:n≠0) : radCF n∣n := by
  have h:=nodupProdDvd (cleanPrimeFactorsList n).dedup (cleanPrimeFactorsList n) (factorDedupNodup _) (fun p hp=>(factorDedupMem _ _).mp hp)
  exact Eq.mp (congrArg (radCF n ∣ ·) (certFactorProduct n hn)) h

theorem radPos (n:Nat) : 0<radCF n :=
  prodPositiveCF _ (fun _ hp=>certPrimeMem ((factorDedupMem _ _).mp hp))

theorem squarefreeDvdRad {n d:Nat} (hn:n≠0) (hd:d∣n) (hs:cleanSquarefree d) : d∣radCF n := by
  have h:=nodupProdDvd (cleanPrimeFactorsList d) (cleanPrimeFactorsList n).dedup
    (cleanNodupFromCounts _ (certSqCount d · hs)) (fun p hp=>(factorDedupMem _ _).mpr (certDvdPrimeMem hn (certPrimeMem hp) (dvdTransCF (certMemberDvd hp) hd)))
  exact (certFactorProduct d (cleanSquarefreeNonzero hs)) ▸ h

theorem sumOneOfZero {R:Type u} [AddCommMonoid R] (f:Nat→R) (l:List Nat) (h:∀ p∈l,f p=0) : foldS f l=0 := by
  induction l with
  | nil=>rfl
  | cons a l ih=>change f a+foldS f l=0;rw [h a (.head _),ih (fun p hp=>h p (.tail _ hp)),zero_add]

theorem sumIncludeZero {R:Type u} [AddCommMonoid R] (f:Nat→R) (l s:List Nat)
    (nl:l.Nodup) (ns:s.Nodup) (sub:∀ p∈l,p∈s) (off:∀ p∈s,p∉l→f p=0) : foldS f s=foldS f l := by
  induction l generalizing s with
  | nil=>exact sumOneOfZero f s (fun p hp=>off p hp (fun h=>nomatch h))
  | cons a l ih=>
    obtain ⟨r,hperm,rsub⟩:=permSplitMember (sub a (.head _))
    have nd : (a::r).Nodup:=cleanNodupFromCounts _ (fun p=>Eq.mp (congrArg (·≤1) (permCountPerm hperm p)) (cleanNodupCounts s ns p))
    have aL:=(ndPair nl).1
    have aR:=(ndPair nd).1
    have subR : ∀ p∈l,p∈r:=by
      intro p hp
      have hm:=permMemValue hperm (sub p (.tail _ hp))
      cases hm with | head=>exact False.elim (aL hp) | tail _ hm=>exact hm
    have offR : ∀ p∈r,p∉l→f p=0:=by
      intro p hp hn
      apply off p (rsub p hp)
      intro hm
      cases hm with | head=>exact aR hp | tail _ hm=>exact hn hm
    exact (sumPerm f hperm).trans (congrArg (f a+·) (ih r (ndPair nl).2 (ndPair nd).2 subR offR))

theorem sumNeg {R:Type u} [AddCommGroup R] (f:Nat→R) (l:List Nat) : foldS (fun d=>gNeg (f d)) l=gNeg (foldS f l) := by
  induction l with
  | nil=>exact gNegZero.symm
  | cons a l ih=>change gNeg (f a)+foldS (fun d=>gNeg (f d)) l=gNeg (f a+foldS f l);rw [ih,gNegAdd]

theorem sumMuRad {R:Type u} [AddCommGroup R] (v:R) {n:Nat} (hn:n≠0) :
    foldS (fun d=>actCF (mu d) v) (divList n)=foldS (fun d=>actCF (mu d) v) (divList (radCF n)) := by
  apply sumIncludeZero _ _ _ (divNodup _) (divNodup _)
  · intro d hd
    have e:=(divMem _ _).mp hd
    exact divIntro hn e.1 (dvdTransCF e.2.2 (radDvd hn))
  · intro d hd hno
    have e:=(divMem _ _).mp hd
    have hns : ¬cleanSquarefree d := fun hs=>hno (divIntro (Nat.ne_of_gt (radPos n)) e.1 (squarefreeDvdRad hn e.2.2 hs))
    rw [muZeroNotSq d hns,actZero]

theorem sumMuCancel {R:Type u} [AddCommGroup R] (v:R) (p r:Nat) (hp:factorPrime p) (hr:r≠0) (no:¬p∣r) :
    foldS (fun d=>actCF (mu d) v) (divList (p*r))=0 := by
  let f := fun d=>actCF (mu d) v
  let l:=divList r
  have eq : foldS f (l.map (p*·))=gNeg (foldS f l) := by
    rw [sumMap]
    apply Eq.trans _ (sumNeg f l)
    apply sumCongr
    intro d hd
    have cop:=(certCopQuot p r d hp no ((divMem r d).mp hd).2.2).1
    change actCF (mu (p*d)) v=gNeg (actCF (mu d) v)
    rw [muScaleNeg p d hp cop]
    exact actNegSmall (mu d) (certMuRange d) v
  change foldS f (divList (p*r))=0
  rw [sumPerm f (divPartition certPartition p r hp hr no),sumAppend,eq,add_comm]
  exact gNegCancel _

theorem sumMuAct {R:Type u} [AddCommGroup R] (v:R) (n:Nat) (hn:0<n) :
    foldS (fun d=>actCF (mu d) v) (divList n)=if n=1 then v else 0 := by
  by_cases h:n=1
  · subst n
    change actCF (mu 1) v+0=(if (1:Nat)=1 then v else 0)
    rw [if_pos rfl,mu1,actOne,add_zero]
  · rw [if_neg h,sumMuRad v (Nat.ne_of_gt hn)]
    let l:=(cleanPrimeFactorsList n).dedup
    have nempty : l≠[] := by
      intro e
      have z : cleanPrimeFactorsList n=[] := by
        cases hs:cleanPrimeFactorsList n with
        | nil=>rfl
        | cons a s=>
          have hm : a∈cleanPrimeFactorsList n := hs ▸ List.Mem.head s
          have hm':a∈l := (factorDedupMem _ _).mpr hm
          rw [e] at hm';cases hm'
      have en:=certFactorProduct n (Nat.ne_of_gt hn)
      rw [z] at en
      exact h en.symm
    have nd : l.Nodup:=factorDedupNodup _
    have primes : ∀ p∈l,factorPrime p:=fun p hp=>certPrimeMem ((factorDedupMem _ _).mp hp)
    change foldS (fun d=>actCF (mu d) v) (divList (prodNat l))=0
    cases el:l with
    | nil=>exact False.elim (nempty el)
    | cons p r=>
      have primes' : ∀ q∈p::r,factorPrime q := Eq.mp (congrArg (fun s=>∀ q∈s,factorPrime q) el) primes
      have nd' : (p::r).Nodup := Eq.mp (congrArg List.Nodup el) nd
      have pr : ∀ q∈r,factorPrime q := fun q hq=>primes' q (.tail _ hq)
      exact sumMuCancel v p (prodNat r) (primes' p (.head _)) (Nat.ne_of_gt (prodPositiveCF _ pr)) (noPrimeDvdProd (primes' p (.head _)) pr (ndPair nd').1)
end Peanlib.ArithMuRad
#print axioms Peanlib.ArithMuRad.sumMuAct


