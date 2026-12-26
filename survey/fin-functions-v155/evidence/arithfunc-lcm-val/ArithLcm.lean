import ArithFactorization
namespace Peanlib.ArithLcm
open Peanlib.ScopeListSum Peanlib.ArithFactorization
universe u
abbrev SF := Peanlib.FactorizationView.scalarFactor
abbrev MinMaxCF : Prop := ∀ p x y : Nat, factorPrime p → x≠0 → y≠0 →
  (SF x p≤SF y p → SF (Nat.gcd x y) p=SF x p ∧ SF (Nat.lcm x y) p=SF y p) ∧
  (SF y p≤SF x p → SF (Nat.gcd x y) p=SF y p ∧ SF (Nat.lcm x y) p=SF x p)

theorem certCountScalar (n p : Nat) : permCount p (cleanPrimeFactorsList n)=SF n p := by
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
  exact bad (permCountScalarEq app product base evenLaw advance terminal leastPrime occurs total unique n p)

def foldCF {R : Type u} [CommMonoid R] (w : Nat→R) (l : List Nat) : R := (l.map w).prod

theorem foldPerm {R : Type u} [CommMonoid R] (w : Nat→R) {l r : List Nat} (h : List.Perm l r) : foldCF w l=foldCF w r := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (w a * ·) ih
  | swap a b l => exact (mul_assoc _ _ _).symm.trans ((congrArg (·*foldCF w l) (mul_comm _ _)).trans (mul_assoc _ _ _))
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem foldOne {R : Type u} [CommMonoid R] (w : Nat→R) (s : List Nat) (h : ∀ p∈s,w p=1) : foldCF w s=1 := by
  induction s with
  | nil => rfl
  | cons a l ih =>
    change w a * foldCF w l=1
    rw [h a (.head _),ih (fun p hm=>h p (.tail _ hm)),one_mul]

theorem ndPair {p : Nat} {s : List Nat} (nd : (p::s).Nodup) : p∉s ∧ s.Nodup := by
  cases nd with | cons h t => exact ⟨fun hm=>h p hm rfl,t⟩

theorem foldInclude {R : Type u} [CommMonoid R] (w : Nat→R) (l s : List Nat)
    (ndL : l.Nodup) (ndS : s.Nodup) (sub : ∀ p∈l,p∈s) (off : ∀ p∈s,p∉l→w p=1) : foldCF w s=foldCF w l := by
  induction l generalizing s with
  | nil => exact foldOne w s (fun p hp=>off p hp (fun h=>nomatch h))
  | cons a l ih =>
    obtain ⟨r,hperm,rsub⟩ := permSplitMember (sub a (.head _))
    have nd : (a::r).Nodup := cleanNodupFromCounts _ (fun p=>Eq.mp (congrArg (·≤1) (permCountPerm hperm p)) (cleanNodupCounts s ndS p))
    have aL := (ndPair ndL).1
    have aR := (ndPair nd).1
    have subR : ∀ p∈l,p∈r := by
      intro p hp
      have hm := permMemValue hperm (sub p (.tail _ hp))
      cases hm with
      | head => exact False.elim (aL hp)
      | tail _ hm => exact hm
    have offR : ∀ p∈r,p∉l→w p=1 := by
      intro p hp hn
      apply off p (rsub p hp)
      intro hm
      cases hm with
      | head => exact aR hp
      | tail _ hm => exact hn hm
    exact (foldPerm w hperm).trans (congrArg (w a * ·) (ih r (ndPair ndL).2 (ndPair nd).2 subR offR))

def weight {R : Type u} [CommMonoid R] (f : Nat→R) (n p : Nat) : R := f (Nat.pow p (SF n p))

theorem factorToCommon {R : Type u} [CommMonoid R] (f : Nat→R) (hf : f 1=1) (n : Nat) (s : List Nat)
    (nd : s.Nodup) (sub : ∀ p∈(cleanPrimeFactorsList n).dedup,p∈s) :
    factorFold n f=foldCF (weight f n) s := by
  apply Eq.symm
  apply foldInclude (weight f n) _ s (factorDedupNodup _) nd sub
  intro p _ hp
  have z : SF n p=0 := (certCountScalar n p).symm.trans (permCountZero _ _ (fun h=>hp ((factorDedupMem _ _).mpr h)))
  unfold weight
  rw [z]
  exact hf

theorem foldMul {R : Type u} [CommMonoid R] (w z : Nat→R) (s : List Nat) :
    foldCF w s*foldCF z s=foldCF (fun p=>w p*z p) s := by
  induction s with
  | nil => exact one_mul _
  | cons a s ih =>
    change (w a*foldCF w s)*(z a*foldCF z s)=(w a*z a)*foldCF (fun p=>w p*z p) s
    rw [← ih]
    exact (mul_assoc _ _ _).trans ((congrArg (w a*·) ((mul_assoc _ _ _).symm.trans ((congrArg (·*foldCF z s) (mul_comm _ _)).trans (mul_assoc _ _ _)))).trans (mul_assoc _ _ _).symm)

theorem foldCongr {R : Type u} [CommMonoid R] (w z : Nat→R) (s : List Nat)
    (h : ∀ p∈s,w p=z p) : foldCF w s=foldCF z s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change w a*foldCF w s=z a*foldCF z s
    rw [h a (.head _),ih (fun p hm=>h p (.tail _ hm))]

def common (a b : Nat) : List Nat := (cleanPrimeFactorsList a ++ cleanPrimeFactorsList b ++ cleanPrimeFactorsList (Nat.gcd a b) ++ cleanPrimeFactorsList (Nat.lcm a b)).dedup

theorem commonSubset (a b p : Nat) :
    (p∈(cleanPrimeFactorsList a).dedup→p∈common a b) ∧
    (p∈(cleanPrimeFactorsList b).dedup→p∈common a b) ∧
    (p∈(cleanPrimeFactorsList (Nat.gcd a b)).dedup→p∈common a b) ∧
    (p∈(cleanPrimeFactorsList (Nat.lcm a b)).dedup→p∈common a b) := by
  constructor
  · intro h
    exact (factorDedupMem _ _).mpr (appendMemCF.mpr (.inl (appendMemCF.mpr (.inl (appendMemCF.mpr (.inl ((factorDedupMem _ _).mp h)))))))
  constructor
  · intro h
    exact (factorDedupMem _ _).mpr (appendMemCF.mpr (.inl (appendMemCF.mpr (.inl (appendMemCF.mpr (.inr ((factorDedupMem _ _).mp h)))))))
  constructor
  · intro h
    exact (factorDedupMem _ _).mpr (appendMemCF.mpr (.inl (appendMemCF.mpr (.inr ((factorDedupMem _ _).mp h)))))
  · intro h
    exact (factorDedupMem _ _).mpr (appendMemCF.mpr (.inr ((factorDedupMem _ _).mp h)))

theorem commonPrime (a b p : Nat) (hp : p∈common a b) : factorPrime p := by
  have e := (factorDedupMem _ _).mp hp
  cases appendMemCF.mp e with
  | inr h => exact certPrimeMem h
  | inl h =>
    cases appendMemCF.mp h with
    | inr h => exact certPrimeMem h
    | inl h =>
      cases appendMemCF.mp h with
      | inl h => exact certPrimeMem h
      | inr h => exact certPrimeMem h

theorem gcdZeroLeft (b : Nat) : Nat.gcd 0 b=b := by
  let h := Peanlib.Compare.gcdGreatest 0 b
  exact Peanlib.Compare.dvdEqual h.2.1 (h.2.2 b ⟨0,(Nat.mul_zero b).symm⟩ ⟨1,(Nat.mul_one b).symm⟩)

theorem gcdZeroRight (a : Nat) : Nat.gcd a 0=a := by
  let h := Peanlib.Compare.gcdGreatest a 0
  exact Peanlib.Compare.dvdEqual h.1 (h.2.2 a ⟨1,(Nat.mul_one a).symm⟩ ⟨0,(Nat.mul_zero a).symm⟩)

theorem lcmZeroLeft (b : Nat) : Nat.lcm 0 b=0 := by
  obtain ⟨k,e⟩ := (Peanlib.Compare.lcmLeast 0 b).1
  exact e.trans (Nat.zero_mul _)

theorem lcmZeroRight (a : Nat) : Nat.lcm a 0=0 := by
  obtain ⟨k,e⟩ := (Peanlib.Compare.lcmLeast a 0).2.1
  exact e.trans (Nat.zero_mul _)

theorem gcdNZ {a b : Nat} (ha : a≠0) : Nat.gcd a b≠0 := by
  intro e
  obtain ⟨k,hk⟩ := (Peanlib.Compare.gcdGreatest a b).1
  rw [e,Nat.zero_mul] at hk
  exact ha hk

theorem lcmNZ {a b : Nat} (ha : a≠0) (hb : b≠0) : Nat.lcm a b≠0 := by
  intro e
  obtain ⟨k,hk⟩ := (Peanlib.Compare.lcmLeast a b).2.2 (a*b) ⟨b,rfl⟩ ⟨a,Nat.mul_comm _ _⟩
  rw [e,Nat.zero_mul] at hk
  exact Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)) hk

abbrev MultCF {R : Type u} [MonoidWithZero R] (f : @ZeroHom Nat R ⟨0⟩ inferInstance) : Prop :=
  f.toFun 1=1 ∧ ∀ {m n : Nat}, Nat.gcd m n=1 → f.toFun (m*n)=f.toFun m*f.toFun n

theorem lcmGcdLaw (arith : MinMaxCF) {R : Type u} [CommMonoidWithZero R] {f : @ZeroHom Nat R ⟨0⟩ inferInstance}
    (hf : MultCF f) {x y : Nat} : f.toFun (Nat.lcm x y)*f.toFun (Nat.gcd x y)=f.toFun x*f.toFun y := by
  by_cases hx : x=0
  · subst x
    rw [gcdZeroLeft,lcmZeroLeft]
  by_cases hy : y=0
  · subst y
    rw [gcdZeroRight,lcmZeroRight, f.map_zero', mul_zero,zero_mul]
  let g := Nat.gcd x y
  let l := Nat.lcm x y
  let s := common x y
  let w := weight f.toFun
  have nd : s.Nodup := factorDedupNodup _
  have cv (n : Nat) (hn : n≠0) (sub : ∀ p∈(cleanPrimeFactorsList n).dedup,p∈s) : f.toFun n=foldCF (w n) s :=
    (exactArithFactor f hf hn).trans (factorToCommon f.toFun hf.1 n s nd sub)
  have cx := cv x hx (fun p h=>(commonSubset x y p).1 h)
  have cy := cv y hy (fun p h=>(commonSubset x y p).2.1 h)
  have cg := cv g (gcdNZ (b:=y) hx) (fun p h=>(commonSubset x y p).2.2.1 h)
  have cl := cv l (lcmNZ hx hy) (fun p h=>(commonSubset x y p).2.2.2 h)
  have pair (p : Nat) (hp : p∈s) : w l p*w g p=w x p*w y p := by
    have law := arith p x y (commonPrime x y p hp) hx hy
    cases Nat.le_total (SF x p) (SF y p) with
    | inl h =>
      have z := law.1 h
      change f.toFun (Nat.pow p (SF l p))*f.toFun (Nat.pow p (SF g p))=f.toFun (Nat.pow p (SF x p))*f.toFun (Nat.pow p (SF y p))
      rw [z.1,z.2]
      exact mul_comm _ _
    | inr h =>
      have z := law.2 h
      change f.toFun (Nat.pow p (SF l p))*f.toFun (Nat.pow p (SF g p))=f.toFun (Nat.pow p (SF x p))*f.toFun (Nat.pow p (SF y p))
      rw [z.1,z.2]
  change f.toFun l*f.toFun g=f.toFun x*f.toFun y
  rw [cl,cg,cx,cy,foldMul,foldMul]
  exact foldCongr _ _ s pair
theorem certSquarefreeExponent {n p : Nat} (hn : cleanSquarefree n) (hp : p∈cleanPrimeFactorsList n) : SF n p=1 := by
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
  exact bad (factorSquarefreeScalarOne app product base evenLaw advance terminal leastPrime occurs total unique n p hn (certPrimeMem hp) (factorMemberDvdValue app product member hp))

theorem exactSquarefreeFold {R : Type u} [CommMonoidWithZero R] {f : @ZeroHom Nat R ⟨0⟩ inferInstance}
    (h_mult : MultCF f) {l : Nat} (hl : cleanSquarefree l) :
    foldCF f.toFun (cleanPrimeFactorsList l).dedup=f.toFun l := by
  have h := exactArithFactor f h_mult (cleanSquarefreeNonzero hl)
  exact (foldCongr f.toFun (weight f.toFun l) _ (fun p hp=>by
    unfold weight
    rw [certSquarefreeExponent hl ((factorDedupMem _ _).mp hp)]
    exact congrArg f.toFun (Nat.one_mul p).symm)).trans h.symm

abbrev GCF (a b g : Nat) := Peanlib.Compare.nPair (Peanlib.Compare.nDvd g a) (Peanlib.Compare.nPair (Peanlib.Compare.nDvd g b) (∀ d, Peanlib.Compare.nDvd d a → Peanlib.Compare.nDvd d b → Peanlib.Compare.nDvd d g))
abbrev LCF (a b l : Nat) := Peanlib.Compare.nPair (Peanlib.Compare.nDvd a l) (Peanlib.Compare.nPair (Peanlib.Compare.nDvd b l) (∀ d, Peanlib.Compare.nDvd a d → Peanlib.Compare.nDvd b d → Peanlib.Compare.nDvd l d))
abbrev VCF := Peanlib.ValuationView.nVal
abbrev ValPairLaw := ∀ p a b g l e f q r : Nat,
  PrimePA p → a≠0 → b≠0 → GCF a b g → LCF a b l → VCF p a e → VCF p b f → VCF p g q → VCF p l r →
  NPair (NLe e f → NPair (q=e) (r=f)) (NLe f e → NPair (q=f) (r=e))

theorem certValPair : ValPairLaw := by
  intro p a b g l e f q r hp ha hb hg hl va vb vg vl reject
  exact Replay.exportedNegative (fun _ law => law p a b g l e f q r hp ha hb hg hl va vb vg vl reject)

theorem certPowerTotal : FactorPowerTotal := by
  intro a n reject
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
  exact total a n reject

theorem scalarVal (p n : Nat) (hp : factorPrime p) : SF n p = Peanlib.ValuationView.padicValNat p n := by
  have hp' : Peanlib.MathlibView.prime p := hp
  unfold SF Peanlib.FactorizationView.scalarFactor
  exact if_pos hp'

theorem certScalarMinMax : MinMaxCF := by
  intro p x y hp hx hy
  let g := Nat.gcd x y
  let l := Nat.lcm x y
  have valAt (n : Nat) : VCF p n (SF n p) := (Peanlib.ValuationView.nValIff certPowerTotal _ _ _).mpr (scalarVal p n hp)
  have vp := certValPair p x y g l (SF x p) (SF y p) (SF g p) (SF l p) (primePAFromValue p hp) hx hy
    ((Peanlib.Compare.nGcdIff _ _ _).mpr rfl) ((Peanlib.Compare.nLcmIff _ _ _).mpr rfl) (valAt x) (valAt y) (valAt g) (valAt l)
  constructor
  · intro h
    constructor
    · exact Decidable.byContradiction (fun no=>vp (fun left _=>left ((nLeIff _ _).mpr h) (fun eq _=>no eq)))
    · exact Decidable.byContradiction (fun no=>vp (fun left _=>left ((nLeIff _ _).mpr h) (fun _ eq=>no eq)))
  · intro h
    constructor
    · exact Decidable.byContradiction (fun no=>vp (fun _ right=>right ((nLeIff _ _).mpr h) (fun eq _=>no eq)))
    · exact Decidable.byContradiction (fun no=>vp (fun _ right=>right ((nLeIff _ _).mpr h) (fun _ eq=>no eq)))

theorem exactLcmGcd {R : Type u} [CommMonoidWithZero R] {f : @ZeroHom Nat R ⟨0⟩ inferInstance}
    (hf : MultCF f) {x y : Nat} : f.toFun (Nat.lcm x y)*f.toFun (Nat.gcd x y)=f.toFun x*f.toFun y :=
  lcmGcdLaw certScalarMinMax hf

theorem exactMapGcd {R : Type u} [CommGroupWithZero R] {f : @ZeroHom Nat R ⟨0⟩ inferInstance}
    (hf : MultCF f) {x y : Nat} (hf_lcm : f.toFun (Nat.lcm x y)≠0) :
    f.toFun (Nat.gcd x y)=f.toFun x*f.toFun y/f.toFun (Nat.lcm x y) := by
  rw [← exactLcmGcd hf, div_eq_mul_inv, mul_comm (f.toFun (Nat.lcm x y)) (f.toFun (Nat.gcd x y)), mul_assoc, mul_inv_cancel₀ hf_lcm, mul_one]

theorem exactMapLcm {R : Type u} [CommGroupWithZero R] {f : @ZeroHom Nat R ⟨0⟩ inferInstance}
    (hf : MultCF f) {x y : Nat} (hf_gcd : f.toFun (Nat.gcd x y)≠0) :
    f.toFun (Nat.lcm x y)=f.toFun x*f.toFun y/f.toFun (Nat.gcd x y) := by
  rw [← exactLcmGcd hf,div_eq_mul_inv,mul_assoc,mul_inv_cancel₀ hf_gcd,mul_one]

end Peanlib.ArithLcm
#print axioms Peanlib.ArithLcm.lcmGcdLaw

#print axioms Peanlib.ArithLcm.exactSquarefreeFold



#print axioms Peanlib.ArithLcm.certValPair
#print axioms Peanlib.ArithLcm.certScalarMinMax
#print axioms Peanlib.ArithLcm.exactLcmGcd
#print axioms Peanlib.ArithLcm.exactMapGcd
#print axioms Peanlib.ArithLcm.exactMapLcm
