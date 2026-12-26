import PrimeDivisorFold
namespace Peanlib.PrimePowerDivisorFold
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.SmoothCountExact Peanlib.PrimeDivisorFold
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
universe u

abbrev PowDvdPA (p d k:Nat) := ∀ x:Nat, PowerGraphPA p k x → DvdGraphPA d x
abbrev PowRepPA (p d j:Nat) := ∀ x:Nat, PowerGraphPA p j x → d=x
abbrev RepBoundPA (p d k:Nat) := NEx fun j => NPair (NLe j k) (PowRepPA p d j)
abbrev PowerDivisorLaw := ∀ p k d:Nat, PrimePA p → NPair (PowDvdPA p d k→RepBoundPA p d k) (RepBoundPA p d k→PowDvdPA p d k)
abbrev PowerMonoLaw := ∀ p j k x y:Nat, NLt 0 p→NLe j k→PowerGraphPA p j x→PowerGraphPA p k y→NLe x y
abbrev PowerStrictLaw := ∀ p j k x y:Nat, NLt 1 p→NLt j k→PowerGraphPA p j x→PowerGraphPA p k y→NLt x y
abbrev PowerPosLaw := ∀ p:Nat, NLt 0 p → ∀ k x:Nat, PowerGraphPA p k x→NLt 0 x

def boundExists (P:Nat→Prop) (dec:∀ x,Decidable (P x)) : (n:Nat) → Decidable (∃ x:Nat,x≤n ∧ P x)
  | 0 =>
    match dec 0 with
    | .isTrue h=>.isTrue ⟨0,Nat.le_refl 0,h⟩
    | .isFalse h=>.isFalse (fun ⟨x,hx,q⟩=>h (Nat.eq_zero_of_le_zero hx ▸ q))
  | n+1 =>
    match dec (n+1) with
    | .isTrue h=>.isTrue ⟨n+1,Nat.le_refl _,h⟩
    | .isFalse h=>
      match boundExists P dec n with
      | .isTrue h=>.isTrue (by obtain ⟨x,l,q⟩:=h; exact ⟨x,Nat.le.step l,q⟩)
      | .isFalse g=>.isFalse (fun ⟨x,l,q⟩=>by
          by_cases e:x=n+1
          · exact h (e ▸ q)
          · exact g ⟨x,Nat.le_of_lt_succ (Nat.lt_of_le_of_ne l e),q⟩)

theorem powDivIff (app:AppendLaw) (law:PowerDivisorLaw) {p k d:Nat} (hp:factorPrime p) :
    d∣Nat.pow p k ↔ ∃ j:Nat,j≤k ∧ d=Nat.pow p j := by
  have pr := primePAFromValue p hp
  have cert := law p k d pr
  constructor
  · intro hd
    let _ : Decidable (∃ j:Nat,j≤k ∧ d=Nat.pow p j) :=
      boundExists (fun j=>d=Nat.pow p j) (fun j=>Nat.decEq _ _) k
    apply Decidable.byContradiction
    intro no
    have source:PowDvdPA p d k:=fun x hx=>
      Eq.mpr (congrArg (DvdGraphPA d) (powerGraphValue p k x hx)) ((nDvdIff _ _).mpr hd)
    apply cert
    intro forward _
    apply forward source
    intro j hj; apply hj
    intro le rep
    exact no ⟨j,(nLeIff _ _).mp le,rep _ (powGraphPA app p j)⟩
  · intro h
    obtain ⟨j,le,e⟩:=h
    have rep : RepBoundPA p d k := fun no=>no j
      (fun deny=>deny ((nLeIff _ _).mpr le) (fun x hx=>e.trans (powerGraphValue p j x hx).symm))
    apply (nDvdIff _ _).mp
    intro no
    exact cert (fun _ back=>back rep (Nat.pow p k) (powGraphPA app p k) no)

theorem primePos (low:PrimeLowerLaw) {p:Nat} (hp:factorPrime p) : 0<p :=
  Nat.lt_trans (Nat.zero_lt_succ 0) ((nLtIff _ _).mp (low p (primePAFromValue p hp)))
theorem powPos (app:AppendLaw) (low:PrimeLowerLaw) (pos:PowerPosLaw) {p:Nat} (hp:factorPrime p) (k:Nat) :
    0<Nat.pow p k :=
  (nLtIff _ _).mp (pos p ((nLtIff _ _).mpr (primePos low hp)) _ _ (powGraphPA app p k))
theorem powMono (app:AppendLaw) (low:PrimeLowerLaw) (mono:PowerMonoLaw) {p:Nat} (hp:factorPrime p)
    {j k:Nat} (h:j≤k) : Nat.pow p j≤Nat.pow p k :=
  (nLeIff _ _).mp (mono _ _ _ _ _ ((nLtIff _ _).mpr (primePos low hp)) ((nLeIff _ _).mpr h)
    (powGraphPA app p j) (powGraphPA app p k))
theorem powStrict (app:AppendLaw) (low:PrimeLowerLaw) (strict:PowerStrictLaw) {p:Nat} (hp:factorPrime p)
    {j k:Nat} (h:j<k) : Nat.pow p j<Nat.pow p k :=
  (nLtIff _ _).mp (strict _ _ _ _ _ (low p (primePAFromValue p hp)) ((nLtIff _ _).mpr h)
    (powGraphPA app p j) (powGraphPA app p k))

theorem fullPowMem (app:AppendLaw) (low:PrimeLowerLaw) (dvd:PowerDivisorLaw) (mono:PowerMonoLaw) (pos:PowerPosLaw)
    {p:Nat} (hp:factorPrime p) (k d:Nat) :
    d∈divList (Nat.pow p k) ↔ ∃ j:Nat,j<k+1 ∧ d=Nat.pow p j := by
  constructor
  · intro h
    obtain ⟨_,_,hd⟩:=(divMem _ _).mp h
    obtain ⟨j,jk,e⟩:=(powDivIff app dvd hp).mp hd
    exact ⟨j,Nat.lt_succ_of_le jk,e⟩
  · intro h
    obtain ⟨j,jk,e⟩:=h
    have ij:=Nat.le_of_lt_succ jk
    apply (divMem _ _).mpr
    exact ⟨Eq.mpr (congrArg (1≤·) e) (powPos app low pos hp j),
      Eq.mpr (congrArg (·≤Nat.pow p k) e) (powMono app low mono hp ij),
      (powDivIff app dvd hp).mpr ⟨j,ij,e⟩⟩

theorem properPowMem (app:AppendLaw) (low:PrimeLowerLaw) (dvd:PowerDivisorLaw) (strict:PowerStrictLaw) (pos:PowerPosLaw)
    {p:Nat} (hp:factorPrime p) (k d:Nat) :
    d∈propList (Nat.pow p k) ↔ ∃ j:Nat,j<k ∧ d=Nat.pow p j := by
  have nk:=powPos app low pos hp k
  constructor
  · intro h
    obtain ⟨_,dp,hd⟩:=(properMem _ _ nk).mp h
    obtain ⟨j,jk,e⟩:=(powDivIff app dvd hp).mp hd
    have ne:j≠k:=fun eq=>
      Nat.not_lt_of_ge (Nat.le_of_eq (e.trans (congrArg (Nat.pow p) eq)).symm) dp
    exact ⟨j,Nat.lt_of_le_of_ne jk ne,e⟩
  · intro h
    obtain ⟨j,jk,e⟩:=h
    apply (properMem _ _ nk).mpr
    exact ⟨Eq.mpr (congrArg (1≤·) e) (powPos app low pos hp j),
      Eq.mpr (congrArg (·<Nat.pow p k) e) (powStrict app low strict hp jk),
      (powDivIff app dvd hp).mpr ⟨j,Nat.le_of_lt jk,e⟩⟩

theorem mapMemIff (f:Nat→Nat) (l:List Nat) (d:Nat) :
    d∈l.map f ↔ ∃ j:Nat,j∈l ∧ d=f j := by
  induction l with
  | nil=>
    constructor
    · intro h; cases h
    · intro h; obtain ⟨j,h,_⟩:=h; cases h
  | cons a l ih=>
    constructor
    · intro h
      cases h with
      | head=>exact ⟨a,.head _,rfl⟩
      | tail _ h=>
        obtain ⟨j,h,e⟩:=ih.mp h
        exact ⟨j,.tail _ h,e⟩
    · intro h
      obtain ⟨j,h,e⟩:=h
      cases h with
      | head=>exact e.symm ▸ List.Mem.head _
      | tail _ h=>exact .tail _ (ih.mpr ⟨j,h,e⟩)

theorem powRangeMem (p k d:Nat) : d∈(List.range k).map (Nat.pow p) ↔ ∃ j:Nat,j<k ∧ d=Nat.pow p j := by
  constructor
  · intro h; obtain ⟨j,hm,e⟩:=(mapMemIff _ _ _).mp h
    exact ⟨j,(cleanRangeMem _ _).mp hm,e⟩
  · intro h; obtain ⟨j,hm,e⟩:=h
    exact (mapMemIff _ _ _).mpr ⟨j,(cleanRangeMem _ _).mpr hm,e⟩

theorem powOrdered (app:AppendLaw) (low:PrimeLowerLaw) (strict:PowerStrictLaw) {p:Nat} (hp:factorPrime p)
    (l:List Nat) (h:List.Pairwise (·<·) l) : List.Pairwise (·<·) (l.map (Nat.pow p)) := by
  induction l with
  | nil=>exact .nil
  | cons a l ih=>
    cases h with
    | cons rel tail=>
      apply List.Pairwise.cons
      · intro d h
        obtain ⟨j,h,e⟩:=(mapMemIff _ _ _).mp h
        exact Eq.mpr (congrArg (Nat.pow p a<·) e) (powStrict app low strict hp (rel j h))
      · exact ih tail

theorem fullPowList (app:AppendLaw) (low:PrimeLowerLaw) (dvd:PowerDivisorLaw) (mono:PowerMonoLaw)
    (strict:PowerStrictLaw) (pos:PowerPosLaw) {p:Nat} (hp:factorPrime p) (k:Nat) :
    divList (Nat.pow p k)=(List.range (k+1)).map (Nat.pow p) := by
  apply orderedSame _ _ (divOrdered _)
  · exact powOrdered app low strict hp _ (Eq.mpr (congrArg (List.Pairwise (·<·)) (cleanRangeRange' (k+1))) (rangeOrdered _ _))
  · intro d
    exact (fullPowMem app low dvd mono pos hp k d).trans (powRangeMem p (k+1) d).symm

theorem properPowList (app:AppendLaw) (low:PrimeLowerLaw) (dvd:PowerDivisorLaw)
    (strict:PowerStrictLaw) (pos:PowerPosLaw) {p:Nat} (hp:factorPrime p) (k:Nat) :
    propList (Nat.pow p k)=(List.range k).map (Nat.pow p) := by
  apply orderedSame _ _ (properOrdered _)
  · exact powOrdered app low strict hp _ (Eq.mpr (congrArg (List.Pairwise (·<·)) (cleanRangeRange' k)) (rangeOrdered _ _))
  · intro d
    exact (properPowMem app low dvd strict pos hp k d).trans (powRangeMem p k d).symm

theorem mapCompose {α:Type u} (f:Nat→α) (g:Nat→Nat) (l:List Nat) : (l.map g).map f=l.map (fun i=>f (g i)) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons (f (g a))) ih

theorem properPowProduct (app:AppendLaw) (low:PrimeLowerLaw) (dvd:PowerDivisorLaw) (strict:PowerStrictLaw) (pos:PowerPosLaw)
    {α:Type u} [CommMonoid α] {k p:Nat} {f:Nat→α} (hp:factorPrime p) :
    foldP f (propList (Nat.pow p k))=foldP (fun x=>f (Nat.pow p x)) (List.range k) :=
  (congrArg (foldP f) (properPowList app low dvd strict pos hp k)).trans
    (congrArg (fun l:List α=>l.prod) (mapCompose f (Nat.pow p) (List.range k)))

theorem fullPowProduct (app:AppendLaw) (low:PrimeLowerLaw) (dvd:PowerDivisorLaw) (mono:PowerMonoLaw) (strict:PowerStrictLaw) (pos:PowerPosLaw)
    {α:Type u} [CommMonoid α] {k p:Nat} {f:Nat→α} (hp:factorPrime p) :
    foldP f (divList (Nat.pow p k))=foldP (fun x=>f (Nat.pow p x)) (List.range (k+1)) :=
  (congrArg (foldP f) (fullPowList app low dvd mono strict pos hp k)).trans
    (congrArg (fun l:List α=>l.prod) (mapCompose f (Nat.pow p) (List.range (k+1))))

theorem properPowSum (app:AppendLaw) (low:PrimeLowerLaw) (dvd:PowerDivisorLaw) (strict:PowerStrictLaw) (pos:PowerPosLaw)
    {α:Type u} [AddCommMonoid α] {k p:Nat} {f:Nat→α} (hp:factorPrime p) :
    foldS f (propList (Nat.pow p k))=foldS (fun x=>f (Nat.pow p x)) (List.range k) :=
  (congrArg (foldS f) (properPowList app low dvd strict pos hp k)).trans
    (congrArg (fun l:List α=>l.sum) (mapCompose f (Nat.pow p) (List.range k)))

theorem fullPowSum (app:AppendLaw) (low:PrimeLowerLaw) (dvd:PowerDivisorLaw) (mono:PowerMonoLaw) (strict:PowerStrictLaw) (pos:PowerPosLaw)
    {α:Type u} [AddCommMonoid α] {k p:Nat} {f:Nat→α} (hp:factorPrime p) :
    foldS f (divList (Nat.pow p k))=foldS (fun x=>f (Nat.pow p x)) (List.range (k+1)) :=
  (congrArg (foldS f) (fullPowList app low dvd mono strict pos hp k)).trans
    (congrArg (fun l:List α=>l.sum) (mapCompose f (Nat.pow p) (List.range (k+1))))
end Peanlib.PrimePowerDivisorFold
#print axioms Peanlib.PrimePowerDivisorFold.properPowProduct
#print axioms Peanlib.PrimePowerDivisorFold.fullPowProduct
#print axioms Peanlib.PrimePowerDivisorFold.properPowSum
#print axioms Peanlib.PrimePowerDivisorFold.fullPowSum
