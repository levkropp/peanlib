namespace Peanlib.ScopeListSum
abbrev DivCoprimePA (m n : Nat) := ∀ d, DvdGraphPA d m → DvdGraphPA d n → d=1
abbrev DivGcdPA (m n g : Nat) := NPair (DvdGraphPA g m) (NPair (DvdGraphPA g n) (∀ d,DvdGraphPA d m→DvdGraphPA d n→DvdGraphPA d g))
abbrev DivGcdProductLaw := ∀ d m n : Nat,DivCoprimePA m n → NPair ((∀ x y,DivGcdPA d m x→DivGcdPA d n y→x*y=d)→DvdGraphPA d (m*n)) (DvdGraphPA d (m*n)→∀ x y,DivGcdPA d m x→DivGcdPA d n y→x*y=d)
abbrev DivGcdRecoverLaw := ∀ b a m : Nat,DivCoprimePA b m→DvdGraphPA a m→∀ g,DivGcdPA (b*a) m g→g=a
abbrev DivCoprimeRightLaw := ∀ m b n : Nat,DvdGraphPA b n→DivCoprimePA m n→DivCoprimePA m b
abbrev DivCoprimeLeftLaw := ∀ a m n : Nat,DvdGraphPA a m→DivCoprimePA m n→DivCoprimePA a n
abbrev DivCoprimeSymmLaw := ∀ m n : Nat,DivCoprimePA m n→DivCoprimePA n m
abbrev DivGcdDvdRight := ∀ a b g : Nat, DivGcdPA a b g→DvdGraphPA g b
abbrev DivPowerMulBase := ∀ a b n x y : Nat,PowerGraphPA a n x→PowerGraphPA b n y→PowerGraphPA (a*b) n (x*y)

theorem gcdGraphDivisor (m n : Nat) : DivGcdPA m n (Nat.gcd m n) := (Peanlib.Compare.nGcdIff m n _).mpr rfl

theorem gcdProductValue (law : DivGcdProductLaw) (m n d : Nat) (cp : DivCoprimePA m n) (hd:d∣m*n) : Nat.gcd d m*Nat.gcd d n=d := by
  apply Decidable.byContradiction; intro bad
  exact law d m n cp (fun _ back=>bad (back (divisorDvdGraph hd) _ _ (gcdGraphDivisor _ _) (gcdGraphDivisor _ _)))

theorem divisorProductRecover (recover : DivGcdRecoverLaw) (left : DivCoprimeLeftLaw) (symm : DivCoprimeSymmLaw)
    (m n a b : Nat) (cp : DivCoprimePA m n) (ha:a∣m) (hb:b∣n) : Nat.gcd (a*b) m=a ∧ Nat.gcd (a*b) n=b := by
  have c := recover b a m (left b n m (divisorDvdGraph hb) (symm m n cp)) (divisorDvdGraph ha) _ (gcdGraphDivisor (b*a) m)
  exact ⟨(congrArg (fun t=>Nat.gcd t m) (Nat.mul_comm a b)).trans c, recover a b n (left a m n (divisorDvdGraph ha) cp) (divisorDvdGraph hb) _ (gcdGraphDivisor _ _)⟩

def divisorGrid (l r : List Nat) : List Nat := match l with
  | [] => []
  | a::l => (r.map (a*·)) ++ divisorGrid l r

theorem gridMem (l r : List Nat) (d : Nat) : d∈divisorGrid l r ↔ ∃ a,a∈l ∧ ∃ b,b∈r ∧ d=a*b := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · intro ⟨a,ha,_⟩; cases ha
  | cons a l ih =>
    constructor
    · intro h
      cases memAppend _ _ h with
      | inl h =>
        obtain ⟨b,hb,e⟩ := sigmaMapOrigin (a*·) r h
        exact ⟨a,List.Mem.head _,b,hb,e⟩
      | inr h =>
        obtain ⟨x,hx,b,hb,e⟩ := ih.mp h
        exact ⟨x,List.Mem.tail _ hx,b,hb,e⟩
    · intro ⟨x,hx,b,hb,e⟩
      cases hx with
      | head =>
        rw [e]; exact gridAppendLeft _ _ (sigmaMapMember (a*·) hb)
      | tail _ hx => exact gridAppendRight _ _ (ih.mpr ⟨x,hx,b,hb,e⟩)
where
  gridAppendLeft (l r : List Nat) {x:Nat} (h:x∈l) : x∈l++r := by
    induction h with
    | head => exact List.Mem.head _
    | tail y h ih => exact List.Mem.tail y ih
  gridAppendRight (l r : List Nat) {x:Nat} (h:x∈r) : x∈l++r := by
    induction l with
    | nil => exact h
    | cons a l ih => exact List.Mem.tail a ih

theorem gridSumAppend (l r : List Nat) : sumNat (l++r)=sumNat l+sumNat r := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (congrArg (a+·) ih).trans (Nat.add_assoc _ _ _).symm

theorem gridFoldScale (k : Nat) (l : List Nat) : sumNat (l.map (k*·))=k*sumNat l := by
  induction l with
  | nil => exact (Nat.mul_zero _).symm
  | cons a l ih => exact (congrArg (k*a+·) ih).trans (Nat.mul_add _ _ _).symm

theorem gridPowMul (app : AppendLaw) (law : DivPowerMulBase) (k a b : Nat) : Nat.pow (a*b) k=Nat.pow a k*Nat.pow b k :=
  (powerGraphValue _ _ _ (law a b k _ _ (powGraphPA app a k) (powGraphPA app b k))).symm

theorem gridPowRow (app : AppendLaw) (law : DivPowerMulBase) (k a : Nat) (r : List Nat) :
    sumNat ((r.map (a*·)).map (fun d=>Nat.pow d k))=Nat.pow a k*sumNat (r.map (fun d=>Nat.pow d k)) := by
  induction r with
  | nil => exact (Nat.mul_zero _).symm
  | cons b r ih =>
    change Nat.pow (a*b) k+sumNat ((r.map (a*·)).map (fun d=>Nat.pow d k))=Nat.pow a k*(Nat.pow b k+sumNat (r.map (fun d=>Nat.pow d k)))
    rw [gridPowMul app law k a b,ih,Nat.mul_add]

theorem gridPowSum (app : AppendLaw) (law : DivPowerMulBase) (k : Nat) (l r : List Nat) :
    sumNat ((divisorGrid l r).map (fun d=>Nat.pow d k))=sumNat (l.map (fun d=>Nat.pow d k))*sumNat (r.map (fun d=>Nat.pow d k)) := by
  induction l with
  | nil => exact (Nat.zero_mul _).symm
  | cons a l ih =>
    change sumNat (((r.map (a*·))++divisorGrid l r).map (fun d=>Nat.pow d k))=(Nat.pow a k+sumNat (l.map (fun d=>Nat.pow d k)))*sumNat (r.map (fun d=>Nat.pow d k))
    rw [mapAppend,gridSumAppend,gridPowRow app law k a r,ih]
    rw [Nat.mul_comm (Nat.pow a k), Nat.mul_comm (sumNat (l.map (fun d=>Nat.pow d k))), ← Nat.mul_add, Nat.mul_comm]
theorem gridMapNodup (f : Nat→Nat) (l : List Nat) (nd : l.Nodup)
    (inj : ∀ a∈l,∀ b∈l,f a=f b→a=b) : (l.map f).Nodup := by
  induction nd with
  | nil => exact List.Pairwise.nil
  | @cons a l ne nd ih =>
    apply List.Pairwise.cons
    · intro d hd he
      obtain ⟨b,hb,e⟩ := sigmaMapOrigin f l hd
      exact ne b hb (inj a (List.Mem.head _) b (List.Mem.tail _ hb) (he.trans e))
    · exact ih (fun a ha b hb e=>inj a (List.Mem.tail _ ha) b (List.Mem.tail _ hb) e)

theorem gridAppendNodup (l r : List Nat) (nd : l.Nodup) (nr : r.Nodup)
    (disj : ∀ a∈l,∀ b∈r,a≠b) : (l++r).Nodup := by
  induction nd with
  | nil => exact nr
  | @cons a l ne nd ih =>
    apply List.Pairwise.cons
    · intro d hd
      cases memAppend _ _ hd with
      | inl h => exact ne d h
      | inr h => exact disj a (List.Mem.head _) d h
    · exact ih (fun a ha b hb=>disj a (List.Mem.tail _ ha) b hb)

theorem gridInjectiveNodup (l r : List Nat) (nl : l.Nodup) (nr : r.Nodup)
    (inj : ∀ a∈l,∀ a'∈l,∀ b∈r,∀ b'∈r,a*b=a'*b'→a=a'∧b=b') : (divisorGrid l r).Nodup := by
  induction nl with
  | nil => exact List.Pairwise.nil
  | @cons a l ne nd ih =>
    apply gridAppendNodup
    · exact gridMapNodup (a*·) r nr (fun b hb b' hb' e=>(inj a (List.Mem.head _) a (List.Mem.head _) b hb b' hb' e).2)
    · exact ih (fun a ha a' ha' b hb b' hb' e=>inj a (List.Mem.tail _ ha) a' (List.Mem.tail _ ha') b hb b' hb' e)
    · intro d hd e he eq
      obtain ⟨b,hb,h⟩ := sigmaMapOrigin (a*·) r hd
      obtain ⟨a',ha',b',hb',h'⟩ := (gridMem l r e).mp he
      exact ne a' ha' (inj a (List.Mem.head _) a' (List.Mem.tail _ ha') b hb b' hb' (h.symm.trans (eq.trans h'))).1

theorem gridDvdProduct {a b m n : Nat} (ha:a∣m) (hb:b∣n) : a*b∣m*n := by
  obtain ⟨x,ex⟩ := ha
  obtain ⟨y,ey⟩ := hb
  refine ⟨x*y,?_⟩
  rw [ex,ey,mulAssoc,← mulAssoc x b y,Nat.mul_comm x b,mulAssoc b x y,← mulAssoc]

theorem gridDivisorMem (bounds : DivScalarBoundsLaw) (active : DivScalarActiveLaw) (prod : DivGcdProductLaw)
    (gcdDvd : DivGcdDvdRight) (m n : Nat) (hm:m≠0) (hn:n≠0) (cp : DivCoprimePA m n) (d : Nat) :
    d∈divisorNatList (m*n) ↔ d∈divisorGrid (divisorNatList m) (divisorNatList n) := by
  constructor
  · intro hd
    have ed := gcdProductValue prod m n d cp (divScalarForward active _ _ hd).1
    exact (gridMem _ _ d).mpr ⟨Nat.gcd d m, divScalarBackward bounds m _ (divisorDvdValue (gcdDvd _ _ _ (gcdGraphDivisor _ _))) hm,
      Nat.gcd d n, divScalarBackward bounds n _ (divisorDvdValue (gcdDvd _ _ _ (gcdGraphDivisor _ _))) hn,ed.symm⟩
  · intro hd
    obtain ⟨a,ha,b,hb,e⟩ := (gridMem _ _ d).mp hd
    rw [e]
    have mn : m*n≠0 := Nat.ne_of_gt (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn))
    exact divScalarBackward bounds _ _ (gridDvdProduct (divScalarForward active _ _ ha).1 (divScalarForward active _ _ hb).1) mn

theorem gridDivisorNodup (n : Nat) : (divisorNatList n).Nodup := by
  change (divNatFilter n (List.range' 1 n)).Nodup
  exact (divNatFilterPairwise n _ (divisorRangeStrict (fun _ _ h=>h) 1 n)).imp (fun e=>Nat.ne_of_lt e)

theorem gridDivisorPerm (bounds : DivScalarBoundsLaw) (active : DivScalarActiveLaw) (prod : DivGcdProductLaw)
    (recover : DivGcdRecoverLaw) (left : DivCoprimeLeftLaw) (symm : DivCoprimeSymmLaw) (gcdDvd : DivGcdDvdRight)
    (m n : Nat) (hm:m≠0) (hn:n≠0) (cp : DivCoprimePA m n) :
    (divisorNatList (m*n)).Perm (divisorGrid (divisorNatList m) (divisorNatList n)) := by
  have nd := gridDivisorNodup (m*n)
  have ng := gridInjectiveNodup _ _ (gridDivisorNodup m) (gridDivisorNodup n) (by
    intro a ha a' ha' b hb b' hb' e
    have h := divisorProductRecover recover left symm m n a b cp (divScalarForward active _ _ ha).1 (divScalarForward active _ _ hb).1
    have h' := divisorProductRecover recover left symm m n a' b' cp (divScalarForward active _ _ ha').1 (divScalarForward active _ _ hb').1
    exact ⟨h.1.symm.trans ((congrArg (fun x=>Nat.gcd x m) e).trans h'.1),h.2.symm.trans ((congrArg (fun x=>Nat.gcd x n) e).trans h'.2)⟩)
  apply permCountComplete
  intro x
  let : Decidable (x∈divisorNatList (m*n)) := factorsMemDec _ _
  by_cases h:x∈divisorNatList (m*n)
  · have hp := permCountPos h
    have hq := permCountPos ((gridDivisorMem bounds active prod gcdDvd m n hm hn cp x).mp h)
    exact (Nat.le_antisymm (cleanNodupCounts _ nd x) hp).trans (Nat.le_antisymm (cleanNodupCounts _ ng x) hq).symm
  · exact (permCountZero _ _ h).trans (permCountZero _ _ (fun h'=>h ((gridDivisorMem bounds active prod gcdDvd m n hm hn cp x).mpr h'))).symm

theorem gridPermPowSum (k : Nat) {l r : List Nat} (h:l.Perm r) : sumNat (l.map (fun x=>Nat.pow x k))=sumNat (r.map (fun x=>Nat.pow x k)) := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg (Nat.pow a k+·) ih
  | swap a b l =>
    change Nat.pow b k+(Nat.pow a k+sumNat (l.map (fun x=>Nat.pow x k)))=Nat.pow a k+(Nat.pow b k+sumNat (l.map (fun x=>Nat.pow x k)))
    rw [← Nat.add_assoc,Nat.add_comm (Nat.pow b k) (Nat.pow a k),Nat.add_assoc]
  | trans h g ih jh => exact ih.trans jh

theorem divisorSigmaMulValue (app : AppendLaw) (bounds : DivScalarBoundsLaw) (active : DivScalarActiveLaw) (prod : DivGcdProductLaw)
    (recover : DivGcdRecoverLaw) (left : DivCoprimeLeftLaw) (symm : DivCoprimeSymmLaw) (gcdDvd : DivGcdDvdRight)
    (power : DivPowerMulBase) (k m n : Nat) (cp:Nat.Coprime m n) : divisorSigma k (m*n)=divisorSigma k m*divisorSigma k n := by
  by_cases hm:m=0
  · subst m; rw [Nat.zero_mul]; exact (Nat.zero_mul _).symm
  by_cases hn:n=0
  · subst n; rw [Nat.mul_zero]; exact (Nat.mul_zero _).symm
  have perm := gridDivisorPerm bounds active prod recover left symm gcdDvd m n hm hn ((Peanlib.Compare.nCoprimeIff m n).mpr cp)
  exact (gridPermPowSum k perm).trans (gridPowSum app power k _ _)

end Peanlib.ScopeListSum
