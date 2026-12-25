namespace Peanlib.ScopeListSum

theorem primeRowsOrdValue (l : List Nat) (h : ∀ x∈l,factorPrime x) (a b : Nat)
    (tf : Table a b (l.length+1) (readNat l.reverse)) : PrimeRows a b l.length := by
  intro i x hi hx
  have il := (nLtIff _ _).mp hi
  have e := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
  exact primePAFromValue x (h x (Eq.mpr (congrArg (fun t=>t∈l) e) (readReverseMem l i il)))

theorem primeProductOccurrenceValue (app : AppendLaw) (occurs : PrimeDivisorOccurrenceLaw)
    (l : List Nat) (p : Nat) (hp : factorPrime p) (hdvd : p∣prodNat l)
    (hl : ∀ x∈l,factorPrime x) : p∈l := by
  let : Decidable (p∈l) := factorsMemDec p l
  apply Decidable.byContradiction
  intro bad
  let f := foldScan (fun x y=>y*x) l.reverse 1
  let g := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a b c d tf tg
  have e : f l.length=prodNat l := revScanEnd (fun x y=>y*x) l 1
  have dp : DvdGraphPA p (f l.length) := Eq.mpr (congrArg (DvdGraphPA p) e) (dvdGraphPA hdvd)
  apply occurs a b c d l.length p (f l.length) (primePAFromValue p hp) (firstCell tf) (lastCell tf) dp
    (productInputLaw a b c d l tf tg) (primeRowsOrdValue l hl c d tg)
  intro i reject
  apply reject
  intro live cell
  have il := (nLtIff _ _).mp live
  have e := cellUnique cell (tg i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
  exact bad (Eq.mpr (congrArg (fun x=>x∈l) e) (readReverseMem l i il))

theorem permSplitMember {l : List Nat} {p : Nat} (h:p∈l) :
    ∃ r : List Nat, l.Perm (p::r) ∧ ∀ x∈r,x∈l := by
  induction h with
  | head l => exact ⟨l,List.Perm.refl _,fun x hx=>List.Mem.tail _ hx⟩
  | tail y h ih =>
    obtain ⟨r,pr,sub⟩ := ih
    refine ⟨y::r,(List.Perm.cons y pr).trans (List.Perm.swap p y r),?_⟩
    intro x hx
    cases hx with
    | head => exact List.Mem.head _
    | tail _ hx => exact List.Mem.tail y (sub x hx)

abbrev ProductCancelLaw := ∀ p x y : Nat, NLt 0 p → p*x=p*y → x=y

theorem primeProductPermValue (app : AppendLaw) (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw)
    (l r : List Nat) (hl : ∀ x∈l,factorPrime x) (hr : ∀ x∈r,factorPrime x)
    (e : prodNat l=prodNat r) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact List.Perm.nil
    | cons x r =>
      have eq : x*prodNat r=1 := e.symm
      have u : factorUnit x := ⟨⟨x,prodNat r,eq,(Nat.mul_comm _ _).trans eq⟩,rfl⟩
      exact False.elim ((hr x (List.Mem.head _)).not_isUnit u)
  | cons x l ih =>
    have hp := hl x (List.Mem.head _)
    have d : x∣prodNat r := ⟨prodNat l,e.symm⟩
    have mem := primeProductOccurrenceValue app occurs r x hp d hr
    obtain ⟨s,perm,sub⟩ := permSplitMember mem
    have e' : x*prodNat l=x*prodNat s := e.trans (prodPermValue perm)
    have equal := cancel x _ _ ((nLtIff _ _).mpr (Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower x hp))) e'
    have tail := ih s (fun y hy=>hl y (List.Mem.tail x hy)) (fun y hy=>hr y (sub y hy)) equal
    exact (List.Perm.cons x tail).trans perm.symm

theorem prodPrimePos (l : List Nat) (h : ∀ x∈l,factorPrime x) : 0<prodNat l := by
  induction l with
  | nil => exact Nat.zero_lt_succ _
  | cons x l ih =>
    exact Nat.mul_pos (Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower x (h x (List.Mem.head _)))) (ih (fun y hy=>h y (List.Mem.tail x hy)))

theorem factorUniqueValue (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw)
    (n : Nat) (l : List Nat) (e : prodNat l=n) (h : ∀ p∈l,factorPrime p) : l.Perm (cleanPrimeFactorsList n) := by
  have hn : n≠0 := Nat.ne_of_gt (Eq.mp (congrArg (Nat.lt 0) e) (prodPrimePos l h))
  exact primeProductPermValue app occurs cancel l (cleanPrimeFactorsList n) h
    (fun p hp=>factorPrimeAtMember base evenLaw advance terminal leastPrime hp) (e.trans (cleanFactorsProductValue app product n hn).symm)

theorem prodAppendClean (l r : List Nat) : prodNat (l++r)=prodNat l*prodNat r := by
  induction l with
  | nil => exact (Nat.one_mul _).symm
  | cons x l ih => exact (congrArg (x*·) ih).trans (mulAssoc x _ _).symm

theorem memAppendCases {l r : List Nat} {x : Nat} (h : x∈l++r) : x∈l ∨ x∈r := by
  induction l with
  | nil => exact Or.inr h
  | cons a l ih =>
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h =>
      cases ih h with
      | inl h => exact Or.inl (List.Mem.tail a h)
      | inr h => exact Or.inr h

theorem factorPermMulValue (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw)
    (a b : Nat) (ha : a≠0) (hb : b≠0) : (cleanPrimeFactorsList (a*b)).Perm (cleanPrimeFactorsList a++cleanPrimeFactorsList b) := by
  have e : prodNat (cleanPrimeFactorsList a++cleanPrimeFactorsList b)=a*b :=
    (prodAppendClean _ _).trans (congrArg₂ Nat.mul (cleanFactorsProductValue app product a ha) (cleanFactorsProductValue app product b hb))
  have hp : ∀ x∈cleanPrimeFactorsList a++cleanPrimeFactorsList b,factorPrime x := by
    intro x hx
    cases memAppendCases hx with
    | inl h => exact factorPrimeAtMember base evenLaw advance terminal leastPrime h
    | inr h => exact factorPrimeAtMember base evenLaw advance terminal leastPrime h
  exact (factorUniqueValue app product base evenLaw advance terminal leastPrime occurs cancel (a*b) _ e hp).symm

theorem prodReplicateClean (n p : Nat) : prodNat (List.replicate n p)=Nat.pow p n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (p*·) ih).trans (Nat.mul_comm _ _)

theorem replicateMemValue {n p x : Nat} (h:x∈List.replicate n p) : x=p := by
  induction n with
  | zero => cases h
  | succ n ih =>
    cases h with
    | head => rfl
    | tail _ h => exact ih h

theorem listAllReplicate (l : List Nat) (p : Nat) (h : ∀ x∈l,x=p) : l=List.replicate l.length p := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg₂ List.cons (h x (List.Mem.head _)) (ih (fun y hy=>h y (List.Mem.tail x hy)))

theorem permMemValue {l r : List Nat} (h : l.Perm r) {x : Nat} (hx:x∈l) : x∈r := by
  induction h with
  | nil => cases hx
  | cons a h ih =>
    cases hx with
    | head => exact List.Mem.head _
    | tail _ hx => exact List.Mem.tail a (ih hx)
  | swap a b l =>
    cases hx with
    | head => exact List.Mem.tail a (List.Mem.head _)
    | tail _ hx =>
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hx => exact List.Mem.tail a (List.Mem.tail b hx)
  | trans h1 h2 ih1 ih2 => exact ih2 (ih1 hx)

theorem permLenValue {l r : List Nat} (h:l.Perm r) : l.length=r.length := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg Nat.succ ih
  | swap a b l => rfl
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem replicateLenClean (n p : Nat) : (List.replicate n p).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem factorPowValue (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw)
    (p : Nat) (hp : factorPrime p) (n : Nat) : cleanPrimeFactorsList (Nat.pow p n)=List.replicate n p := by
  have perm := factorUniqueValue app product base evenLaw advance terminal leastPrime occurs cancel (Nat.pow p n) (List.replicate n p)
    (prodReplicateClean n p) (fun x hx=>Eq.mpr (congrArg factorPrime (replicateMemValue hx)) hp)
  let l := cleanPrimeFactorsList (Nat.pow p n)
  have h : ∀ x∈l,x=p := fun x hx=>replicateMemValue (permMemValue perm.symm hx)
  have len : l.length=n := (permLenValue perm.symm).trans (replicateLenClean n p)
  exact (listAllReplicate l p h).trans (congrArg (fun k=>List.replicate k p) len)

theorem factorUniquePrimePowerValue (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw)
    (leastPrime : DvdLeastPrimeLaw) (n p : Nat) (hn : n≠0)
    (h : ∀ {d : Nat},factorPrime d → d∣n → d=p) : n=Nat.pow p (cleanPrimeFactorsList n).length := by
  let l := cleanPrimeFactorsList n
  have eq := listAllReplicate l p (fun x hx=>h (factorPrimeAtMember base evenLaw advance terminal leastPrime hx)
    (factorMemberDvdValue app product member hx))
  exact (cleanFactorsProductValue app product n hn).symm.trans ((congrArg prodNat eq).trans (prodReplicateClean l.length p))

def permCount (x : Nat) : List Nat → Nat
  | [] => 0
  | y::ys => if x=y then (permCount x ys)+1 else permCount x ys

theorem permCountZero (x : Nat) (l : List Nat) (h : x∉l) : permCount x l=0 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    have ne : x≠y := fun eq=>h (Eq.mpr (congrArg (fun t=>t∈y::ys) eq) (List.Mem.head _))
    exact (if_neg ne).trans (ih (fun hm=>h (List.Mem.tail y hm)))

theorem permCountPos {x : Nat} {l : List Nat} (h : x∈l) : 0<permCount x l := by
  induction h with
  | head ys =>
    change 0 < (if x=x then permCount x ys+1 else permCount x ys)
    exact Eq.mpr (congrArg (Nat.lt 0) (if_pos rfl)) (Nat.zero_lt_succ _)
  | tail y hm ih =>
    change 0 < (if x=y then permCount x _+1 else permCount x _)
    by_cases e : x=y
    · exact Eq.mpr (congrArg (Nat.lt 0) (if_pos e)) (Nat.zero_lt_succ _)
    · exact Eq.mpr (congrArg (Nat.lt 0) (if_neg e)) ih

theorem permCountPerm {l r : List Nat} (h : l.Perm r) (x : Nat) : permCount x l=permCount x r := by
  induction h with
  | nil => rfl
  | cons y h ih =>
    change (if x=y then permCount x _+1 else permCount x _)=(if x=y then permCount x _+1 else permCount x _)
    exact congrArg (fun n=>if x=y then n+1 else n) ih
  | swap a b l =>
    change (if x=b then (if x=a then permCount x l+1 else permCount x l)+1 else (if x=a then permCount x l+1 else permCount x l))=
      (if x=a then (if x=b then permCount x l+1 else permCount x l)+1 else (if x=b then permCount x l+1 else permCount x l))
    by_cases ea : x=a
    · by_cases eb : x=b
      · repeat first | rw [if_pos ea] | rw [if_pos eb]
      · repeat first | rw [if_pos ea] | rw [if_neg eb]
    · by_cases eb : x=b
      · repeat first | rw [if_neg ea] | rw [if_pos eb]
      · repeat first | rw [if_neg ea] | rw [if_neg eb]
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem permCountComplete (l r : List Nat) (h : ∀ x,permCount x l=permCount x r) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact List.Perm.nil
    | cons x r =>
      have hp := permCountPos (x:=x) (List.Mem.head r)
      exact False.elim (Nat.ne_of_gt hp (h x).symm)
  | cons x l ih =>
    have mem : x∈r := by
      let : Decidable (x∈r) := factorsMemDec x r
      apply Decidable.byContradiction
      intro hn
      exact Nat.ne_of_gt (permCountPos (List.Mem.head l)) ((h x).trans (permCountZero x r hn))
    obtain ⟨s,ps,hs⟩ := permSplitMember mem
    have tail : ∀ y,permCount y l=permCount y s := by
      intro y
      have e := (h y).trans (permCountPerm ps y)
      by_cases he : y=x
      · change (if y=x then permCount y l+1 else permCount y l)=(if y=x then permCount y s+1 else permCount y s) at e
        rw [if_pos he,if_pos he] at e
        exact Nat.succ.inj e
      · change (if y=x then permCount y l+1 else permCount y l)=(if y=x then permCount y s+1 else permCount y s) at e
        rw [if_neg he,if_neg he] at e
        exact e
    exact (List.Perm.cons x (ih s tail)).trans ps.symm

def restrictedCountDec (l r : List Nat) : (k : List Nat) → Decidable (∀ x∈k,permCount x l=permCount x r)
  | [] => isTrue (fun _ h=> nomatch h)
  | a::as => match Nat.decEq (permCount a l) (permCount a r), restrictedCountDec l r as with
    | isTrue ha,isTrue hs => isTrue (fun x hx=> by cases hx with
      | head => exact ha
      | tail _ hx => exact hs x hx)
    | isFalse na,_ => isFalse (fun h=>na (h a (List.Mem.head _)))
    | _,isFalse ns => isFalse (fun h=>ns (fun x hx=>h x (List.Mem.tail a hx)))

def cleanPermDec (l r : List Nat) : Decidable (l.Perm r) :=
  match restrictedCountDec l r l,restrictedCountDec l r r with
  | isTrue hl,isTrue hr => isTrue (permCountComplete l r (fun x=>by
      let : Decidable (x∈l) := factorsMemDec x l
      let : Decidable (x∈r) := factorsMemDec x r
      by_cases hxl:x∈l
      · exact hl x hxl
      · by_cases hxr:x∈r
        · exact hr x hxr
        · exact (permCountZero x l hxl).trans (permCountZero x r hxr).symm))
  | isFalse nl,_ => isFalse (fun h=>nl (fun x _=>permCountPerm h x))
  | _,isFalse nr => isFalse (fun h=>nr (fun x _=>permCountPerm h x))

end Peanlib.ScopeListSum
