namespace Peanlib.ScopeListSum

abbrev DvdGraphPA (m n : Nat) := NEx fun q=>m*q=n
abbrev DivScalarBoundsLaw := ∀ n d : Nat,n≠0→DvdGraphPA d n→NPair (NLt 0 d) (NLe d n)
abbrev DivScalarActiveLaw := ∀ n d : Nat,NLt 0 d→NLe d n→n≠0
abbrev ProperQuotLaw := ∀ n d q : Nat,DvdGraphPA d n→NLt d n→QGraphPA n d q→NLt 1 q
abbrev ProperProdLaw := ∀ n d q : Nat,n≠0→d*q=n→NLt 1 q→NLt d n
abbrev DivSubsetProperLaw := ∀ n m d : Nat,n≠0→DvdGraphPA m n→m≠n→DvdGraphPA d m→
  NPair (DvdGraphPA d n) (NLt d n)
abbrev ProperOneLtLaw := ∀ n d : Nat,NLt 0 d→NLt d n→NLt 1 n
abbrev DivTransLaw := ∀ a b c : Nat,DvdGraphPA a b→DvdGraphPA b c→DvdGraphPA a c
abbrev OneDvdLaw := ∀ n : Nat,DvdGraphPA 1 n
abbrev SelfDvdLaw := ∀ n : Nat,DvdGraphPA n n
abbrev LtIrreflLaw := ∀ n : Nat,NLt n n→False

theorem divisorDvdGraph {d n : Nat} (h : d∣n) : DvdGraphPA d n := by
  intro no
  obtain ⟨q,e⟩ := h
  exact no q e.symm

theorem divisorDvdValue {d n : Nat} (h : DvdGraphPA d n) : d∣n := by
  let : Decidable (d∣n) := cleanDvdDec d n
  apply Decidable.byContradiction
  intro bad
  apply h
  intro q e
  exact bad ⟨q,e.symm⟩

theorem divisorQuotGraph (n m : Nat) : QGraphPA n m (n/m) := by
  intro reject
  apply reject
  · intro e; cases e; change Nat.div n 0 = 0; unfold Nat.div; rw [dif_neg (Nat.lt_irrefl 0)]
  · intro hp none
    have p := (nLtIff _ _).mp hp
    apply none (n%m)
    intro fail
    exact fail ((nLtIff _ _).mpr (Nat.mod_lt n p)) (splitNat p n)

def divNatFilter (n : Nat) (l : List Nat) : List Nat :=
  l.filter (fun d=>@decide (d∣n) (cleanDvdDec d n))

theorem divNatFilterStep (n a : Nat) (l : List Nat) :
    divNatFilter n (a::l)=(match @decide (a∣n) (cleanDvdDec a n) with
      | false => divNatFilter n l
      | true => a::divNatFilter n l) := by
  let : Decidable (a∣n) := cleanDvdDec a n
  by_cases h:a∣n
  · have e : @decide (a∣n) (cleanDvdDec a n)=true := decide_eq_true h
    calc
      divNatFilter n (a::l)=a::divNatFilter n l := List.filter_cons_of_pos e
      _ = _ := by rw [e]
  · have e : @decide (a∣n) (cleanDvdDec a n)=false := decide_eq_false h
    calc
      divNatFilter n (a::l)=divNatFilter n l := List.filter_cons_of_neg (fun ht=>Bool.noConfusion (e.symm.trans ht))
      _ = _ := by rw [e]

theorem divNatFilterMem (n : Nat) (l : List Nat) (d : Nat) :
    d∈divNatFilter n l ↔ d∈l ∧ d∣n := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | cons a l ih =>
    rw [divNatFilterStep]
    let : Decidable (a∣n) := cleanDvdDec a n
    by_cases ha : a∣n
    · rw [show @decide (a∣n) (cleanDvdDec a n)=true from decide_eq_true ha]
      constructor
      · intro h
        cases h with
        | head => exact ⟨List.Mem.head _,ha⟩
        | tail _ h =>
          have m := ih.mp h
          exact ⟨List.Mem.tail a m.1,m.2⟩
      · intro h
        have hd := h.2
        cases h.1 with
        | head => exact List.Mem.head _
        | tail _ h => exact List.Mem.tail a (ih.mpr ⟨h,hd⟩)
    · rw [show @decide (a∣n) (cleanDvdDec a n)=false from decide_eq_false ha]
      constructor
      · intro h
        have m := ih.mp h
        exact ⟨List.Mem.tail a m.1,m.2⟩
      · intro h
        have hd := h.2
        cases h.1 with
        | head => exact False.elim (ha hd)
        | tail _ h => exact ih.mpr ⟨h,hd⟩

theorem divNatPosBound {n d : Nat} (h:d∈divisorNatList n) : 0<d ∧ d≤n ∧ d∣n := by
  change d∈divNatFilter n (List.range' 1 n) at h
  have m := (divNatFilterMem n (List.range' 1 n) d).mp h
  have r := (divisorRangeMem 1 n d).mp m.1
  exact ⟨r.1,Nat.le_of_lt_succ (Eq.mp (congrArg (Nat.lt d) (Nat.add_comm 1 n)) r.2),m.2⟩

theorem properNatPosBound {n d : Nat} (h:d∈properDivisorNatList n) : 0<d ∧ d<n ∧ d∣n := by
  cases n with
  | zero => cases h
  | succ n =>
    change d∈divNatFilter n.succ (List.range' 1 n) at h
    have m := (divNatFilterMem n.succ (List.range' 1 n) d).mp h
    have r := (divisorRangeMem 1 n d).mp m.1
    exact ⟨r.1,Eq.mp (congrArg (Nat.lt d) (Nat.add_comm 1 n)) r.2,m.2⟩

theorem divScalarBoundsValue (law : DivScalarBoundsLaw) (n d : Nat) (hn:n≠0) (hd:d∣n) : 0<d ∧ d≤n := by
  constructor
  · apply Decidable.byContradiction
    intro bad
    apply law n d hn (divisorDvdGraph hd)
    intro h1 h2
    exact bad ((nLtIff _ _).mp h1)
  · apply Decidable.byContradiction
    intro bad
    apply law n d hn (divisorDvdGraph hd)
    intro h1 h2
    exact bad ((nLeIff _ _).mp h2)

theorem divScalarForward (active : DivScalarActiveLaw) (n d : Nat) (h:d∈divisorNatList n) : d∣n ∧ n≠0 := by
  have b := divNatPosBound h
  exact ⟨b.2.2,active n d ((nLtIff _ _).mpr b.1) ((nLeIff _ _).mpr b.2.1)⟩

theorem divScalarBackward (bound : DivScalarBoundsLaw) (n d : Nat) (hd:d∣n) (hn:n≠0) : d∈divisorNatList n := by
  have b := divScalarBoundsValue bound n d hn hd
  change d∈divNatFilter n (List.range' 1 n)
  exact (divNatFilterMem n _ d).mpr ⟨(divisorRangeMem 1 n d).mpr
    ⟨b.1,Eq.mpr (congrArg (Nat.lt d) (Nat.add_comm 1 n)) (Nat.lt_succ_of_le b.2)⟩,hd⟩

theorem properScalarForward (n d : Nat) (h:d∈properDivisorNatList n) : d∣n ∧ d<n :=
  ⟨(properNatPosBound h).2.2,(properNatPosBound h).2.1⟩

theorem properScalarBackward (bound : DivScalarBoundsLaw) (n d : Nat) (hd:d∣n) (hlt:d<n) : d∈properDivisorNatList n := by
  have b := divScalarBoundsValue bound n d (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le d) hlt)) hd
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hlt)
  | succ n =>
    change d∈divNatFilter n.succ (List.range' 1 n)
    exact (divNatFilterMem n.succ _ d).mpr ⟨(divisorRangeMem 1 n d).mpr
      ⟨b.1,Eq.mpr (congrArg (Nat.lt d) (Nat.add_comm 1 n)) hlt⟩,hd⟩

theorem divScalarOneMem (bound : DivScalarBoundsLaw) (one : OneDvdLaw) (n : Nat) (hn:n≠0) :
    1∈divisorNatList n := divScalarBackward bound n 1 (divisorDvdValue (one n)) hn

theorem divScalarSelfMem (bound : DivScalarBoundsLaw) (self : SelfDvdLaw) (n : Nat) (hn:n≠0) :
    n∈divisorNatList n := divScalarBackward bound n n (divisorDvdValue (self n)) hn

theorem properScalarOneMem (bound : DivScalarBoundsLaw) (one : OneDvdLaw) (n : Nat) (hn:1<n) :
    1∈properDivisorNatList n := properScalarBackward bound n 1 (divisorDvdValue (one n)) hn

theorem properScalarOneLt (law : ProperOneLtLaw) (n d : Nat) (h:d∈properDivisorNatList n) : 1<n :=
  (nLtIff _ _).mp (law n d ((nLtIff _ _).mpr (properNatPosBound h).1) ((nLtIff _ _).mpr (properNatPosBound h).2.1))

theorem properScalarOneLtQuot (law : ProperQuotLaw) (n d : Nat) (h:d∈properDivisorNatList n) : 1<n/d :=
  (nLtIff _ _).mp (law n d (n/d) (divisorDvdGraph (properScalarForward n d h).1)
    ((nLtIff _ _).mpr (properScalarForward n d h).2) (divisorQuotGraph n d))

theorem properScalarFactorEq (n d : Nat) (h:d∈properDivisorNatList n) : n=d*(n/d) := by
  have hb := properNatPosBound h
  exact (splitNat hb.1 n).symm.trans
    ((congrArg (d*(n/d)+·) ((dvdModClean d n).mp hb.2.2)).trans (Nat.add_zero _))

theorem divScalarSubset (bound : DivScalarBoundsLaw) (active : DivScalarActiveLaw) (transD : DivTransLaw)
    (n m : Nat) (hn:n≠0) (h:m∣n) : ∀ {d : Nat},d∈divisorNatList m→d∈divisorNatList n := by
  intro d hd
  exact divScalarBackward bound n d (divisorDvdValue (transD d m n (divisorDvdGraph (divScalarForward active m d hd).1) (divisorDvdGraph h))) hn

theorem divScalarSubsetProper (bound : DivScalarBoundsLaw) (active : DivScalarActiveLaw) (law : DivSubsetProperLaw)
    (n m : Nat) (hn:n≠0) (h:m∣n) (hne:m≠n) : ∀ {d : Nat},d∈divisorNatList m→d∈properDivisorNatList n := by
  intro d hd
  let : Decidable (d∈properDivisorNatList n) := by
    induction properDivisorNatList n with
    | nil => exact isFalse (fun h=>nomatch h)
    | cons a l ih => exact match Nat.decEq d a,ih with
      | isTrue e,_ => isTrue (Eq.mpr (congrArg (fun p=>p∈a::l) e) (List.Mem.head _))
      | _,isTrue h => isTrue (List.Mem.tail a h)
      | isFalse e,isFalse h => isFalse (fun m=>by cases m with
        | head => exact e rfl
        | tail _ hm => exact h hm)
  apply Decidable.byContradiction
  intro bad
  apply law n m d hn (divisorDvdGraph h) hne (divisorDvdGraph (divScalarForward active m d hd).1)
  intro dDvd dLt
  exact bad (properScalarBackward bound n d (divisorDvdValue dDvd) ((nLtIff _ _).mp dLt))

def divListMemDecision (d : Nat) : (l : List Nat) → Decidable (d∈l)
  | [] => isFalse (fun h=>nomatch h)
  | a::l => match Nat.decEq d a,divListMemDecision d l with
    | isTrue e,_ => isTrue (Eq.mpr (congrArg (fun p=>p∈a::l) e) (List.Mem.head _))
    | _,isTrue h => isTrue (List.Mem.tail a h)
    | isFalse e,isFalse h => isFalse (fun m=>by cases m with
      | head => exact e rfl
      | tail _ hm => exact h hm)

end Peanlib.ScopeListSum

