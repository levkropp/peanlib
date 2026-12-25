namespace Peanlib.ScopeListSum
abbrev DirichletQBound := ∀ n d q k : Nat,NLt 0 d→QGraphPA n d q→NPair (NLe k q→NLe (d*k) n) (NLe (d*k) n→NLe k q)
abbrev DirichletQExact := ∀ d n q : Nat,DvdGraphPA d n→QGraphPA n d q→d*q=n

def ddMark (d n : Nat) : Nat := if @decide (d∣n) (cleanDvdDec d n)=true then 1 else 0
abbrev ddRange (N : Nat) := List.range' 1 N

theorem ddRangeMem (N x : Nat) : x∈ddRange N ↔ 0<x ∧ x≤N := by
  constructor
  · intro h
    have e := (divisorRangeMem 1 N x).mp h
    exact ⟨e.1,Nat.le_of_lt_succ (Eq.mp (congrArg (Nat.lt x) (Nat.add_comm 1 N)) e.2)⟩
  · intro h
    exact (divisorRangeMem 1 N x).mpr ⟨h.1,Eq.mpr (congrArg (Nat.lt x) (Nat.add_comm 1 N)) (Nat.lt_succ_of_le h.2)⟩

theorem ddMarkLenRow (l : List Nat) (n : Nat) : sumNat (l.map (fun d=>ddMark d n))=(divNatFilter n l).length :=
  (sigmaFilterLengthSum (fun d=>@decide (d∣n) (cleanDvdDec d n)) l).symm

def ddColFilter (d : Nat) (l : List Nat) := l.filter (fun n=>@decide (d∣n) (cleanDvdDec d n))

theorem ddMarkLenCol (l : List Nat) (d : Nat) : sumNat (l.map (ddMark d))=(ddColFilter d l).length :=
  (sigmaFilterLengthSum (fun n=>@decide (d∣n) (cleanDvdDec d n)) l).symm

theorem ddColFilterStep (d a : Nat) (l : List Nat) : ddColFilter d (a::l)=(match @decide (d∣a) (cleanDvdDec d a) with
  | false => ddColFilter d l
  | true => a::ddColFilter d l) := by
  let : Decidable (d∣a) := cleanDvdDec d a
  by_cases h:d∣a
  · have e : @decide (d∣a) (cleanDvdDec d a)=true := decide_eq_true h
    calc
      ddColFilter d (a::l)=a::ddColFilter d l := List.filter_cons_of_pos e
      _ = _ := by rw [e]
  · have e : @decide (d∣a) (cleanDvdDec d a)=false := decide_eq_false h
    calc
      ddColFilter d (a::l)=ddColFilter d l := List.filter_cons_of_neg (fun ht=>Bool.noConfusion (e.symm.trans ht))
      _ = _ := by rw [e]

theorem ddColMem (d : Nat) (l : List Nat) (n : Nat) : n∈ddColFilter d l ↔ n∈l ∧ d∣n := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · intro ⟨h,_⟩; cases h
  | cons a l ih =>
    let : Decidable (d∣a) := cleanDvdDec d a
    by_cases h:d∣a
    · rw [ddColFilterStep,show @decide (d∣a) (cleanDvdDec d a)=true from decide_eq_true h]
      constructor
      · intro hm
        cases hm with
        | head => exact ⟨List.Mem.head _,h⟩
        | tail _ hm => exact ⟨List.Mem.tail _ (ih.mp hm).1,(ih.mp hm).2⟩
      · intro ⟨hm,hd⟩
        cases hm with
        | head => exact List.Mem.head _
        | tail _ hm => exact List.Mem.tail _ (ih.mpr ⟨hm,hd⟩)
    · rw [ddColFilterStep,show @decide (d∣a) (cleanDvdDec d a)=false from decide_eq_false h]
      constructor
      · intro hm; exact ⟨List.Mem.tail _ (ih.mp hm).1,(ih.mp hm).2⟩
      · intro ⟨hm,hd⟩
        cases hm with
        | head => exact False.elim (h hd)
        | tail _ hm => exact ih.mpr ⟨hm,hd⟩

theorem ddColOrder (d : Nat) (l : List Nat) (hs:l.Pairwise (·<·)) : (ddColFilter d l).Pairwise (·<·) := by
  induction hs with
  | nil => exact List.Pairwise.nil
  | @cons a l rel hs ih =>
    let : Decidable (d∣a) := cleanDvdDec d a
    by_cases h:d∣a
    · rw [ddColFilterStep,show @decide (d∣a) (cleanDvdDec d a)=true from decide_eq_true h]
      exact List.Pairwise.cons (fun n hn=>rel n ((ddColMem d l n).mp hn).1) ih
    · rw [ddColFilterStep,show @decide (d∣a) (cleanDvdDec d a)=false from decide_eq_false h]
      exact ih

theorem ddRowBound (bounds : DivScalarBoundsLaw) (N n : Nat) (hn : 0<n) (hN:n≤N) : (divNatFilter n (ddRange N))=divisorNatList n := by
  apply ascendingNatExt
  · exact divNatFilterPairwise _ _ (divisorRangeStrict (fun _ _ h=>h) 1 N)
  · exact divNatFilterPairwise _ _ (divisorRangeStrict (fun _ _ h=>h) 1 n)
  · intro d
    constructor
    · intro hd
      exact divScalarBackward bounds n d ((divNatFilterMem n _ d).mp hd).2 (Nat.ne_of_gt hn)
    · intro hd
      have e := divNatPosBound hd
      exact (divNatFilterMem n _ d).mpr ⟨(ddRangeMem N d).mpr ⟨e.1,Nat.le_trans e.2.1 hN⟩,e.2.2⟩

theorem ddQCompare (law : DirichletQBound) (N d j : Nat) (hd : 0<d) : j≤N/d ↔ d*j≤N := by
  constructor
  · intro h
    apply (nLeIff _ _).mp
    intro no
    exact law N d (N/d) j ((nLtIff _ _).mpr hd) (divisorQuotGraph N d) (fun f _=>noBridge no (f ((nLeIff _ _).mpr h)))
  · intro h
    apply (nLeIff _ _).mp
    intro no
    exact law N d (N/d) j ((nLtIff _ _).mpr hd) (divisorQuotGraph N d) (fun _ r=>noBridge no (r ((nLeIff _ _).mpr h)))
where
  noBridge {x y : Nat} (no : ∀ k,x+k=y→False) (h : NLe x y) : False := h no

theorem ddColRange (law : DirichletQBound) (ex : DirichletQExact) (N d : Nat) (hd : 0<d) :
    ddColFilter d (ddRange N)=(ddRange (N/d)).map (d*·) := by
  apply ascendingNatExt
  · exact ddColOrder _ _ (divisorRangeStrict (fun _ _ h=>h) 1 N)
  · apply pairwiseMapValue
    exact (divisorRangeStrict (fun _ _ h=>h) 1 (N/d)).imp (fun h=>Nat.mul_lt_mul_of_pos_left h hd)
  · intro n
    constructor
    · intro hn
      have h := (ddColMem d _ n).mp hn
      have e := ex d n (n/d) (divisorDvdGraph h.2) (divisorQuotGraph n d)
      have nh := (ddRangeMem N n).mp h.1
      have qpos : 0<n/d := by
        cases hq:n/d with
        | zero => rw [hq,Nat.mul_zero] at e; exact False.elim (Nat.ne_of_gt nh.1 e.symm)
        | succ q => exact Nat.zero_lt_succ _
      have qle := (ddQCompare law N d (n/d) hd).mpr (Eq.mpr (congrArg (·≤N) e) nh.2)
      exact Eq.mp (congrArg (fun t=>t∈(ddRange (N/d)).map (d*·)) e) (sigmaMapMember (d*·) ((ddRangeMem (N/d) _).mpr ⟨qpos,qle⟩))
    · intro h
      obtain ⟨j,hj,e⟩ := sigmaMapOrigin (d*·) _ h
      have jh := (ddRangeMem (N/d) j).mp hj
      rw [e]
      exact (ddColMem d _ _).mpr ⟨(ddRangeMem N _).mpr ⟨Nat.mul_pos hd jh.1,(ddQCompare law N d j hd).mp jh.2⟩,⟨j,rfl⟩⟩

theorem ddMapCongr (f g : Nat→Nat) (l : List Nat) (h : ∀ a∈l,f a=g a) : l.map f=l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,List.map_cons,h a (List.Mem.head _),ih (fun b hb=>h b (List.Mem.tail _ hb))]

theorem ddSumMapAdd (f g : Nat→Nat) (l : List Nat) : sumNat (l.map (fun d=>f d+g d))=sumNat (l.map f)+sumNat (l.map g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (f a+g a)+sumNat (l.map (fun d=>f d+g d))=(f a+sumNat (l.map f))+(g a+sumNat (l.map g))
    rw [ih, Nat.add_assoc (f a) (g a),← Nat.add_assoc (g a),Nat.add_comm (g a),Nat.add_assoc (sumNat (l.map f)),← Nat.add_assoc (f a)]

theorem ddSwapSum (f : Nat→Nat→Nat) (l r : List Nat) :
    sumNat (l.map (fun a=>sumNat (r.map (f a))))=sumNat (r.map (fun b=>sumNat (l.map (fun a=>f a b)))) := by
  induction l with
  | nil =>
    symm; induction r with
    | nil => rfl
    | cons a r ih => exact (Nat.zero_add _).trans ih
  | cons a l ih =>
    change sumNat (r.map (f a))+sumNat (l.map (fun a=>sumNat (r.map (f a))))=sumNat (r.map (fun b=>f a b+sumNat (l.map (fun a=>f a b))))
    rw [ddSumMapAdd,ih]

theorem dirichletDivisorSum (app:AppendLaw) (bounds : DivScalarBoundsLaw) (powZero : SigmaPowerZeroLaw)
    (qBound : DirichletQBound) (qExact : DirichletQExact) (N : Nat) :
    sumNat ((ddRange N).map (divisorSigma 0))=sumNat ((ddRange N).map (fun d=>N/d)) := by
  have row (n : Nat) (hn:n∈ddRange N) : divisorSigma 0 n=sumNat ((ddRange N).map (fun d=>ddMark d n)) := by
    exact (sigmaMapZeroSum app powZero _).trans ((congrArg List.length (ddRowBound bounds N n ((ddRangeMem N n).mp hn).1 ((ddRangeMem N n).mp hn).2)).symm.trans (ddMarkLenRow _ _).symm)
  have col (d : Nat) (hd:d∈ddRange N) : sumNat ((ddRange N).map (ddMark d))=N/d := by
    exact (ddMarkLenCol _ _).trans ((congrArg List.length (ddColRange qBound qExact N d ((ddRangeMem N d).mp hd).1)).trans ((sigmaMapLength _ _).trans (sigmaRangeLength _ _)))
  exact (congrArg sumNat (ddMapCongr _ _ _ row)).trans ((ddSwapSum (fun n d=>ddMark d n) _ _).trans (congrArg sumNat (ddMapCongr _ _ _ col)))
end Peanlib.ScopeListSum
