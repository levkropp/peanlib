namespace Peanlib.ScopeListSum

theorem firstCell {a b n : Nat} {f : Nat→Nat} (tf : Table a b (n+1) f) : Cell a b 0 (f 0) :=
  tf 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))

theorem lastCell {a b n : Nat} {f : Nat→Nat} (tf : Table a b (n+1) f) : Cell a b n (f n) :=
  tf n ((nLtIff _ _).mpr (Nat.lt_succ_self _))

abbrev PowerGraphPA (p n x : Nat) := NEx fun a => NEx fun c =>
  NPair (Cell a c 0 1) (NPair (∀ i y, NLt i n → Cell a c i y → Cell a c (i+1) (y*p)) (Cell a c n x))

theorem powGraphPA (app : AppendLaw) (p n : Nat) : PowerGraphPA p n (Nat.pow p n) := by
  intro no
  apply tableExists app (fun i=>Nat.pow p i) (n+1)
  intro a na
  apply na
  intro c tf
  apply no a
  intro nc
  apply nc c
  intro reject
  apply reject (firstCell tf)
  intro reject'
  have step : ∀ i x, NLt i n → Cell a c i x → Cell a c (i+1) (x*p) := by
    intro i x hi hx
    have il := (nLtIff _ _).mp hi
    have old := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
    have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
    exact Eq.mpr (congrArg (fun z=>Cell a c (i+1) (z*p)) (cellUnique hx (tf i old))) (tf (i+1) fresh)
  exact reject' step (lastCell tf)

theorem powerGraphValue (p n x : Nat) (h : PowerGraphPA p n x) : x=Nat.pow p n := by
  apply Decidable.byContradiction
  intro bad
  apply h
  intro a ex
  apply ex
  intro b cells
  apply cells
  intro first rest
  apply rest
  intro step last
  have atIndex : ∀ i, i≤n→Cell a b i (Nat.pow p i) := by
    intro i hi
    induction i with
    | zero => exact first
    | succ i ih =>
      exact step i _ ((nLtIff _ _).mpr hi) (ih (Nat.le_of_lt hi))
  exact bad (cellUnique last (atIndex n (Nat.le_refl n)))

abbrev SigmaPowerPosLaw := ∀ p : Nat, NLt 0 p → ∀ n x : Nat,PowerGraphPA p n x→NLt 0 x
abbrev SigmaPowerMonoLaw := ∀ p n m x y : Nat, NLt 0 p → NLe n m → PowerGraphPA p n x → PowerGraphPA p m y → NLe x y
abbrev SigmaPowerBaseLaw := ∀ p q : Nat,NLe p q→∀ n x y : Nat,PowerGraphPA p n x→PowerGraphPA q n y→NLe x y
abbrev SigmaPowerOneLaw := ∀ n : Nat,PowerGraphPA 1 n 1
abbrev SigmaPowerZeroLaw := ∀ p x : Nat, PowerGraphPA p 0 x→x=1
abbrev SigmaPowerExpOneLaw := ∀ p : Nat,PowerGraphPA p 1 p

abbrev FoldUpperLaw := ∀ a b L B e : Nat,Cell a b 0 0→Cell a b L e→
    (∀ i x y,NLt i L→Cell a b i x→Cell a b (i+1) y→NLe y (x+B))→NLe e (L*B)
abbrev FoldMonoLaw := ∀ a b c d L e f : Nat,Cell a b 0 0→Cell c d 0 0→Cell a b L e→Cell c d L f→
    (∀ i x y u v,NLt i L→Cell a b i x→Cell c d i y→Cell a b (i+1) u→Cell c d (i+1) v→NLe x y→NLe u v)→NLe e f
abbrev SumMemberLowerLaw := ∀ a b c d L e : Nat,Cell a b 0 0→Cell a b L e→
    (∀ i x y,NLt i L→Cell a b i x→Cell c d i y→Cell a b (i+1) (x+y))→
    ∀ j y,NLt j L→Cell c d j y→NLe y e

theorem sigmaFoldUpper (app : AppendLaw) (law : FoldUpperLaw) (op : Nat→Nat→Nat) (l : List Nat) (B : Nat)
    (h : ∀ i,i<l.length → op (foldScan op l 0 i) (readNat l i)≤foldScan op l 0 i+B) :
    foldScan op l 0 l.length≤l.length*B := by
  apply Decidable.byContradiction
  intro bad
  let f := foldScan op l 0
  apply tableExists app f (l.length+1)
  intro a no
  apply no
  intro b tf
  have step : ∀ i x y,NLt i l.length→Cell a b i x→Cell a b (i+1) y→NLe y (x+B) := by
    intro i x y hi hx hy
    have il := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
    have ey := cellUnique hy (tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ il)))
    exact Eq.mpr (congrArg₂ NLe ey (congrArg (·+B) ex)) ((nLeIff _ _).mpr (h i il))
  exact bad ((nLeIff _ _).mp (law a b l.length B _ (firstCell tf) (lastCell tf) step))

theorem sigmaSumUpper (app : AppendLaw) (law : FoldUpperLaw) (l : List Nat) (B : Nat)
    (h : ∀ x∈l,x≤B) : sumNat l≤l.length*B := by
  have p := sigmaFoldUpper app law Nat.add l B (fun i hi=>Nat.add_le_add_left (h (readNat l i) (readNatMem l i hi)) _)
  exact Eq.mp (congrArg (fun v=>v≤l.length*B) ((foldEndAdd l 0).trans (Nat.zero_add _))) p

theorem sigmaFoldMono (app : AppendLaw) (law : FoldMonoLaw) (f g : Nat→Nat→Nat) (l : List Nat)
    (h : ∀ i x y, i<l.length→x≤y→f x (readNat l i)≤g y (readNat l i)) :
    foldScan f l 0 l.length≤foldScan g l 0 l.length := by
  apply Decidable.byContradiction
  intro bad
  let F := foldScan f l 0
  let G := foldScan g l 0
  apply tableExists app F (l.length+1)
  intro a no
  apply no
  intro b tf
  apply tableExists app G (l.length+1)
  intro c no'
  apply no'
  intro d tg
  have step : ∀ i x y u v,NLt i l.length→Cell a b i x→Cell c d i y→Cell a b (i+1) u→Cell c d (i+1) v→NLe x y→NLe u v := by
    intro i x y u v hi hx hy hu hv le
    have il := (nLtIff _ _).mp hi
    have old := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
    have nxt := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
    have ex := cellUnique hx (tf i old)
    have ey := cellUnique hy (tg i old)
    have eu := cellUnique hu (tf (i+1) nxt)
    have ev := cellUnique hv (tg (i+1) nxt)
    have vLe : F i≤G i := Eq.mp (congrArg₂ Nat.le ex ey) ((nLeIff _ _).mp le)
    exact Eq.mpr (congrArg₂ NLe eu ev) ((nLeIff _ _).mpr (h i (F i) (G i) il vLe))
  exact bad ((nLeIff _ _).mp (law a b c d l.length _ _ (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step))

theorem sigmaIndexOfMem {l : List Nat} {p : Nat} (h:p∈l) : ∃ i,i<l.length ∧ readNat l i=p := by
  induction h with
  | head l => exact ⟨0,Nat.zero_lt_succ _,rfl⟩
  | tail a hm ih =>
    obtain ⟨i,hi,e⟩ := ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩

theorem sigmaSumMemberLower (app : AppendLaw) (law : SumMemberLowerLaw) (l : List Nat) {x : Nat} (h:x∈l) :
    x≤sumNat l := by
  apply Decidable.byContradiction
  intro bad
  obtain ⟨i,hi,ex⟩ := sigmaIndexOfMem h
  let f := foldScan Nat.add l 0
  let g := readNat l
  apply tableExists app f (l.length+1)
  intro a no
  apply no
  intro b tf
  apply tableExists app g (l.length+1)
  intro c no'
  apply no'
  intro d tg
  have step : ∀ i x y,NLt i l.length→Cell a b i x→Cell c d i y→Cell a b (i+1) (x+y) := by
    intro j x y hj hx hy
    have jl := (nLtIff _ _).mp hj
    have old := (nLtIff _ _).mpr (Nat.lt_trans jl (Nat.lt_succ_self _))
    have nxt := (nLtIff _ _).mpr (Nat.succ_lt_succ jl)
    have ex := cellUnique hx (tf j old)
    have ey := cellUnique hy (tg j old)
    exact Eq.mpr (congrArg (fun t=>Cell a b (j+1) t) (congrArg₂ Nat.add ex ey)) (tf (j+1) nxt)
  have memCell : Cell c d i x := Eq.mp (congrArg (fun t=>Cell c d i t) ex) (tg i ((nLtIff _ _).mpr (Nat.lt_trans hi (Nat.lt_succ_self _))))
  have low := (nLeIff _ _).mp (law a b c d l.length _ (firstCell tf) (lastCell tf) step i x ((nLtIff _ _).mpr hi) memCell)
  exact bad (Eq.mp (congrArg (Nat.le x) ((foldEndAdd l 0).trans (Nat.zero_add _))) low)

theorem sigmaMapOrigin (f : Nat→Nat) (l : List Nat) {x : Nat} (h : x∈l.map f) : ∃ d,d∈l ∧ x=f d := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | head => exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ h =>
      obtain ⟨d,hd,e⟩ := ih h
      exact ⟨d,List.Mem.tail a hd,e⟩

theorem sigmaMapMember (f : Nat→Nat) {l : List Nat} {d : Nat} (h:d∈l) : f d∈l.map f := by
  induction h with
  | head => exact List.Mem.head _
  | tail a h ih => exact List.Mem.tail (f a) ih

theorem sigmaMapLength (f : Nat→Nat) (l : List Nat) : (l.map f).length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

theorem sigmaRangeLength (a n : Nat) : (List.range' a n).length=n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (a+1))

theorem sigmaFilterLengthSum (p : Nat→Bool) (l : List Nat) :
    (l.filter p).length=sumNat (l.map (fun d=>if p d=true then 1 else 0)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h:p a=true
    · rw [List.filter_cons_of_pos h]
      change (l.filter p).length+1=(if p a=true then 1 else 0)+sumNat (l.map (fun d=>if p d=true then 1 else 0))
      rw [if_pos h]
      exact (congrArg (·+1) ih).trans (Nat.add_comm _ 1)
    · rw [List.filter_cons_of_neg h]
      change (l.filter p).length=(if p a=true then 1 else 0)+sumNat (l.map (fun d=>if p d=true then 1 else 0))
      rw [if_neg h]
      exact ih.trans (Nat.zero_add _).symm

theorem sigmaFilterLengthBound (app : AppendLaw) (law : FoldUpperLaw) (p : Nat→Bool) (l : List Nat) :
    (l.filter p).length≤l.length := by
  let f := fun d : Nat=>if p d=true then 1 else 0
  have h : ∀ x∈l.map f,x≤1 := by
    intro x hx
    obtain ⟨d,hd,e⟩ := sigmaMapOrigin f l hx
    apply Eq.mpr (congrArg (fun a : Nat=>a≤1) e)
    dsimp [f]
    by_cases h:p d=true
    · rw [if_pos h]
    · rw [if_neg h]; exact Nat.zero_le _
  have b := sigmaSumUpper app law (l.map f) 1 h
  exact Eq.mpr (congrArg (fun v=>v≤l.length) (sigmaFilterLengthSum p l))
    (Eq.mp (congrArg (Nat.le (sumNat (l.map f))) ((congrArg (·*1) (sigmaMapLength f l)).trans (Nat.mul_one _))) b)

theorem divisorCardBound (app : AppendLaw) (law : FoldUpperLaw) (n : Nat) : (divisorNatList n).length≤n := by
  have b := sigmaFilterLengthBound app law (fun d=>@decide (d∣n) (cleanDvdDec d n)) (List.range' 1 n)
  exact Eq.mp (congrArg (Nat.le (divisorNatList n).length) (sigmaRangeLength 1 n)) b

theorem sigmaFoldMapPowers (k : Nat) (l : List Nat) (v : Nat) :
    foldScan (fun a d=>a+Nat.pow d k) l v l.length=v+sumNat (l.map (fun d=>Nat.pow d k)) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    exact (foldScanCons (fun w d=>w+Nat.pow d k) a l v l.length).trans
      ((ih (v+Nat.pow a k)).trans (Nat.add_assoc v (Nat.pow a k) (sumNat (l.map (fun d=>Nat.pow d k)))))

theorem sigmaPowerMono (app : AppendLaw) (law : SigmaPowerMonoLaw) (p k k' : Nat) (hp:0<p) (hk:k≤k') :
    Nat.pow p k≤Nat.pow p k' :=
  (nLeIff _ _).mp (law p k k' _ _ ((nLtIff _ _).mpr hp) ((nLeIff _ _).mpr hk) (powGraphPA app p k) (powGraphPA app p k'))

theorem sigmaPowerBaseMono (app : AppendLaw) (law : SigmaPowerBaseLaw) (p q k : Nat) (h:p≤q) :
    Nat.pow p k≤Nat.pow q k :=
  (nLeIff _ _).mp (law p q ((nLeIff _ _).mpr h) k _ _ (powGraphPA app p k) (powGraphPA app q k))

theorem sigmaPowerZeroValue (app : AppendLaw) (law : SigmaPowerZeroLaw) (p : Nat) : Nat.pow p 0=1 :=
  law p _ (powGraphPA app p 0)

theorem sigmaPowerOneValue (law : SigmaPowerExpOneLaw) (p : Nat) : Nat.pow p 1=p :=
  (powerGraphValue p 1 p (law p)).symm

theorem sigmaBaseOneValue (law : SigmaPowerOneLaw) (k : Nat) : Nat.pow 1 k=1 :=
  (powerGraphValue 1 k 1 (law k)).symm

theorem divisorSigmaMono (app : AppendLaw) (foldLaw : FoldMonoLaw) (powerLaw : SigmaPowerMonoLaw)
    (k k' n : Nat) (hk:k≤k') : divisorSigma k n≤divisorSigma k' n := by
  let l := divisorNatList n
  have bound := sigmaFoldMono app foldLaw (fun a d=>a+Nat.pow d k) (fun a d=>a+Nat.pow d k') l
    (fun i x y hi hxy=>Nat.add_le_add hxy (sigmaPowerMono app powerLaw (readNat l i) k k' (divNatPosBound (readNatMem l i hi)).1 hk))
  have e1 := (sigmaFoldMapPowers k l 0).trans (Nat.zero_add _)
  have e2 := (sigmaFoldMapPowers k' l 0).trans (Nat.zero_add _)
  exact Eq.mp (congrArg₂ Nat.le e1 e2) bound

theorem divisorSigmaUpper (app : AppendLaw) (foldLaw : FoldUpperLaw) (powerLaw : SigmaPowerBaseLaw)
    (k n : Nat) : divisorSigma k n≤Nat.pow n (k+1) := by
  let l := divisorNatList n
  let f := fun d : Nat=>Nat.pow d k
  have h : ∀ x∈l.map f,x≤Nat.pow n k := by
    intro x hx
    obtain ⟨d,hd,e⟩ := sigmaMapOrigin f l hx
    exact Eq.mpr (congrArg (fun t=>t≤Nat.pow n k) e) (sigmaPowerBaseMono app powerLaw d n k (divNatPosBound hd).2.1)
  have b := sigmaSumUpper app foldLaw (l.map f) (Nat.pow n k) h
  have p : (l.map f).length≤n := Eq.mpr (congrArg (fun t=>t≤n) (sigmaMapLength f l)) (divisorCardBound app foldLaw n)
  exact Nat.le_trans b (Eq.mp (congrArg (fun t=>(l.map f).length*Nat.pow n k≤t) (Nat.mul_comm n (Nat.pow n k)))
    (Nat.mul_le_mul_right (Nat.pow n k) p))

theorem divisorSigmaPos (app : AppendLaw) (sumLaw : SumMemberLowerLaw) (onePow : SigmaPowerOneLaw)
    (bound : DivScalarBoundsLaw) (one : OneDvdLaw) (k n : Nat) (hn:n≠0) : 0<divisorSigma k n := by
  have mem := divScalarOneMem bound one n hn
  have p := sigmaMapMember (fun d=>Nat.pow d k) mem
  have le := sigmaSumMemberLower app sumLaw _ p
  exact Eq.mp (congrArg (fun t=>0<t) (rfl : divisorSigma k n=divisorSigma k n))
    (Nat.lt_of_lt_of_le (Eq.mpr (congrArg (Nat.lt 0) (sigmaBaseOneValue onePow k)) (Nat.zero_lt_succ _)) le)

theorem sigmaMapZeroSum (app : AppendLaw) (law : SigmaPowerZeroLaw) (l : List Nat) :
    sumNat (l.map (fun d=>Nat.pow d 0))=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change Nat.pow a 0+sumNat (l.map (fun d=>Nat.pow d 0))=l.length+1
    exact (congrArg₂ Nat.add (sigmaPowerZeroValue app law a) ih).trans (Nat.add_comm 1 _)

theorem sigmaMapOneSum (law : SigmaPowerExpOneLaw) (l : List Nat) :
    sumNat (l.map (fun d=>Nat.pow d 1))=sumNat l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg₂ Nat.add (sigmaPowerOneValue law a) ih

theorem sigmaMapIdSum (l : List Nat) : sumNat (l.map id)=sumNat l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a+·) ih

def divisorPlainSum (n : Nat) : Nat := sumNat ((divisorNatList n).map id)
def properPlainSum (n : Nat) : Nat := sumNat ((properDivisorNatList n).map id)

theorem divisorListOne (one : OneDvdLaw) : divisorNatList 1=[1] := by
  change divNatFilter 1 [1]=[1]
  rw [divNatFilterStep]
  have eq : @decide ((1:Nat)∣1) (cleanDvdDec 1 1)=true := @decide_eq_true _ (cleanDvdDec 1 1) (divisorDvdValue (one 1))
  rw [eq]
  rfl

theorem divisorSigmaOne (one : OneDvdLaw) (powOne : SigmaPowerOneLaw) (k : Nat) : divisorSigma k 1=1 := by
  have e := congrArg (fun l : List Nat=>sumNat (l.map (fun d=>Nat.pow d k))) (divisorListOne one)
  exact e.trans ((Nat.add_zero _).trans (sigmaBaseOneValue powOne k))

theorem divisorSigmaTwoLower (app : AppendLaw) (foldLaw : FoldMonoLaw) (powerMono : SigmaPowerMonoLaw)
    (powerZero : SigmaPowerZeroLaw) (bound : DivScalarBoundsLaw) (one : OneDvdLaw) (self : SelfDvdLaw)
    (k n : Nat) (hn:1<n) : 2≤divisorSigma k n := by
  have hn0 := Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ _) hn)
  have ha := divScalarOneMem bound one n hn0
  have hb := divScalarSelfMem bound self n hn0
  have len : 2≤(divisorNatList n).length := by
    cases e : divisorNatList n with
    | nil =>
      have h := Eq.mp (congrArg (fun l=>1∈l) e) ha
      cases h
    | cons a l =>
      cases l with
      | nil =>
        have ma := Eq.mp (congrArg (fun l=>1∈l) e) ha
        have mb := Eq.mp (congrArg (fun l=>n∈l) e) hb
        have ea : 1=a := by cases ma with
          | head => rfl
          | tail _ h => cases h
        have eb : n=a := by cases mb with
          | head => rfl
          | tail _ h => cases h
        exact False.elim (Nat.ne_of_gt hn (eb.trans ea.symm))
      | cons b l => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  have mono := divisorSigmaMono app foldLaw powerMono 0 k n (Nat.zero_le _)
  exact Nat.le_trans (Eq.mpr (congrArg (Nat.le 2) (sigmaMapZeroSum app powerZero (divisorNatList n))) len) mono

end Peanlib.ScopeListSum

