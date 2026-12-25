namespace Peanlib.ScopeListSum

abbrev FacRangeNative := Peanlib.Compare.facNat
abbrev RiseRangeNative := Peanlib.Compare.ascend
abbrev FallRangeNative := Peanlib.Compare.descend
abbrev FacRangeGraph := Peanlib.Compare.nFac
abbrev FacRangeSub (n k z : Nat) := NPair (NLe k n → k+z=n) (NLe n k → z=0)
abbrev RelProductGraph (H : Nat→Nat→Prop) (n z : Nat) := NEx fun a=>NEx fun b=>NPair (Cell a b 0 1)
  (NPair (∀ i x : Nat,NLt i n→Cell a b i x→∀ f : Nat,H i f→Cell a b (i+1) (f*x)) (Cell a b n z))
abbrev RiseGraph (m n z : Nat) := RelProductGraph (fun i f=>f=m+i) n z
abbrev FallGraph (m n z : Nat) := RelProductGraph (fun i f=>FacRangeSub m i f) n z
abbrev SuperGraph (n z : Nat) := RelProductGraph (fun i f=>FacRangeGraph (i+1) f) n z
abbrev OddFactGraph (n z : Nat) := RelProductGraph (fun i f=>FacRangeGraph ((2*i)+1) f) n z
abbrev PowRangeGraph (n z : Nat) := Peanlib.Compare.nTrace (fun _ x=>x*2) n z
structure FactorRangeLaws where
  app : AppendLaw
  facTotal : ∀ n : Nat,NEx (FacRangeGraph n)
  riseTotal : ∀ m n : Nat,NEx (RiseGraph m n)
  fallTotal : ∀ m n : Nat,NEx (FallGraph m n)
  superTotal : ∀ n : Nat,NEx (SuperGraph n)
  oddTotal : ∀ n : Nat,NEx (OddFactGraph n)
  powTotal : ∀ a n : Nat,NEx (Peanlib.Compare.nTrace (fun _ x=>x*a) n)
  evenLaw : ∀ n sv ov pv fv : Nat,SuperGraph (2*n) sv→OddFactGraph n ov→PowRangeGraph n pv→FacRangeGraph n fv→sv=ov*ov*pv*fv

def superRangeNative : Nat→Nat
  | 0 => 1
  | n+1 => FacRangeNative (n+1)*superRangeNative n

def rangeProductScan (f : Nat→Nat) : Nat→Nat
  | 0 => 1
  | n+1 => f n*rangeProductScan f n

abbrev rangeProd (f : Nat→Nat) (n : Nat) := prodNat ((List.range n).map f)

theorem factRangeAppendAssoc (l m r : List Nat) : (l++m)++r=l++(m++r) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem factRangeLoop (n : Nat) (acc : List Nat) : List.range.loop n acc=List.range n++acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    change List.range.loop n (n::acc)=List.range.loop n [n]++acc
    exact (ih (n::acc)).trans ((factRangeAppendAssoc (List.range n) [n] acc).symm.trans (congrArg (·++acc) (ih [n]).symm))

theorem factRangeSnoc (n : Nat) : List.range (n+1)=List.range n++[n] := factRangeLoop n [n]

theorem factRangeMapAppend (f : Nat→Nat) (l r : List Nat) : (l++r).map f=l.map f++r.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (f a)) ih

theorem factRangeMapComp (f g : Nat→Nat) (l : List Nat) : (l.map f).map g=l.map (fun x=>g (f x)) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons _) ih

theorem factRangeMapId (l : List Nat) : l.map id=l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem factRangeProdAppend (l r : List Nat) : prodNat (l++r)=prodNat l*prodNat r := by
  induction l with
  | nil => exact (Nat.one_mul _).symm
  | cons a l ih => exact (congrArg (a*·) ih).trans (mulAssoc _ _ _).symm

theorem factRangeProdStep (f : Nat→Nat) (n : Nat) : rangeProd f (n+1)=f n*rangeProd f n := by
  change prodNat ((List.range (n+1)).map f)=f n*prodNat ((List.range n).map f)
  rw [factRangeSnoc,factRangeMapAppend,factRangeProdAppend]
  change prodNat ((List.range n).map f)*(f n*1)=f n*prodNat ((List.range n).map f)
  exact (congrArg (prodNat ((List.range n).map f)*·) (Nat.mul_one _)).trans (Nat.mul_comm _ _)

theorem factRangeScan (f : Nat→Nat) (n : Nat) : rangeProd f n=rangeProductScan f n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (factRangeProdStep f n).trans (congrArg (f n*·) ih)

theorem factRangeScanFac (n : Nat) : rangeProductScan (fun i=>i+1) n=FacRangeNative n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg ((n+1)*·) ih

theorem factRangeScanRise (m n : Nat) : rangeProductScan (fun i=>m+i) n=RiseRangeNative m n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg ((m+n)*·) ih

theorem factRangeScanFall (m n : Nat) : rangeProductScan (fun i=>m-i) n=FallRangeNative m n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg ((m-n)*·) ih

theorem factRangeScanSuper (n : Nat) : rangeProductScan (fun i=>FacRangeNative (i+1)) n=superRangeNative n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (FacRangeNative (n+1)*·) ih

theorem relProductRead (H : Nat→Nat→Prop) (f : Nat→Nat) (hf : ∀ i,H i (f i)) (n z : Nat) (h : RelProductGraph H n z) : z=rangeProd f n := by
  apply Decidable.byContradiction
  intro bad
  apply h
  intro a row
  apply row
  intro b all
  apply all
  intro init rest
  apply rest
  intro step last
  have cells : ∀ i : Nat,i≤n→Cell a b i (rangeProd f i) := by
    intro i hi
    induction i with
    | zero => exact init
    | succ i ih =>
      have cellNext := step i (rangeProd f i) ((nLtIff _ _).mpr hi) (ih (Nat.le_of_lt hi)) (f i) (hf i)
      exact Eq.mpr (congrArg (Cell a b (i+1)) (factRangeProdStep f i)) cellNext
  exact bad (cellUnique last (cells n (Nat.le_refl _)))

theorem facRangePrefixValue (L : FactorRangeLaws) (n : Nat) : FacRangeNative n=rangeProd (fun i=>i+1) n := by
  apply Decidable.byContradiction
  intro bad
  apply L.facTotal n
  intro z h
  have e := (Peanlib.Compare.nFactorialIff L.facTotal n z).mp h
  exact bad (e.symm.trans (e.trans ((factRangeScan _ n).trans (factRangeScanFac n)).symm))

theorem riseRangeValue (L : FactorRangeLaws) (m n : Nat) : RiseRangeNative m n=rangeProd (fun i=>m+i) n := by
  apply Decidable.byContradiction
  intro bad
  apply L.riseTotal m n
  intro z h
  have e := relProductRead (fun i f=>f=m+i) (fun i=>m+i) (fun _=>rfl) n z h
  exact bad ((e.trans ((factRangeScan _ n).trans (factRangeScanRise m n))).symm.trans e)

theorem fallRangeValue (L : FactorRangeLaws) (m n : Nat) : FallRangeNative m n=rangeProd (fun i=>m-i) n := by
  apply Decidable.byContradiction
  intro bad
  apply L.fallTotal m n
  intro z h
  have e := relProductRead _ (fun i=>m-i) (fun i=>(Peanlib.Compare.nsubIff m i _).mpr rfl) n z h
  exact bad ((e.trans ((factRangeScan _ n).trans (factRangeScanFall m n))).symm.trans e)

theorem superRangeValue (L : FactorRangeLaws) (n : Nat) : superRangeNative n=rangeProd (fun i=>FacRangeNative (i+1)) n := by
  apply Decidable.byContradiction
  intro bad
  apply L.superTotal n
  intro z h
  have e := relProductRead _ (fun i=>FacRangeNative (i+1)) (fun i=>(Peanlib.Compare.nFactorialIff L.facTotal (i+1) _).mpr rfl) n z h
  exact bad ((e.trans ((factRangeScan _ n).trans (factRangeScanSuper n))).symm.trans e)

theorem factRangeIntervalSnoc (a n : Nat) : List.range' a (n+1)=List.range' a n++[a+n] := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change a::List.range' (a+1) (n+1)=a::(List.range' (a+1) n++[a+(n+1)])
    exact congrArg (List.cons a) ((ih (a+1)).trans (congrArg (fun t=>List.range' (a+1) n++[t]) (Nat.add_right_comm a 1 n)))

theorem factRangeMapOne (n : Nat) : (List.range n).map (fun i=>i+1)=List.range' 1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [factRangeSnoc,factRangeMapAppend,factRangeIntervalSnoc,ih]
    exact congrArg (fun p=>List.range' 1 n++[p]) (Nat.add_comm n 1)

theorem factorialIcoValue (L : FactorRangeLaws) (n : Nat) : prodNat ((List.range' 1 n).map id)=FacRangeNative n := by
  exact (congrArg prodNat (factRangeMapId _)).trans ((congrArg prodNat (factRangeMapOne n).symm).trans (facRangePrefixValue L n).symm)

theorem superIccValue (L : FactorRangeLaws) (n : Nat) : prodNat ((List.range' 1 n).map FacRangeNative)=superRangeNative n :=
  (congrArg (fun t : List Nat=>prodNat (t.map FacRangeNative)) (factRangeMapOne n).symm).trans ((congrArg prodNat (factRangeMapComp _ _ _)).trans (superRangeValue L n).symm)

theorem superSuccRangeValue (_L : FactorRangeLaws) (n : Nat) : rangeProd FacRangeNative (n+1)=superRangeNative n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (factRangeProdStep _ _).trans (congrArg (FacRangeNative (n+1)*·) ih)

theorem factRangePowTwo (a : Nat) : Nat.pow a 2=a*a := congrArg (·*a) (Nat.one_mul a)

theorem superEvenValue (L : FactorRangeLaws) (n : Nat) : superRangeNative (2*n)=Nat.pow (rangeProd (fun i=>FacRangeNative (2*i+1)) n) 2*Nat.pow 2 n*FacRangeNative n := by
  apply Decidable.byContradiction
  intro bad
  apply L.superTotal (2*n)
  intro sv hs
  apply L.oddTotal n
  intro ov ho
  have se := (relProductRead _ (fun i=>FacRangeNative (i+1)) (fun i=>(Peanlib.Compare.nFactorialIff L.facTotal (i+1) _).mpr rfl) (2*n) sv hs).trans (superRangeValue L (2*n)).symm
  have oe := relProductRead _ (fun i=>FacRangeNative (2*i+1)) (fun i=>(Peanlib.Compare.nFactorialIff L.facTotal (2*i+1) _).mpr rfl) n ov ho
  have eq := L.evenLaw n sv ov (Nat.pow 2 n) (FacRangeNative n) hs ho ((Peanlib.Compare.nPowerIff L.powTotal 2 n _).mpr rfl) ((Peanlib.Compare.nFactorialIff L.facTotal n _).mpr rfl)
  exact bad (se.symm.trans (eq.trans ((congrArg (fun o=>o*o*Nat.pow 2 n*FacRangeNative n) oe).trans (congrArg (fun x=>x*Nat.pow 2 n*FacRangeNative n) (factRangePowTwo _).symm))))

theorem factRangePowAdd (a m n : Nat) : Nat.pow a (m+n)=Nat.pow a m*Nat.pow a n := by
  induction n with
  | zero => exact (Nat.mul_one _).symm
  | succ n ih => exact (congrArg (·*a) ih).trans (mulAssoc _ _ _)

theorem factRangeShuffle (a b c d : Nat) : (a*b)*(c*d)=(a*c)*(b*d) :=
  (mulAssoc _ _ _).trans ((congrArg (a*·) ((mulAssoc b c d).symm.trans ((congrArg (·*d) (Nat.mul_comm b c)).trans (mulAssoc c b d)))).trans (mulAssoc a c (b*d)).symm)

theorem superFourValue (L : FactorRangeLaws) (n : Nat) : superRangeNative (4*n)=Nat.pow (rangeProd (fun i=>FacRangeNative (2*i+1)) (2*n)*Nat.pow 2 n) 2*FacRangeNative (2*n) := by
  let r := rangeProd (fun i=>FacRangeNative (2*i+1)) (2*n)
  let p := Nat.pow 2 n
  have pe : Nat.pow 2 (2*n)=p*p := (congrArg (Nat.pow 2) (Nat.two_mul n)).trans (factRangePowAdd 2 n n)
  have e := (congrArg superRangeNative (mulAssoc 2 2 n)).trans (superEvenValue L (2*n))
  exact e.trans ((congrArg (fun t=>t*FacRangeNative (2*n)) ((congrArg₂ Nat.mul (factRangePowTwo r) pe).trans ((factRangeShuffle r p r p).symm.trans (factRangePowTwo (r*p)).symm))))
end Peanlib.ScopeListSum
