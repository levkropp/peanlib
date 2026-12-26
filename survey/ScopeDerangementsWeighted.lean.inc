namespace Peanlib.ScopeDerangements
open Peanlib.ScopeListSum
abbrev WEv (i:Nat) := NEx (fun k=>i=k+k)
abbrev WAsc (i k x:Nat) := Peanlib.Compare.nOrdered (Peanlib.Compare.nMulti i k) k x
abbrev WTerm (act:Nat→Prop) (n i z:Nat) :=
  NEx fun r=>NEx fun x=>NPair (i+r=n) (NPair (WAsc (i+1) r x)
    (NPair (act i→z=x) ((act i→False)→z=0)))
abbrev WRule (act:Nat→Prop) (n a b L:Nat) :=
  ∀ i x v, NLt i L→Cell a b i x→WTerm act n i v→Cell a b (i+1) (x+v)
abbrev WSum (act:Nat→Prop) (n L z:Nat) :=
  NEx fun a=>NEx fun b=>NPair (Cell a b 0 0) (NPair (WRule act n a b L) (Cell a b L z))
abbrev WPos := WEv
abbrev WNeg (i:Nat) := WEv i→False
abbrev WFacTotal := ∀ n, NEx (Peanlib.Compare.nFac n)

def weight (n i:Nat) := Nat.ascFactorial (i+1) (n-i)
theorem nativeAsc (a k:Nat) : Peanlib.Compare.ascend a k=Nat.ascFactorial a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (a+k)*Peanlib.Compare.ascend a k=(a+k)*Nat.ascFactorial a k
    exact congrArg ((a+k)*·) ih
def posWeight (n i:Nat) := if i%2=0 then weight n i else 0
def negWeight (n i:Nat) := if i%2=0 then 0 else weight n i
def signedWeight (n i:Nat) := Int.mul (Int.pow (-1) i) (Int.ofNat (weight n i))
def signedFold (n:Nat) (l:List Nat) := (l.map (signedWeight n)).foldr Int.add 0
def signedSum (n:Nat) := signedFold n (List.range (n+1))

theorem wEvenMod (i:Nat) : WEv i ↔ i%2=0 :=
  (Peanlib.Compare.nEvenIff i).trans ((Peanlib.Compare.evenDvd i).trans (dvdModClean 2 i))

theorem termRead (act:Nat→Prop) (f:Nat→Nat→Nat) (cf:∀ n i, (act i→f n i=weight n i) ∧ ((act i→False)→f n i=0))
    (dec:∀ i, Decidable (act i)) (total:WFacTotal) (n i z:Nat) (h:WTerm act n i z) : z=f n i := by
  apply Decidable.byContradiction
  intro bad
  apply h
  intro r hr
  apply hr
  intro x hx
  apply hx
  intro eq rem
  apply rem
  intro asc rest
  apply rest
  intro yes no
  have rr:=readSub eq
  have xx: x=weight n i := ((Peanlib.Compare.nAscIff total _ _ _).mp asc).trans ((congrArg (Peanlib.Compare.ascend (i+1)) rr).trans (nativeAsc _ _))
  letI := dec i
  by_cases e:act i
  · exact bad ((yes e).trans (xx.trans ((cf n i).1 e).symm))
  · exact bad ((no e).trans (((cf n i).2 e).symm))

theorem posWeightCF (n i:Nat) : (WPos i→posWeight n i=weight n i) ∧ ((WPos i→False)→posWeight n i=0) :=
  ⟨fun h=>if_pos ((wEvenMod i).mp h),fun h=>if_neg (fun e=>h ((wEvenMod i).mpr e))⟩

theorem negWeightCF (n i:Nat) : (WNeg i→negWeight n i=weight n i) ∧ ((WNeg i→False)→negWeight n i=0) :=
  ⟨fun h=>if_neg (fun e=>h ((wEvenMod i).mpr e)),fun h=>if_pos (Decidable.byContradiction (fun e=>h (fun a=>e ((wEvenMod i).mp a))))⟩

def posDec (i:Nat) : Decidable (WPos i) := decidable_of_decidable_of_iff (wEvenMod i).symm
def negDec (i:Nat) : Decidable (WNeg i) := letI:=posDec i; inferInstance

theorem weightedGraph (app:AppendLaw) (total:WFacTotal) (act:Nat→Prop) (f:Nat→Nat→Nat)
    (cf:∀ n i, (act i→f n i=weight n i) ∧ ((act i→False)→f n i=0))
    (dec:∀ i, Decidable (act i)) (n L:Nat) : WSum act n L (prefixSum (f n) L) := by
  intro bad
  apply tableExists app (prefixSum (f n)) (L+1)
  intro a ha
  apply ha
  intro b tb
  have rule : WRule act n a b L := by
    intro i x v hi hx hv
    have il: i<L := (nLtIff _ _).mp hi
    have ex:=cellUnique hx (tb i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
    have ev:=termRead act f cf dec total n i v hv
    have he:x+v=prefixSum (f n) (i+1) := (congrArg₂ Nat.add ex ev).trans (prefixSumStep (f n) i).symm
    exact Eq.mpr (congrArg (Cell a b (i+1)) he) (tb (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ il)))
  apply bad a
  intro no
  apply no b
  intro reject
  apply reject
  · exact firstCell tb
  · intro reject2
    exact reject2 rule (lastCell tb)

theorem signPower (i:Nat) : Int.pow (-1) i=(if i%2=0 then (1:Int) else -1) := by
  change (if i%2=0 then Int.ofNat (Nat.pow 1 i) else -Int.ofNat (Nat.pow 1 i))=_
  have hp : Nat.pow 1 i=1 := Nat.one_pow i
  rw [hp]
  by_cases h:i%2=0
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h]; rfl

theorem termDiff (n i:Nat) : signedWeight n i=Peanlib.ScopeSignedDifference.value (posWeight n i) (negWeight n i) := by
  unfold signedWeight posWeight negWeight
  rw [signPower]
  by_cases h:i%2=0
  · rw [if_pos h,if_pos h,if_pos h]
    exact (Int.one_mul _).trans (Peanlib.ScopeSignedDifference.pos _).symm
  · rw [if_neg h,if_neg h,if_neg h]
    change -Int.ofNat (1*weight n i)=Peanlib.ScopeSignedDifference.value 0 (weight n i)
    rw [Nat.one_mul]
    exact (Peanlib.ScopeSignedDifference.negative _).symm

theorem foldDiff (n:Nat) (l:List Nat) :
    signedFold n l=Peanlib.ScopeSignedDifference.value (sumNat (l.map (posWeight n))) (sumNat (l.map (negWeight n))) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change Int.add (signedWeight n a) (signedFold n l)=Peanlib.ScopeSignedDifference.value
      (posWeight n a+sumNat (l.map (posWeight n))) (negWeight n a+sumNat (l.map (negWeight n)))
    exact (congrArg₂ Int.add (termDiff n a) ih).trans (Peanlib.ScopeSignedDifference.add _ _ _ _).symm

abbrev WeightedCert := type_of% Replay.exportedNegative
theorem sumPA (c:WeightedCert) (n:Nat) : Int.ofNat (numDerangements n)=signedSum n := by
  apply Decidable.byContradiction
  intro bad
  apply c
  intro app rest
  apply rest
  intro total rest
  apply rest
  intro derTotal balance
  let p:=prefixSum (posWeight n) (n+1)
  let q:=prefixSum (negWeight n) (n+1)
  have hp:WSum WPos n (n+1) p := weightedGraph app total WPos posWeight posWeightCF posDec n (n+1)
  have hq:WSum WNeg n (n+1) q := weightedGraph app total WNeg negWeight negWeightCF negDec n (n+1)
  have eq:p=numDerangements n+q := balance n _ _ _ (graphNative derTotal n) hp hq
  have h : signedSum n=Peanlib.ScopeSignedDifference.value p q := foldDiff n (List.range (n+1))
  have hd : Peanlib.ScopeSignedDifference.value p q=Int.ofNat (numDerangements n) := by
    rw [eq]
    exact (congrArg (Peanlib.ScopeSignedDifference.value (numDerangements n+q)) (Nat.zero_add q).symm).trans ((Peanlib.ScopeSignedDifference.cancel_right (numDerangements n) 0 q).trans (Peanlib.ScopeSignedDifference.pos _))
  exact bad (h.trans hd).symm
end Peanlib.ScopeDerangements
