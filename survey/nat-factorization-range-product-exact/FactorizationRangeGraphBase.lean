import KummerGraphBridgeBase
namespace Peanlib.FactorizationRangeGraphExact
open Peanlib.ScopeListSum Peanlib.DigitTelescopeExact Peanlib.LegendreExact Peanlib.FactorialFactorizationExact Peanlib.KummerExact Peanlib.KummerGraphExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev RangeStep (n l a b:Nat) := ∀ i x:Nat, NLt i l → Cell a b i x →
  NEx fun e => NEx fun y => NPair (NFac n i e)
    (NPair (PGraph i e y) (Cell a b (i+1) (x*y)))
abbrev RangeGraph (n l c:Nat) := NEx fun a => NEx fun b => NPair (Cell a b 0 1)
  (NPair (Cell a b l c) (RangeStep n l a b))
abbrev RangeLaw := NPair
  (∀ n k x c:Nat, NLe k n → CGraph n k x → RangeGraph x (n+1) c → c=x)
  (∀ n l c:Nat, (n=0 → False) → NLt n l → RangeGraph n l c → c=n)

theorem cleanPrimeFromGraph (p:Nat) (h:NPr p):cleanPrime p :=
  (KummerVal.MathlibView.primeIff p).mp ((KummerVal.Compare.nPrimeIff p).mp h)

theorem scalarFactorGraph (n p:Nat) : NFac n p (scalarFactor n p) := by
  intro reject
  apply reject
  · intro np
    have hp:=cleanPrimeFromGraph p np
    exact (KummerVal.ValuationView.nValIff powTotal p n _).mpr ((scalarFactorEq n p hp).trans (valUnified p n))
  · intro no
    unfold scalarFactor
    exact if_neg (fun hp=>no (primeGraph p hp))

def rangeScan (n:Nat):Nat→Nat
  | 0=>1
  | i+1=>rangeScan n i*Nat.pow i (scalarFactor n i)

def fullRangeProd (n l:Nat):Nat := prodNat ((List.range l).map (fun i=>Nat.pow i (scalarFactor n i)))

theorem prodAppend (a b:List Nat):prodNat (a++b)=prodNat a*prodNat b := by
  induction a with
  | nil=>exact (Nat.one_mul _).symm
  | cons x xs ih=>
    change x*prodNat (xs++b)=(x*prodNat xs)*prodNat b
    exact (congrArg (x*·) ih).trans (mulAssoc _ _ _).symm

theorem rangeScanEq (n l:Nat):rangeScan n l=fullRangeProd n l := by
  induction l with
  | zero=>rfl
  | succ l ih=>
    change rangeScan n l*Nat.pow l (scalarFactor n l)=prodNat ((List.range (l+1)).map (fun i=>Nat.pow i (scalarFactor n i)))
    unfold fullRangeProd at ih
    rw [ih,rangeCF (l+1),rangeSnocCF 0 l,Nat.zero_add,mapAppend,prodAppend,← rangeCF l]
    change prodNat ((List.range l).map (fun i=>Nat.pow i (scalarFactor n i)))*Nat.pow l (scalarFactor n l)=
      prodNat ((List.range l).map (fun i=>Nat.pow i (scalarFactor n i)))*(Nat.pow l (scalarFactor n l)*1)
    exact congrArg (_*·) (Nat.mul_one _).symm

theorem rangeStepLaw (n l a b:Nat) (tab:Table a b (l+1) (rangeScan n)):RangeStep n l a b := by
  intro i x hi hx reject
  have live := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
  have next := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
  have ex := cellUnique hx (tab i old)
  cases ex
  apply reject (scalarFactor n i); intro r1
  apply r1 (Nat.pow i (scalarFactor n i)); intro r2
  apply r2 (scalarFactorGraph n i); intro r3
  exact r3 (powAt i (scalarFactor n i)) (tab (i+1) next)

theorem rangeGraphTotal (n l:Nat):RangeGraph n l (rangeScan n l) := by
  intro reject
  apply tableExists appendLaw (rangeScan n) (l+1)
  intro a ha; apply ha; intro b tab
  apply reject a; intro r1; apply r1 b; intro r2
  apply r2 (firstCell tab); intro r3
  exact r3 (lastCell tab) (rangeStepLaw n l a b tab)

theorem chooseProdGraph (claim:RangeLaw) (n k:Nat) (h:k≤n) :
    fullRangeProd (chooseNat n k) (n+1)=chooseNat n k := by
  apply Decidable.byContradiction
  intro bad
  apply claim; intro chooseLaw _
  exact bad ((rangeScanEq (chooseNat n k) (n+1)).symm.trans (
    chooseLaw n k (chooseNat n k) (rangeScan (chooseNat n k) (n+1)) ((nLeIff _ _).mpr h)
      (chooseGraph n k) (rangeGraphTotal (chooseNat n k) (n+1))))

theorem allProdGraph (claim:RangeLaw) (n l:Nat) (hn:n≠0) (hl:n<l):fullRangeProd n l=n := by
  apply Decidable.byContradiction
  intro bad
  apply claim; intro _ allLaw
  exact bad ((rangeScanEq n l).symm.trans (allLaw n l (rangeScan n l) hn ((nLtIff _ _).mpr hl) (rangeGraphTotal n l)))

def primeFlag (p:Nat):Bool := @decide (cleanPrime p) (primeDecision p)
def filteredRangeProd (n l:Nat):Nat := prodNat (((List.range l).filter primeFlag).map (fun p=>Nat.pow p (cleanVal p n)))

theorem scalarProdFilter (n:Nat) (l:List Nat) :
    prodNat (l.map (fun p=>Nat.pow p (scalarFactor n p))) = prodNat ((l.filter primeFlag).map (fun p=>Nat.pow p (cleanVal p n))) := by
  induction l with
  | nil=>rfl
  | cons p l ih=>
    let : Decidable (cleanPrime p):=primeDecision p
    by_cases hp:cleanPrime p
    · have hf:primeFlag p=true := decide_eq_true hp
      rw [filterConsTrue _ _ _ hf]
      change Nat.pow p (scalarFactor n p)*prodNat (l.map (fun p=>Nat.pow p (scalarFactor n p))) =
        Nat.pow p (cleanVal p n)*prodNat ((l.filter primeFlag).map (fun p=>Nat.pow p (cleanVal p n)))
      exact congrArg₂ Nat.mul (congrArg (Nat.pow p) (scalarFactorEq n p hp)) ih
    · have hf:primeFlag p=false := decide_eq_false hp
      rw [filterConsFalse _ _ _ hf]
      change Nat.pow p (scalarFactor n p)*prodNat (l.map (fun p=>Nat.pow p (scalarFactor n p))) =
        prodNat ((l.filter primeFlag).map (fun p=>Nat.pow p (cleanVal p n)))
      have e:scalarFactor n p=0 := if_neg hp
      rw [e]
      exact (Nat.one_mul _).trans ih

theorem primeProdGraph (claim:RangeLaw) (n l:Nat) (hn:n≠0) (hl:n<l):filteredRangeProd n l=n :=
  (scalarProdFilter n (List.range l)).symm.trans (allProdGraph claim n l hn hl)
end Peanlib.FactorizationRangeGraphExact
#print axioms Peanlib.FactorizationRangeGraphExact.scalarFactorGraph
#print axioms Peanlib.FactorizationRangeGraphExact.prodAppend
#print axioms Peanlib.FactorizationRangeGraphExact.rangeScanEq
#print axioms Peanlib.FactorizationRangeGraphExact.rangeStepLaw
#print axioms Peanlib.FactorizationRangeGraphExact.rangeGraphTotal
#print axioms Peanlib.FactorizationRangeGraphExact.chooseProdGraph
#print axioms Peanlib.FactorizationRangeGraphExact.allProdGraph
#print axioms Peanlib.FactorizationRangeGraphExact.scalarProdFilter
#print axioms Peanlib.FactorizationRangeGraphExact.primeProdGraph
