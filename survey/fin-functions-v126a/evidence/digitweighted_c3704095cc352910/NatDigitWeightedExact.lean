import FinTableBase
import Mathlib.Data.Nat.Digits.Lemmas
namespace Peanlib.NatDigitWeightedExact
open Peanlib.FinTableBase
set_option linter.unusedVariables false
abbrev UnshiftLaw:=∀ n k:Nat,NLt (k+1) (n+1)→NLt k n
abbrev WeightLaw:=∀ a b p t:Nat,a*(p*b)+b*t=b*(a*p+t)
abbrev Cert:=NPair UnshiftLaw WeightLaw
theorem unshift (c:Cert):UnshiftLaw:=fun n k h no=>c (fun law _=>law n k h no)
theorem weightLaw (c:Cert) (a b p t:Nat):a*(p*b)+b*t=b*(a*p+t):=Decidable.byContradiction (fun no=>c (fun _ law=>no (law a b p t)))

theorem cleanMulAssoc (a b c:Nat):a*b*c=a*(b*c):=by
 induction c with
 | zero=>rfl
 | succ c ih=>rw [Nat.mul_succ,Nat.mul_succ b,Nat.mul_add,ih]
theorem cleanAddMul (a b c:Nat):(a+b)*c=a*c+b*c:=
 (Nat.mul_comm _ _).trans ((Nat.mul_add c a b).trans ((congrArg (fun x=>x+c*b) (Nat.mul_comm c a)).trans (congrArg (fun x=>a*c+x) (Nat.mul_comm c b))))
@[instance_reducible] def cleanSemiring : Semiring Nat where
 add := Nat.add
 add_assoc := Nat.add_assoc
 zero := 0
 zero_add := Nat.zero_add
 add_zero := Nat.add_zero
 nsmul := fun n x=>n*x
 nsmul_zero := Nat.zero_mul
 nsmul_succ := Nat.succ_mul
 add_comm := Nat.add_comm
 mul := Nat.mul
 mul_assoc := cleanMulAssoc
 one := 1
 one_mul := Nat.one_mul
 mul_one := Nat.mul_one
 npow := fun n x=>Nat.pow x n
 npow_zero := fun _=>rfl
 npow_succ := fun _ _=>rfl
 zero_mul := Nat.zero_mul
 mul_zero := Nat.mul_zero
 left_distrib := Nat.mul_add
 right_distrib := cleanAddMul
 natCast := id
 natCast_zero := rfl
 natCast_succ := fun _=>rfl

def hornerCF (b:Nat) (l:List Nat):Nat:=@Nat.ofDigits Nat cleanSemiring b l

def sumCF (l:List Nat):Nat:=l.foldr Nat.add 0

theorem appendLen {α:Type u} (l r:List α):(l++r).length=l.length+r.length:=by
 induction l with
 | nil=>exact (Nat.zero_add _).symm
 | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem appendAssoc {α:Type u} (l r s:List α):(l++r)++s=l++(r++s):=by
 induction l with
 | nil=>rfl
 | cons a l ih=>exact congrArg (List.cons a) ih

theorem appendNil {α:Type u} (l:List α):l++[]=l:=by
 induction l with
 | nil=>rfl
 | cons a l ih=>exact congrArg (List.cons a) ih

def mapIdxScan {α:Type u} {β:Type v} (f:Nat→α→β):Nat→List α→List β
 | _,[]=>[]
 | k,a::l=>f k a::mapIdxScan f (k+1) l

theorem mapIdxPush {α:Type u} (arr:Array α) (a:α):(arr.push a).toList=arr.toList++[a]:=by
 cases arr with
 | mk l=>
   change l.concat a=l++[a]
   induction l with
   | nil=>rfl
   | cons b l ih=>exact congrArg (List.cons b) ih

theorem mapIdxSize {α:Type u} (arr:Array α) (a:α):(arr.push a).size=arr.size+1:=by
 change (arr.push a).toList.length=arr.toList.length+1
 rw [mapIdxPush,appendLen];rfl

theorem mapIdxGo (c:Cert) {α:Type u} {β:Type v} (f:Nat→α→β) (n:Nat):
 ∀ (l:List α) (arr:Array β),l.length<n→List.mapIdx.go f l arr=arr.toList++mapIdxScan f arr.size l := by
 induction n with
 | zero=>intro l arr h;exact False.elim (Nat.not_lt_zero _ h)
 | succ n ih=>
   intro l arr h
   cases l with
   | nil=>exact (appendNil arr.toList).symm
   | cons a l=>
     have hl:l.length<n:=(nLtIff _ _).mp (unshift c n l.length ((nLtIff _ _).mpr h))
     change List.mapIdx.go f l (arr.push (f arr.size a))=arr.toList++(f arr.size a::mapIdxScan f (arr.size+1) l)
     rw [ih l _ hl,mapIdxPush,mapIdxSize,appendAssoc];rfl

theorem mapIdxEq (c:Cert) {α:Type u} {β:Type v} (f:Nat→α→β) (l:List α):List.mapIdx f l=mapIdxScan f 0 l:=mapIdxGo c f (l.length+1) l #[] (Nat.lt_succ_self _)

theorem rangePrimeAppend (k n:Nat):List.range' k (n+1) = List.range' k n++[k+n] := by
 induction n generalizing k with
 | zero=>exact congrArg (fun x=>[x]) (Nat.add_zero k).symm
 | succ n ih=>
   change k::List.range' (k+1) (n+1)=k::(List.range' (k+1) n++[k+(n+1)])
   exact congrArg (List.cons k) ((ih (k+1)).trans (congrArg (fun x=>List.range' (k+1) n++[x]) ((Nat.succ_add k n).trans (Nat.add_succ k n).symm)))

theorem rangeLoopView (n:Nat) (acc:List Nat):List.range.loop n acc=List.range' 0 n++acc := by
 induction n generalizing acc with
 | zero=>rfl
 | succ n ih=>
   change List.range.loop n (n::acc)=List.range' 0 (n+1)++acc
   rw [ih,rangePrimeAppend,Nat.zero_add,appendAssoc];rfl

theorem rangeView (n:Nat):List.range n=List.range' 0 n:=(rangeLoopView n []).trans (appendNil _)

theorem zipIdx {α:Type u} {β:Type v} (f:Nat→α→β) (k:Nat) (l:List α):
 List.zipWith (fun a i=>f i a) l (List.range' k l.length)=mapIdxScan f k l := by
 induction l generalizing k with
 | nil=>rfl
 | cons a l ih=>exact congrArg (List.cons (f k a)) (ih (k+1))

theorem shiftIdx {α:Type u} {β:Type v} (f:Nat→α→β) (l:List α) (k:Nat):
 mapIdxScan (fun i a=>f (i+1) a) k l=mapIdxScan f (k+1) l := by
 induction l generalizing k with
 | nil=>rfl
 | cons a l ih=>exact congrArg (List.cons (f (k+1) a)) (ih (k+1))

def weighted (b k:Nat) (l:List Nat):Nat:=sumCF (mapIdxScan (fun i a=>a*Nat.pow b i) k l)

theorem weightedShift (c:Cert) (b k:Nat) (l:List Nat):weighted b (k+1) l=b*weighted b k l := by
 induction l generalizing k with
 | nil=>exact (Nat.mul_zero b).symm
 | cons a l ih=>
   change a*(Nat.pow b k*b)+weighted b (k+1+1) l=b*(a*Nat.pow b k+weighted b (k+1) l)
   rw [ih (k+1)]
   exact weightLaw c a b (Nat.pow b k) (weighted b (k+1) l)

theorem hornerWeighted (c:Cert) (b:Nat) (l:List Nat):hornerCF b l=weighted b 0 l := by
 induction l with
 | nil=>rfl
 | cons a l ih=>
   change a+b*hornerCF b l=a*1+weighted b 1 l
   rw [weightedShift c b 0 l,Nat.mul_one,ih]

theorem ofDigitsWeighted (c:Cert) (b:Nat) (l:List Nat):hornerCF b l=sumCF (List.mapIdx (fun i a=>a*Nat.pow b i) l) :=
 (hornerWeighted c b l).trans (congrArg sumCF (mapIdxEq c (fun i a=>a*Nat.pow b i) l)).symm

theorem zipWeighted (c:Cert) (b:Nat) (l:List Nat):
 sumCF (l.zipWith (fun a i:Nat=>a*Nat.pow b (i+1)) (List.range l.length))= b*sumCF (l.zipWith (fun a i:Nat=>a*Nat.pow b i) (List.range l.length)) := by
 rw [rangeView,zipIdx (fun i a:Nat=>a*Nat.pow b (i+1)),zipIdx (fun i a:Nat=>a*Nat.pow b i),shiftIdx (fun i a:Nat=>a*Nat.pow b i) l 0]
 exact weightedShift c b 0 l
end Peanlib.NatDigitWeightedExact
#print axioms Peanlib.NatDigitWeightedExact.unshift
#print axioms Peanlib.NatDigitWeightedExact.weightLaw
#print axioms Peanlib.NatDigitWeightedExact.cleanMulAssoc
#print axioms Peanlib.NatDigitWeightedExact.cleanAddMul
#print axioms Peanlib.NatDigitWeightedExact.cleanSemiring
#print axioms Peanlib.NatDigitWeightedExact.hornerCF
#print axioms Peanlib.NatDigitWeightedExact.sumCF
#print axioms Peanlib.NatDigitWeightedExact.appendLen
#print axioms Peanlib.NatDigitWeightedExact.appendAssoc
#print axioms Peanlib.NatDigitWeightedExact.appendNil
#print axioms Peanlib.NatDigitWeightedExact.mapIdxScan
#print axioms Peanlib.NatDigitWeightedExact.mapIdxPush
#print axioms Peanlib.NatDigitWeightedExact.mapIdxSize
#print axioms Peanlib.NatDigitWeightedExact.mapIdxGo
#print axioms Peanlib.NatDigitWeightedExact.mapIdxEq
#print axioms Peanlib.NatDigitWeightedExact.rangePrimeAppend
#print axioms Peanlib.NatDigitWeightedExact.rangeLoopView
#print axioms Peanlib.NatDigitWeightedExact.rangeView
#print axioms Peanlib.NatDigitWeightedExact.zipIdx
#print axioms Peanlib.NatDigitWeightedExact.shiftIdx
#print axioms Peanlib.NatDigitWeightedExact.weighted
#print axioms Peanlib.NatDigitWeightedExact.weightedShift
#print axioms Peanlib.NatDigitWeightedExact.hornerWeighted
#print axioms Peanlib.NatDigitWeightedExact.ofDigitsWeighted
#print axioms Peanlib.NatDigitWeightedExact.zipWeighted