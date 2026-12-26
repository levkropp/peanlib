import Mathlib.Data.List.Lookmap
namespace Peanlib.LookmapClean
theorem appNil {α:Type u} (l:List α) : l++[]=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem appAssoc {α:Type u} (a b c:List α) : (a++b)++c=a++(b++c) := by induction a with | nil=>rfl | cons x a ih=>exact congrArg (List.cons x) ih
theorem concatAppend {α:Type u} (l:List α) (a:α) : l.concat a=l++[a] := by induction l with | nil=>rfl | cons b l ih=>exact congrArg (List.cons b) ih
theorem pushList {α:Type u} (xs:Array α) (a:α) : (xs.push a).toList=xs.toList++[a] := by cases xs with | mk l=>exact concatAppend l a
theorem takeStep {α:Type u} (l:List α) (i:Nat) (h:i<l.length) : l.take (i+1)=l.take i++[l[i]] := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons a) (ih i (Nat.lt_of_succ_lt_succ h))
theorem takeFull {α:Type u} (l:List α) : l.take l.length=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
-- Actual native foldrM has explicit index; all accumulator steps remain native, with no quotient axioms.
theorem foldNative {α:Type u} (xs:Array α) (i:Nat) (h:i≤xs.size) (l:List α) :
    Array.foldrM.fold (m:=Id) (fun a b=>a::b) xs 0 i h l=xs.toList.take i++l := by
  induction i generalizing l with
  | zero=>rfl
  | succ i ih=>
    have hi:i<xs.size:=Nat.lt_of_lt_of_le (Nat.lt_succ_self i) h
    change Array.foldrM.fold (m:=Id) (fun a b=>a::b) xs 0 i (Nat.le_of_lt hi) (xs[i]::l)=_
    rw [ih (Nat.le_of_lt hi)]
    have et:=takeStep xs.toList i (show i<xs.toList.length from hi)
    rw [et,Array.getElem_toList]
    exact (appAssoc (xs.toList.take i) [xs[i]] l).symm
theorem appendArray {α:Type u} (xs:Array α) (l:List α) : xs.toListAppend l=xs.toList++l := by
  unfold Array.toListAppend Array.foldr
  change Array.foldrM (m:=Id) (fun a b=>a::b) l xs xs.size 0=_
  unfold Array.foldrM
  rw [dif_pos (Nat.le_refl xs.size)]
  by_cases h:0<xs.size
  · rw [if_pos h]
    exact (foldNative xs xs.size (Nat.le_refl _) l).trans (congrArg (fun a=>a++l) (takeFull xs.toList))
  · rw [if_neg h]
    have e:xs.toList=[]:=by
      cases xs with
      | mk t=>cases t with | nil=>rfl | cons a t=>exact False.elim (h (Nat.succ_pos _))
    rw [e];rfl
def scan {α:Type u} (f:α→Option α) : List α→List α
  | []=>[]
  | a::l=>match f a with | none=>a::scan f l | some b=>b::l
theorem goScan {α:Type u} (f:α→Option α) (l:List α) (acc:Array α) : List.lookmap.go f l acc=acc.toList++scan f l := by
  induction l generalizing acc with
  | nil=>exact (appNil _).symm
  | cons a l ih=>
    rw [List.lookmap.go,scan]
    cases f a with
    | some b=>exact appendArray acc (b::l)
    | none=>
      change List.lookmap.go f l (acc.push a)=acc.toList++a::scan f l
      exact (ih (acc.push a)).trans ((congrArg (fun x=>x++scan f l) (pushList acc a)).trans (appAssoc acc.toList [a] (scan f l)))
theorem scanEq {α:Type u} (f:α→Option α) (l:List α) : l.lookmap f=scan f l := goScan f l #[]
theorem consSome {α:Type u} (f:α→Option α) (a b:α) (l:List α) (h:f a=some b) : (a::l).lookmap f=b::l := by
  rw [scanEq,scan,h]
theorem consNone {α:Type u} (f:α→Option α) (a:α) (l:List α) (h:f a=none) : (a::l).lookmap f=a::l.lookmap f := by
  rw [scanEq,scan,h];exact congrArg (List.cons a) (scanEq f l).symm
end Peanlib.LookmapClean
#print axioms Peanlib.LookmapClean.pushList
#print axioms Peanlib.LookmapClean.foldNative
#print axioms Peanlib.LookmapClean.appendArray
#print axioms Peanlib.LookmapClean.goScan
#print axioms Peanlib.LookmapClean.consSome
#print axioms Peanlib.LookmapClean.consNone
