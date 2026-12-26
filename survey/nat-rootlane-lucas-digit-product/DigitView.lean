import LucasView
import PowerView
namespace Peanlib.LucasDigitView
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialChooseView Peanlib.FermatPowerView Peanlib.LucasView
abbrev digit (p n k i:Nat) := chooseNat (n/Nat.pow p i%p) (k/Nat.pow p i%p)
abbrev rangeN (f:Nat→Nat) (a:Nat) := prodNat ((List.range a).map f)
def rangeI (f:Nat→Nat) (a:Nat) := ((List.range a).map (fun i=>Int.ofNat (f i))).foldr Int.mul (Int.ofNat 1)
theorem appendAssoc (a b c:List Nat) : a++b++c=a++(b++c) := by
 induction a with
 | nil => rfl
 | cons x xs ih => exact congrArg (List.cons x) ih
theorem rangeLoop (n:Nat) (acc:List Nat) : List.range.loop n acc=List.range n++acc := by
 induction n generalizing acc with
 | zero => rfl
 | succ n ih =>
   change List.range.loop n (n::acc)=List.range.loop n [n]++acc
   exact (ih (n::acc)).trans ((appendAssoc (List.range n) [n] acc).symm.trans (congrArg (·++acc) (ih [n]).symm))
theorem rangeSnoc (n:Nat) : List.range (n+1)=List.range n++[n] := rangeLoop n [n]
theorem mapAppend (f:Nat→Nat) (a b:List Nat) : (a++b).map f=a.map f++b.map f := by
 induction a with
 | nil => rfl
 | cons x xs ih => exact congrArg (List.cons (f x)) ih
theorem prodAppend (a b:List Nat) : prodNat (a++b)=prodNat a*prodNat b := by
 induction a with
 | nil => exact (Nat.one_mul _).symm
 | cons x xs ih => exact (congrArg (x*·) ih).trans (Peanlib.Compare.mulAssoc _ _ _).symm
theorem rangeStep (f:Nat→Nat) (a:Nat) : rangeN f (a+1)=rangeN f a*f a := by
 change prodNat ((List.range (a+1)).map f)=prodNat ((List.range a).map f)*f a
 rw [rangeSnoc,mapAppend,prodAppend]
 exact congrArg (prodNat ((List.range a).map f)*·) (Nat.mul_one _)
theorem intProdNat (f:Nat→Nat) (l:List Nat) : ((l.map (fun i=>Int.ofNat (f i))).foldr Int.mul (Int.ofNat 1))=Int.ofNat (prodNat (l.map f)) := by
 induction l with
 | nil => rfl
 | cons n l ih => exact congrArg (Int.mul (Int.ofNat (f n))) ih
theorem rangeIValue (f:Nat→Nat) (a:Nat) : rangeI f a=Int.ofNat (rangeN f a) := intProdNat f (List.range a)
abbrev DigitTerm (p n k i z:Nat) := NEx fun w=>NEx fun q=>NEx fun t=>NEx fun r=>NEx fun s=>NPair (PowPA p i w) (NPair (QGraphPA n w q) (NPair (QGraphPA k w t) (NPair (RGraphPA q p r) (NPair (RGraphPA t p s) (ChoosePA r s z)))))
abbrev DigitProd (p n k a z:Nat) := NEx fun b=>NEx fun c=>NPair (Cell b c 0 1) (NPair (Cell b c a z) (∀ i:Nat,NLt i a→NEx fun x=>NEx fun y=>NPair (Cell b c i x) (NPair (DigitTerm p n k i y) (Cell b c (i+1) (x*y)))))
theorem digitTermValue (app:AppendLaw) (p n k i:Nat) : DigitTerm p n k i (digit p n k i) := by
 let w := Nat.pow p i
 let q := n/w
 let t := k/w
 let r := q%p
 let s := t%p
 intro no; apply no w; intro noQ; apply noQ q; intro noT; apply noT t; intro noR; apply noR r; intro noS; apply noS s
 intro k1; apply k1 (powerWitness app p i); intro k2; apply k2 (quotGraphPA n w); intro k3; apply k3 (quotGraphPA k w); intro k4; apply k4 (remGraphPA q p); intro k5; exact k5 (remGraphPA t p) (chooseWitness app r s)
theorem digitProdValue (app:AppendLaw) (p n k a:Nat) : DigitProd p n k a (rangeN (digit p n k) a) := by
 let f := digit p n k
 intro no; apply tableExists app (rangeN f) (a+1)
 intro b bx; apply bx; intro c tf
 apply no b; intro nc; apply nc c
 intro first; apply first (firstCell tf); intro rest; apply rest (lastCell tf)
 intro i hi deny
 have h := (nLtIff _ _).mp hi
 apply deny (rangeN f i); intro dy; apply dy (f i)
 intro k1; apply k1 (tf i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt h))); intro k2; apply k2 (digitTermValue app p n k i)
 rw [← rangeStep f i]
 exact tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h))
abbrev DigitLaw := ∀ p n k:Nat,PrimePA p→∀ a w q t z h f:Nat,PowPA p a w→QGraphPA n w q→QGraphPA k w t→ChoosePA n k z→ChoosePA q t h→DigitProd p n k a f→NMod p z (h*f)
end Peanlib.LucasDigitView
#print axioms Peanlib.LucasDigitView.rangeStep
#print axioms Peanlib.LucasDigitView.rangeIValue
#print axioms Peanlib.LucasDigitView.digitTermValue
#print axioms Peanlib.LucasDigitView.digitProdValue
