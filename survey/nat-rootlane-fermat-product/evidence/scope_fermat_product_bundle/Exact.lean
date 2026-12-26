import GraphBridge
import Mathlib.NumberTheory.Fermat
namespace Peanlib.ScopeListSum
theorem cellUnique {a b i x y : Nat} (p : Cell a b i x) (q : Cell a b i y) : x=y := by
  apply Decidable.byContradiction
  intro ne
  apply p
  intro hx ex
  apply q
  intro hy ey
  apply ex
  intro u eu
  apply ey
  intro v ev
  have e : modulus b i*u+x=modulus b i*v+y := by
    rw [Nat.mul_comm (modulus b i) u,Nat.mul_comm (modulus b i) v]
    exact eu.symm.trans ev
  exact ne (splitUnique ((nLtIff _ _).mp hx) ((nLtIff _ _).mp hy) e).2

-- This is a double-negative existential, not a choice of a witness code.
-- The only extension primitive is the separately certified PA append law
-- bundled into the unconditional negative export of every scope target.
theorem tableExists (append : AppendLaw) (f : Nat → Nat) (n : Nat) :
    NEx fun a => NEx fun b => Table a b n f := by
  induction n with
  | zero =>
    intro no
    apply no 0
    intro no'
    apply no' 0
    intro i hi
    exact False.elim (Nat.not_lt_zero _ ((nLtIff _ _).mp hi))
  | succ n ih =>
    intro no
    apply ih
    intro a ax
    apply ax
    intro b old
    apply append a b n (f n)
    intro c cx
    apply cx
    intro d both
    apply both
    intro last keep
    apply no c
    intro no'
    apply no' d
    intro i hi
    by_cases e : i=n
    · exact e.symm ▸ last
    · have hi' : i<n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ((nLtIff _ _).mp hi)) e
      have live : NLt i n := (nLtIff _ _).mpr hi'
      exact keep i (f i) live (old i live)

def readNat : List Nat → Nat → Nat
  | [], _ => 0
  | x::_, 0 => x
  | _::l, i+1 => readNat l i

theorem readNatMem (l : List Nat) (i : Nat) (h : i<l.length) : readNat l i ∈ l := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih =>
    cases i with
    | zero => exact .head l
    | succ i => exact .tail a (ih i (Nat.lt_of_succ_lt_succ h))

def scan (l : List Nat) (v : Nat) : Nat → Nat
  | 0 => v
  | i+1 => scan l v i + readNat l i

theorem scanCons (a : Nat) (l : List Nat) (v i : Nat) : scan (a::l) v (i+1) = scan l (v+a) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t => t+readNat l i) ih

def sumNat (l : List Nat) : Nat := l.foldr Nat.add 0

theorem scanEnd (l : List Nat) (v : Nat) : scan l v l.length = v+sumNat l := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => exact (scanCons a l v l.length).trans ((ih (v+a)).trans (Nat.add_assoc v a (sumNat l)))

def constScan (a : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => constScan a i+a

theorem constScanEnd (a n : Nat) : constScan a n=sumNat (List.replicate n a) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun t => t+a) ih).trans (Nat.add_comm _ _)
end Peanlib.ScopeListSum



namespace Peanlib.ScopeListSum
def prodNat (l : List Nat) : Nat := l.foldr Nat.mul 1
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


end Peanlib.ScopeListSum
namespace Peanlib.FermatView
open Peanlib.Compare

def fermatVal (n : Nat) : Nat := Nat.pow 2 (Nat.pow 2 n)+1

abbrev FermatGraph (n f : Nat) :=
  nEx fun a => nEx fun p => nPair (nTrace (fun _ x=>x*2) n a)
    (nPair (nTrace (fun _ x=>x*2) a p) (f=p+1))

abbrev TotalPower : Prop := ∀ a n, nEx (nTrace (fun _ x=>x*a) n)

theorem powerTotal : TotalPower := by
  intro a n deny
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro total remaining
  exact total a n deny

theorem fermatGraph (n : Nat) : FermatGraph n (fermatVal n) := by
  intro no
  apply no (Nat.pow 2 n)
  intro no'
  apply no' (Nat.pow 2 (Nat.pow 2 n))
  intro deny
  apply deny ((nPowerIff powerTotal 2 n _).mpr rfl)
  intro deny'
  exact deny' ((nPowerIff powerTotal 2 (Nat.pow 2 n) _).mpr rfl) rfl

theorem squareView (u : Nat) : Nat.pow u 2=u*u :=
  congrArg (fun x=>x*u) (Nat.one_mul u)

end Peanlib.FermatView

namespace Peanlib.FermatView
open Peanlib.ScopeListSum

abbrev ProdGraph (n z : Nat) := NEx fun a => NEx fun c =>
  NPair (Cell a c 0 1) (NPair (∀ i x, NLt i n → Cell a c i x →
     NEx fun f => NPair (FermatGraph i f) (Cell a c (i+1) (f*x))) (Cell a c n z))

theorem appendTotal : AppendLaw := by
  intro a c n x deny
  apply Replay.exportedNegative
  intro app rest
  exact app a c n x deny

theorem productGraph (n : Nat) : ProdGraph n (rangeProd fermatVal n) := by
  let f := rangeProductScan fermatVal
  intro no
  apply tableExists appendTotal f (n+1)
  intro a na
  apply na
  intro c tf
  apply no a
  intro nc
  apply nc c
  intro reject
  apply reject (tf 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ n)))
  intro reject'
  apply reject'
  · intro i x hi hx nof
    have live := (nLtIff _ _).mp hi
    have e := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))))
    cases e
    apply nof (fermatVal i)
    intro wrong
    exact wrong (fermatGraph i) (tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ live)))
  · exact Eq.mp (congrArg (Cell a c n) (factRangeScan fermatVal n).symm) (tf n ((nLtIff _ _).mpr (Nat.lt_succ_self n)))

end Peanlib.FermatView


namespace Peanlib.FermatProductExact
open Peanlib.Compare Peanlib.FermatView Peanlib.ScopeListSum
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem exactProdAdd : ∀ n : Nat, fermatVal n=rangeProd fermatVal n+2 := by
  intro n
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro app rest1; apply rest1
  intro power rest2; apply rest2
  intro law rest3
  exact deny (law n (rangeProd fermatVal n) (fermatVal n) (productGraph n) (fermatGraph n))

theorem exactProdSub : ∀ n : Nat, rangeProd fermatVal n=fermatVal n-2 := by
  intro n
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro app rest1; apply rest1
  intro power rest2; apply rest2
  intro law rest3; apply rest3
  intro subLaw coprimeLaw
  exact deny (subLaw n (rangeProd fermatVal n) (fermatVal n) (fermatVal n-2) (productGraph n) (fermatGraph n) ((nsubIff _ _ _).mpr rfl))

theorem exactCoprime : ∀ {m n : Nat}, m≠n → Nat.Coprime (fermatVal m) (fermatVal n) := by
  intro m n H
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro app rest1; apply rest1
  intro power rest2; apply rest2
  intro law rest3; apply rest3
  intro subLaw coprimeLaw
  exact deny ((nCoprimeIff _ _).mp (coprimeLaw m n (fermatVal m) (fermatVal n) (rangeProd fermatVal m) (rangeProd fermatVal n) H (fermatGraph m) (fermatGraph n) (productGraph m) (productGraph n)))

theorem exactPairwise : ∀ {m n : Nat}, m≠n → Nat.Coprime (fermatVal m) (fermatVal n) := by
  intro m n H; exact exactCoprime H
end Peanlib.FermatProductExact
#print axioms Peanlib.FermatProductExact.exactProdAdd
#print axioms Peanlib.FermatProductExact.exactProdSub
#print axioms Peanlib.FermatProductExact.exactCoprime
#print axioms Peanlib.FermatProductExact.exactPairwise
