import FinTableBase
import ModListScalar
import Mathlib.Algebra.BigOperators.ModEq
namespace Peanlib.NatModList
open Peanlib.FinTableBase
def readNat : List Nat→Nat→Nat
  | [],_=>0
  | x::_,0=>x
  | _::l,i+1=>readNat l i
theorem readMem (l:List Nat) (i:Nat) (h:i<l.length) : readNat l i ∈ l := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih =>
    cases i with
    | zero => exact .head l
    | succ i => exact .tail a (ih i (Nat.lt_of_succ_lt_succ h))
def scan (op:Nat→Nat→Nat) (l:List Nat) (v:Nat) : Nat→Nat
  | 0=>v
  | i+1=>op (scan op l v i) (readNat l i)
theorem scanCons (op:Nat→Nat→Nat) (a:Nat) (l:List Nat) (v i:Nat) :
    scan op (a::l) v (i+1)=scan op l (op v a) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t=>op t (readNat l i)) ih
def sumNat (l:List Nat) := l.foldr Nat.add 0
def prodNat (l:List Nat) := l.foldr Nat.mul 1
theorem scanSumEnd (l:List Nat) (v:Nat) : scan Nat.add l v l.length=v+sumNat l := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => exact (scanCons Nat.add a l v l.length).trans ((ih (v+a)).trans (Nat.add_assoc v a (sumNat l)))
theorem mulAssoc (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ,Nat.mul_succ b,Nat.mul_add,ih]
theorem scanProdEnd (l:List Nat) (v:Nat) : scan Nat.mul l v l.length=v*prodNat l := by
  induction l generalizing v with
  | nil => exact (Nat.mul_one _).symm
  | cons a l ih => exact (scanCons Nat.mul a l v l.length).trans ((ih (v*a)).trans (mulAssoc v a (prodNat l)))
abbrev Steps (op:Nat→Nat→Nat) (a b c d n:Nat) := ∀ i x y,NLt i n→Cell a b i x→Cell c d i y→Cell c d (i+1) (op y x)
abbrev ModRel (m a b:Nat) := NEx (fun u=>NEx (fun v=>a+m*u=b+m*v))
abbrev ModFoldLaw (op:Nat→Nat→Nat) (start:Nat) := ∀ a b c d n m,Steps op a b c d n→Cell c d 0 start→
  (∀ i x,NLt i n→Cell a b i x→ModRel m x start)→∀ k y,NLe k n→Cell c d k y→ModRel m y start
abbrev Cert := NPair AppendLaw (NPair (ModFoldLaw Nat.add 0) (ModFoldLaw Nat.mul 1))
theorem append (cert:Cert) : AppendLaw := fun a b n y no=>cert (fun h _=>h a b n y no)
theorem sumLaw (cert:Cert) : ModFoldLaw Nat.add 0 :=
  fun a b c d n m st ini inp k y hk hy no=>cert (fun _ q=>q (fun law _=>law a b c d n m st ini inp k y hk hy no))
theorem prodLaw (cert:Cert) : ModFoldLaw Nat.mul 1 :=
  fun a b c d n m st ini inp k y hk hy no=>cert (fun _ q=>q (fun _ law=>law a b c d n m st ini inp k y hk hy no))
theorem stepCode (op:Nat→Nat→Nat) (l:List Nat) (start:Nat) {a b c d:Nat}
    (t:Table a b l.length (readNat l)) (u:Table c d (l.length+1) (scan op l start)) :
    Steps op a b c d l.length := by
  intro i x y hi hx hy
  have hi' := (nLtIff _ _).mp hi
  have ex := cellUnique hx (t i hi)
  have ey := cellUnique hy (u i ((nLtIff _ _).mpr (Nat.lt_trans hi' (Nat.lt_succ_self _))))
  exact Eq.mpr (congrArg (Cell c d (i+1)) (congrArg₂ op ey ex))
    (u (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ hi')))
theorem foldMod (cert:Cert) (op:Nat→Nat→Nat) (start m:Nat) (l:List Nat) (law:ModFoldLaw op start)
    (h:∀x∈l,Nat.ModEq m x start) : Nat.ModEq m (scan op l start l.length) start := by
  apply (Peanlib.Compare.nModEqIff m _ _).mp
  intro no
  apply tableExists (append cert) (readNat l) l.length
  intro a ha
  apply ha
  intro b t
  apply tableExists (append cert) (scan op l start) (l.length+1)
  intro c hc
  apply hc
  intro d u
  have input : ∀ i x,NLt i l.length→Cell a b i x→ModRel m x start := by
    intro i x hi hx
    have e := cellUnique hx (t i hi)
    exact Eq.mpr (congrArg (fun z=>ModRel m z start) e)
      ((Peanlib.Compare.nModEqIff m _ _).mpr (h _ (readMem l i ((nLtIff _ _).mp hi))))
  exact law a b c d l.length m (stepCode op l start t u) (u 0 ((nLtIff _ _).mpr (Nat.succ_pos _))) input
    l.length _ ((nLeIff _ _).mpr (Nat.le_refl _)) (u l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _))) no
theorem sumMod (cert:Cert) (m:Nat) (l:List Nat) (h:∀x∈l,Nat.ModEq m x 0) : Nat.ModEq m (sumNat l) 0 :=
  Eq.mp (congrArg (fun z=>Nat.ModEq m z 0) ((scanSumEnd l 0).trans (Nat.zero_add _))) (foldMod cert Nat.add 0 m l (sumLaw cert) h)
theorem prodMod (cert:Cert) (m:Nat) (l:List Nat) (h:∀x∈l,Nat.ModEq m x 1) : Nat.ModEq m (prodNat l) 1 :=
  Eq.mp (congrArg (fun z=>Nat.ModEq m z 1) ((scanProdEnd l 1).trans (Nat.one_mul _))) (foldMod cert Nat.mul 1 m l (prodLaw cert) h)
end Peanlib.NatModList
#print axioms Peanlib.NatModList.readMem
#print axioms Peanlib.NatModList.scanCons
#print axioms Peanlib.NatModList.sumNat
#print axioms Peanlib.NatModList.prodNat
#print axioms Peanlib.NatModList.scanSumEnd
#print axioms Peanlib.NatModList.scanProdEnd
#print axioms Peanlib.NatModList.append
#print axioms Peanlib.NatModList.sumLaw
#print axioms Peanlib.NatModList.prodLaw
#print axioms Peanlib.NatModList.stepCode
#print axioms Peanlib.NatModList.foldMod
#print axioms Peanlib.NatModList.sumMod
#print axioms Peanlib.NatModList.prodMod
