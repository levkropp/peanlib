import GraphBridge
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Finite.Defs
import Lean.Util.CollectAxioms
namespace Peanlib.SemanticUpgrade.DivisorFold
open Peanlib.Compare
set_option linter.style.haveILetI false

def cleanTest (n i:Nat) : Bool := @decide (i ∣ n) (@decidable_of_decidable_of_iff (n%i=0) (i∣n) (inferInstance) (Peanlib.Compare.dvdMod i n).symm)
def weight (n i:Nat) : Nat := if cleanTest n i then i else 0
def foldVals (n:Nat) (l:List Nat) : Nat := List.foldr Nat.add 0 ((l.filter (cleanTest n)).map (fun i=>i))
def scan (n:Nat) (l:List Nat) : Nat := l.foldr (fun i a=>weight n i+a) 0

theorem foldScan (n:Nat) (l:List Nat) : foldVals n l=scan n l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    unfold foldVals scan at *
    change List.foldr Nat.add 0 ((match cleanTest n a with | true => a::List.filter (cleanTest n) l | false => List.filter (cleanTest n) l).map (fun i=>i)) = weight n a + List.foldr (fun i a=>weight n i+a) 0 l
    unfold weight
    cases h:cleanTest n a with
    | false=>
      change foldVals n l = 0+scan n l
      rw [Nat.zero_add]
      exact ih
    | true=>
      change a+foldVals n l = a+scan n l
      exact congrArg (fun t=>a+t) ih

def rangeScan (n s k:Nat) : Nat := scan n (List.range' s k)
theorem rangeGrow (n s k:Nat) : rangeScan n s (k+1)=rangeScan n s k+weight n (s+k) := by
  induction k generalizing s with
  | zero=>
    change weight n s+0 = 0+weight n (s+0)
    rw [Nat.add_zero,Nat.add_zero,Nat.zero_add]
  | succ k ih=>
    change weight n s + rangeScan n (s+1) (k+1)= (weight n s+rangeScan n (s+1) k)+weight n (s+(k+1))
    rw [ih]
    have e : (s+1)+k = s+(k+1) := (Nat.add_assoc s 1 k).trans (congrArg (fun x=>s+x) (Nat.add_comm 1 k))
    rw [e]
    exact (Nat.add_assoc _ _ _).symm

def cleanSum (n:Nat):Nat := foldVals n (List.range' 1 (n-1))
def scanPrefix (n i:Nat):Nat := rangeScan n 1 (i-1)
theorem cleanSumPrefix (n:Nat) : cleanSum n=scanPrefix n n := foldScan _ _

theorem testTrue {n i:Nat} (h:i∣n) : cleanTest n i=true := by
  unfold cleanTest
  exact decide_eq_true h

theorem testFalse {n i:Nat} (h:¬i∣n) : cleanTest n i=false := by
  unfold cleanTest
  exact decide_eq_false h

theorem prefixTake {n i:Nat} (hi:0<i) (hd:i∣n) : scanPrefix n (i+1)=scanPrefix n i+i := by
  cases i with
  | zero=>exact (Nat.not_lt_zero _ hi).elim
  | succ i=>
    change rangeScan n 1 (i+1)=rangeScan n 1 i+i.succ
    rw [rangeGrow,Nat.add_comm 1 i]
    unfold weight
    rw [if_pos (testTrue hd)]

theorem prefixSkip {n i:Nat} (h:¬(0<i ∧ i∣n)) : scanPrefix n (i+1)=scanPrefix n i := by
  cases i with
  | zero=>rfl
  | succ i=>
    change rangeScan n 1 (i+1)=rangeScan n 1 i
    rw [rangeGrow,Nat.add_comm 1 i]
    unfold weight
    have hf : cleanTest n i.succ=false := testFalse (fun d=>h ⟨Nat.succ_pos _,d⟩)
    rw [hf]
    exact Nat.add_zero _


abbrev Proper n i := nPair (nle 1 i) (nDvd i n)
abbrev AllStep n i x y := nPair (Proper n i→y=x+i) ((¬Proper n i)→y=x)
abbrev AllRule (n a b:Nat):Prop := ∀ i x y,nle i.succ n→nCell a b i x→nCell a b i.succ y→AllStep n i x y
abbrev AllTrace n t := nEx fun a=>nEx fun b=>nPair (nCell a b 0 0) (nPair (AllRule n a b) (nCell a b n t))
abbrev DeficientCode n := nEx fun t=>nPair (AllTrace n t) (nle t.succ n)
abbrev CodedInf := ∀ a:Nat,nEx fun p=>nPair (nle a.succ p) (DeficientCode p)
def cleanDeficient (n:Nat):Prop := cleanSum n<n

def read (a b i:Nat):Nat := a%cellMod b i

theorem readCellClean (a b i:Nat):nCell a b i (read a b i) := by
  intro reject
  apply reject ((nltIff _ _).mpr (Nat.mod_lt _ (Nat.zero_lt_succ _)))
  intro no
  apply no (a/cellMod b i)
  unfold read
  rw [Nat.mul_comm (a/cellMod b i)]
  exact (Peanlib.Compare.splitNat (Nat.zero_lt_succ _) a).symm

theorem properYes {n i:Nat}(hi:0<i)(hd:i∣n):Proper n i :=
  fun no=>no ((nltIff 0 i).mpr hi) ((nDvdIff i n).mpr hd)

theorem properNo {n i:Nat}(h:¬(0<i ∧ i∣n)):¬Proper n i :=
  fun p=>p (fun hp hd=>h ⟨(nltIff 0 i).mp hp,(nDvdIff i n).mp hd⟩)

theorem allTraceEqClean (n t:Nat) (trace:AllTrace n t):cleanSum n=t := by
  apply Decidable.byContradiction
  intro no
  apply trace
  intro a ha;apply ha;intro b both;apply both;intro ini tail;apply tail;intro law final
  have sumTrace : ∀ i,i≤n→scanPrefix n i=read a b i:=by
    intro i
    induction i with
    | zero=>intro _; exact singleCell ini (readCellClean a b 0)
    | succ i ih=>
      intro hi
      have st:=law i _ _ ((nltIff _ _).mpr hi) (readCellClean _ _ _) (readCellClean _ _ _)
      by_cases hp : 0<i
      · letI : Decidable (i∣n) := decidable_of_decidable_of_iff (Peanlib.Compare.dvdMod i n).symm
        by_cases hd : i∣n
        · rw [prefixTake hp hd,ih (Nat.le_trans (Nat.le_succ _) hi)]
          apply Decidable.byContradiction
          intro bad
          exact st (fun take _=>bad (take (properYes hp hd)).symm)
        · have hn : ¬(0<i∧i∣n):=fun q=>hd q.2
          rw [prefixSkip hn,ih (Nat.le_trans (Nat.le_succ _) hi)]
          apply Decidable.byContradiction
          intro bad
          exact st (fun _ skip=>bad (skip (properNo hn)).symm)
      · have hn : ¬(0<i∧i∣n):=fun q=>hp q.1
        rw [prefixSkip hn,ih (Nat.le_trans (Nat.le_succ _) hi)]
        apply Decidable.byContradiction
        intro bad
        exact st (fun _ skip=>bad (skip (properNo hn)).symm)
  exact no ((cleanSumPrefix n).trans ((sumTrace n (Nat.le_refl _)).trans (singleCell (readCellClean a b n) final)))

theorem codedToDeficientClean (n:Nat) (h:DeficientCode n):cleanDeficient n := by
  unfold cleanDeficient
  apply Decidable.byContradiction
  intro no
  apply h
  intro t ht;apply ht;intro trace bound
  apply no
  rw [allTraceEqClean n t trace]
  exact (nltIff _ _).mp bound

theorem boundFin : ∀ (n : Nat) (f : Fin n → Nat), ∃ b : Nat, ∀ i, f i ≤ b := by
  intro n
  induction n with
  | zero => intro f; exact ⟨0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro f
    let g : Fin n → Nat := fun j => f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self n)⟩
    obtain ⟨b,hb⟩ := ih g
    let top : Fin (n+1) := ⟨n, Nat.lt_succ_self n⟩
    refine ⟨b+f top, ?_⟩
    intro i
    by_cases hi : i.val < n
    · let j : Fin n := ⟨i.val,hi⟩
      have e : f i = g j := congrArg f (Fin.eq_of_val_eq rfl)
      exact e.symm ▸ Nat.le_trans (hb j) (Nat.le_add_right b (f top))
    · have e : i = top := Fin.eq_of_val_eq (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_lt hi))
      exact e.symm ▸ Nat.le_add_left (f top) b

theorem exactGiven (h:CodedInf) : ¬ Finite {n:Nat // cleanDeficient n} := by
  intro fin
  cases fin with
  | @intro n e =>
    obtain ⟨b,hb⟩ := boundFin n (fun i => (e.invFun i).val)
    apply h b
    intro p pp
    apply pp
    intro hgt hdef
    let w : {n:Nat // cleanDeficient n} := ⟨p,codedToDeficientClean p hdef⟩
    have eq : (e.invFun (e.toFun w)).val=p := congrArg (fun q=>q.val) (e.left_inv w)
    have hp : p≤b := Eq.mp (congrArg (fun t:Nat=>t≤b) eq) (hb (e.toFun w))
    exact Nat.not_lt_of_ge hp ((nltIff _ _).mp hgt)


abbrev cleanOdd (n:Nat) : Prop := ∃ a:Nat,n=2*a+1
abbrev cleanEven (n:Nat) : Prop := ∃ a:Nat,n=a+a
def cleanAbundant (n:Nat):Prop := n<cleanSum n
abbrev AbundantCode n := nEx fun t=>nPair (AllTrace n t) (nle n.succ t)

theorem codedToAbundantClean (n:Nat) (h:AbundantCode n):cleanAbundant n := by
  unfold cleanAbundant
  apply Decidable.byContradiction
  intro no
  apply h
  intro t ht;apply ht;intro trace bound
  apply no
  rw [allTraceEqClean n t trace]
  exact (nltIff _ _).mp bound

theorem finiteBound {P:Nat→Prop} (fin:Finite {n:Nat // P n}) : ∃ b:Nat, ∀ n, P n→n≤b := by
  cases fin with
  | @intro n e =>
    obtain ⟨b,hb⟩ := boundFin n (fun i => (e.invFun i).val)
    refine ⟨b,?_⟩
    intro p hp
    let w : {n:Nat // P n} := ⟨p,hp⟩
    have eq : (e.invFun (e.toFun w)).val=p := congrArg (fun q=>q.val) (e.left_inv w)
    exact Eq.mp (congrArg (fun t:Nat=>t≤b) eq) (hb (e.toFun w))

#print axioms cleanTest
#print axioms cleanSum
#print axioms cleanDeficient
#print axioms cleanAbundant
#print axioms cleanOdd
#print axioms cleanEven
#print axioms foldScan
#print axioms rangeGrow
#print axioms cleanSumPrefix
#print axioms prefixTake
#print axioms prefixSkip
#print axioms readCellClean
#print axioms allTraceEqClean
#print axioms codedToDeficientClean
#print axioms codedToAbundantClean
#print axioms boundFin
#print axioms finiteBound
#print axioms exactGiven
end Peanlib.SemanticUpgrade.DivisorFold