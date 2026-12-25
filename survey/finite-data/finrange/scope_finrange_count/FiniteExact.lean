import Mathlib.Data.List.FinRange
import Replay
namespace Peanlib.ScopeListSum

abbrev NEx (P : Nat → Prop) := (∀ x, P x → False) → False
abbrev NPair (P Q : Prop) := (P → Q → False) → False
abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)
abbrev NLt (x y : Nat) := NLe x.succ y
abbrev modulus (b i : Nat) := (i.succ*b).succ
abbrev Cell (a b i x : Nat) := NPair (NLt x (modulus b i)) (NEx fun q => a=q*modulus b i+x)
abbrev Table (a b n : Nat) (f : Nat → Nat) := ∀ i, NLt i n → Cell a b i (f i)
abbrev AppendLaw := ∀ a b n y : Nat, NEx fun c => NEx fun d => NPair (Cell c d n y)
    (∀ i x, NLt i n → Cell a b i x → Cell c d i x)

theorem nLeIff (x y : Nat) : NLe x y ↔ x≤y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y ↔ x<y := nLeIff _ _

theorem undo (x z : Nat) : x+z-x=z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih => exact (congrArg (fun a => a-x.succ) (Nat.succ_add x z)).trans ((Nat.succ_sub_succ (x+z) x).trans ih)

theorem readSub {a b z : Nat} (h : a+z=b) : z=b-a := (undo a z).symm.trans (congrArg (fun w => w-a) h)

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) : m*a+r < m*b+s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m*a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r<m) (hs : s<m) (he : m*a+r=m*b+s) : a=b ∧ r=s := by
  have e : a=b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (smaller h hs))
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (smaller h hr))
  subst b
  exact ⟨rfl,(readSub he).trans (undo _ _)⟩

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

def countBefore (t : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if i=t then countBefore t i+1 else countBefore t i

def idxBefore (t : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if i<t then idxBefore t i+1 else idxBefore t i

theorem finValEqClean {n : Nat} {x y : Fin n} (e : x.val=y.val) : x=y := by
  cases x with
  | mk x hx =>
    cases y with
    | mk y hy =>
      cases e
      rfl

theorem finBEqTrue {n : Nat} (x y : Fin n) (h : x.val=y.val) : (x==y)=true :=
  decide_eq_true (finValEqClean h)

theorem finBEqFalse {n : Nat} (x y : Fin n) (h : x.val≠y.val) : (x==y)=false :=
  decide_eq_false (fun e=>h (congrArg Fin.val e))

theorem countLoopFin (n k : Nat) (h : k≤n) (a : Fin n) (acc : List (Fin n)) (v : Nat) :
    List.countP.go (fun x=>x==a) (Fin.foldr.loop n (fun x l=>x::l) k h acc) v =
    List.countP.go (fun x=>x==a) acc (v+countBefore a.val k) := by
  induction k generalizing acc v with
  | zero => rfl
  | succ k ih =>
    let x : Fin n := ⟨k,h⟩
    change List.countP.go (fun x=>x==a) (Fin.foldr.loop n (fun x l=>x::l) k _ (x::acc)) v=_
    rw [ih (Nat.le_of_lt h) (x::acc) v]
    change (bif x==a then List.countP.go (fun x=>x==a) acc (v+countBefore a.val k+1) else List.countP.go (fun x=>x==a) acc (v+countBefore a.val k)) =
      List.countP.go (fun x=>x==a) acc (v+if k=a.val then countBefore a.val k+1 else countBefore a.val k)
    by_cases e : k=a.val
    · rw [finBEqTrue x a e,if_pos e,Nat.add_assoc]; rfl
    · rw [finBEqFalse x a e,if_neg e]; rfl

theorem finRangeCountEq {n : Nat} (a : Fin n) : List.count a (List.finRange n)=countBefore a.val n := by
  have h := countLoopFin n n (Nat.le_refl n) a [] 0
  exact h.trans (Nat.zero_add _)

theorem idxLoopFin (n k : Nat) (h : k≤n) (a : Fin n) (acc : List (Fin n)) (v : Nat) :
    List.findIdx.go (fun x=>x==a) (Fin.foldr.loop n (fun x l=>x::l) k h acc) v =
    if a.val<k then v+idxBefore a.val k else List.findIdx.go (fun x=>x==a) acc (v+idxBefore a.val k) := by
  induction k generalizing acc v with
  | zero =>
    rw [if_neg (Nat.not_lt_zero _)]
    rfl
  | succ k ih =>
    let x : Fin n := ⟨k,h⟩
    change List.findIdx.go (fun x=>x==a) (Fin.foldr.loop n (fun x l=>x::l) k _ (x::acc)) v =
      if a.val<k+1 then v+(if k<a.val then idxBefore a.val k+1 else idxBefore a.val k) else
      List.findIdx.go (fun x=>x==a) acc (v+if k<a.val then idxBefore a.val k+1 else idxBefore a.val k)
    rw [ih (Nat.le_of_lt h) (x::acc) v]
    by_cases lo : a.val<k
    · rw [if_pos lo,if_pos (Nat.lt_trans lo (Nat.lt_succ_self _)),if_neg (Nat.not_lt_of_ge (Nat.le_of_lt lo))]
    · rw [if_neg lo]
      change (bif x==a then v+idxBefore a.val k else List.findIdx.go (fun x=>x==a) acc (v+idxBefore a.val k+1))=_
      by_cases e : k=a.val
      · have e' : a.val<k+1 := e ▸ Nat.lt_succ_self k
        have ne : ¬ k<a.val := fun h=>Nat.lt_irrefl k (e.symm ▸ h)
        rw [finBEqTrue x a e,if_pos e',if_neg ne]; rfl
      · have kl : k<a.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt lo) e
        rw [finBEqFalse x a e,if_neg (Nat.not_lt_of_ge kl),if_pos kl,Nat.add_assoc]; rfl

theorem finRangeIdxEq {n : Nat} (a : Fin n) : List.idxOf a (List.finRange n)=idxBefore a.val n := by
  have h := idxLoopFin n n (Nat.le_refl n) a [] 0
  rw [if_pos a.isLt] at h
  exact h.trans (Nat.zero_add _)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev CountFinStep (a b n t : Nat) :=
  ∀ i x, NLt i n → Cell a b i x → NPair (i=t → Cell a b (i+1) (x+1)) (i≠t → Cell a b (i+1) x)

theorem countFinStepLaw {a b n t : Nat} (tf : Table a b (n+1) (countBefore t)) : CountFinStep a b n t := by
  intro i x hi hx no
  have il := (nLtIff _ _).mp hi
  have live := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
  have e := cellUnique hx (tf i live)
  cases e
  apply no
  · intro h
    have p := tf (i+1) fresh
    change Cell a b (i+1) (if i=t then countBefore t i+1 else countBefore t i) at p
    rw [if_pos h] at p
    exact p
  · intro h
    have p := tf (i+1) fresh
    change Cell a b (i+1) (if i=t then countBefore t i+1 else countBefore t i) at p
    rw [if_neg h] at p
    exact p

abbrev IdxFinStep (a b n t : Nat) :=
  ∀ i x, NLt i n → Cell a b i x → NPair (NLt i t → Cell a b (i+1) (x+1)) (NLe t i → Cell a b (i+1) x)

theorem idxFinStepLaw {a b n t : Nat} (tf : Table a b (n+1) (idxBefore t)) : IdxFinStep a b n t := by
  intro i x hi hx no
  have il := (nLtIff _ _).mp hi
  have live := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
  have e := cellUnique hx (tf i live)
  cases e
  apply no
  · intro h
    have p := tf (i+1) fresh
    change Cell a b (i+1) (if i<t then idxBefore t i+1 else idxBefore t i) at p
    rw [if_pos ((nLtIff _ _).mp h)] at p
    exact p
  · intro h
    have p := tf (i+1) fresh
    change Cell a b (i+1) (if i<t then idxBefore t i+1 else idxBefore t i) at p
    rw [if_neg (Nat.not_lt_of_ge ((nLeIff _ _).mp h))] at p
    exact p

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem finrange_exact_count : ∀ {n : Nat} (a : Fin n), List.count a (List.finRange n)=1 := by
  intro n a
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  let f := countBefore a.val
  apply tableExists app f (n+1)
  intro c no
  apply no
  intro d tf
  have result := claim c d n a.val (f n) ((nLtIff _ _).mpr a.isLt)
    (tf 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))) (tf n ((nLtIff _ _).mpr (Nat.lt_succ_self _))) (countFinStepLaw tf)
  exact bad ((finRangeCountEq a).trans result)
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.finrange_exact_count
