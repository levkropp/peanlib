import ChooseView
import PowerView
import Mathlib.Data.Nat.Choose.Lucas
namespace Peanlib.ChooseGcdHost
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.PrimorialChooseView Peanlib.FermatPowerView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

def rowFold (n : Nat) (l : List Nat) : Nat := List.foldr Nat.gcd 0 (List.map (chooseNat n) l)
def cleanRowGcd (n : Nat) : Nat := rowFold n (List.range' 1 (n-1))

theorem rangeMem (start len i : Nat) : (i ∈ List.range' start len) ↔ (start ≤ i ∧ i < start+len) := by
  induction len generalizing start with
  | zero =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.not_lt_of_ge h.1 h.2)
  | succ len ih =>
    change (i ∈ start :: List.range' (start+1) len) ↔ (start ≤ i ∧ i < start+len.succ)
    have es : (start+1)+len=start+len.succ := (Nat.succ_add start len).trans (Nat.add_succ start len).symm
    constructor
    · intro h; cases h with
      | head =>
        exact ⟨Nat.le_refl _,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le len)) i)⟩
      | tail _ h =>
        have hh := (ih (start+1)).mp h
        exact ⟨Nat.le_trans (Nat.le_succ start) hh.1,es ▸ hh.2⟩
    · intro h
      by_cases e : i=start
      · subst i; exact .head _
      · exact .tail _ ((ih (start+1)).mpr ⟨Nat.lt_of_le_of_ne h.1 (fun he=>e he.symm),es.symm ▸ h.2⟩)

theorem interior (n i : Nat) : (i ∈ List.range' 1 (n-1)) ↔ (0 < i ∧ i < n) := by
  cases n with
  | zero =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.not_lt_zero _ h.2)
  | succ n =>
    change (i ∈ List.range' 1 n) ↔ (0 < i ∧ i < n.succ)
    have e := rangeMem 1 n i
    rw [Nat.one_add] at e
    exact e

theorem foldEach (n : Nat) (l : List Nat) {i : Nat} (h : i∈l) : rowFold n l ∣ chooseNat n i := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    change Nat.gcd (chooseNat n a) (rowFold n l) ∣ chooseNat n i
    cases h with
    | head => exact (gcdGreatest _ _).1
    | tail _ hh => exact dvdComposes (gcdGreatest _ _).2.1 (ih hh)

theorem foldAll (n d : Nat) (l : List Nat) (h : ∀ i∈l,d∣chooseNat n i) : d∣rowFold n l := by
  induction l with
  | nil => exact ⟨0,(Nat.mul_zero _).symm⟩
  | cons a l ih =>
    change d∣Nat.gcd (chooseNat n a) (rowFold n l)
    exact (gcdGreatest _ _).2.2 d (h a (.head _)) (ih (fun i hi=>h i (.tail _ hi)))

theorem facValue {n z : Nat} (h : FacPA n z) : z=facNat n := by
  apply Decidable.byContradiction; intro deny
  apply h; intro a na; apply na; intro b all; apply all; intro first rest; apply rest; intro next last
  have row : ∀ i, i≤n → Cell a b i (facNat i) := by
    intro i; induction i with
    | zero=>intro _; exact first
    | succ i ih=>intro hi; have live : i<n := hi; exact next i _ ((nLtIff _ _).mpr live) (ih (Nat.le_of_lt live))
  exact deny (cellUnique last (row n (Nat.le_refl _)))

theorem chooseValue {n k z : Nat} (h : ChoosePA n k z) : z=chooseNat n k := by
  apply Decidable.byContradiction; intro deny
  apply h; intro outside inside
  by_cases le : k≤n
  · apply inside ((nLeIff _ _).mpr le)
    intro r nr; apply nr; intro x nx; apply nx; intro y ny; apply ny; intro w nw; apply nw
    intro er rest; apply rest; intro fx rest; apply rest; intro fy rest; apply rest; intro fw prod
    have ex := facValue fx; have ey := facValue fy; have ew := facValue fw
    have e' : facNat k*facNat r*z=facNat n := by rw [← ey,← ew,← ex]; exact prod
    exact deny (mulCancel (Nat.mul_pos (facPos k) (facPos r)) (e'.trans (facSplit n k r er).symm))
  · have hlt := Nat.lt_of_not_ge le
    exact deny ((outside ((nLtIff _ _).mpr hlt)).trans (chooseEmpty hlt).symm)

theorem powValue {a n z:Nat} (h:PowPA a n z) : z=Nat.pow a n := by
  apply Decidable.byContradiction; intro deny
  apply h; intro c cs; apply cs; intro d data; apply data; intro first rest; apply rest; intro next finish
  have row : ∀ i:Nat,i≤n→Cell c d i (Nat.pow a i) := by
    intro i; induction i with
    | zero=>intro _; exact first
    | succ i ih=>intro h; have live:i<n:=h; exact next i _ ((nLtIff _ _).mpr live) (ih (Nat.le_of_lt live))
  exact deny (cellUnique finish (row n (Nat.le_refl _)))

abbrev AllDiv (n d : Nat) := ∀ i z, NLt 0 i→NLt i n→ChoosePA n i z→DvdGraphPA d z
abbrev RowGcd (n g : Nat) := NPair (AllDiv n g) (∀ d,AllDiv n d→DvdGraphPA d g)
abbrev PrimePowPA (n : Nat) := NEx fun p=>NEx fun k=>NPair (PrimePA p) (NPair (NLt 0 k) (PowPA p k n))

theorem rowGcdValue (app : AppendLaw) (n : Nat) : RowGcd n (cleanRowGcd n) := by
  intro reject; apply reject
  · intro i z hi hn hchoose
    have mem := (interior n i).mpr ⟨(nLtIff _ _).mp hi,(nLtIff _ _).mp hn⟩
    exact (Peanlib.Compare.nDvdIff _ _).mpr ((chooseValue hchoose).symm ▸ foldEach n _ mem)
  · intro d all
    apply (Peanlib.Compare.nDvdIff _ _).mpr
    apply foldAll
    intro i mem
    have h := (interior n i).mp mem
    exact (Peanlib.Compare.nDvdIff _ _).mp (all i _ ((nLtIff _ _).mpr h.1) ((nLtIff _ _).mpr h.2) (chooseWitness app n i))
end Peanlib.ChooseGcdHost
#print axioms Peanlib.ChooseGcdHost.cleanRowGcd
#print axioms Peanlib.ChooseGcdHost.rowGcdValue
#print axioms Peanlib.ChooseGcdHost.chooseValue
#print axioms Peanlib.ChooseGcdHost.powValue
