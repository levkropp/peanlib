import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.BitIndices
import Mathlib.Algebra.BigOperators.Group.List.Basic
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

abbrev OffsetStep (a b c d n : Nat) := ∀ i x y, NLt i n → Cell a b i x → Cell c d i y →
  NEx fun p => NPair (Cell a b (i+1) (x+p)) (Cell c d (i+1) (y+p))

theorem withOffsetTables (append : AppendLaw) (l : List Nat) (h : Nat)
    (k : ∀ a b c d, Cell a b 0 h → Cell c d 0 0 → Cell a b l.length (scan l h l.length) →
      Cell c d l.length (scan l 0 l.length) → OffsetStep a b c d l.length → False) : False := by
  apply tableExists append (scan l h) (l.length+1)
  intro a na
  apply na
  intro b st
  apply tableExists append (scan l 0) (l.length+1)
  intro c nc
  apply nc
  intro d tt
  have first : Cell a b 0 h := st 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have first' : Cell c d 0 0 := tt 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have last := st l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have last' := tt l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have step : OffsetStep a b c d l.length := by
    intro i x y hi hx hy
    have live := (nLtIff _ _).mp hi
    have e := cellUnique hx (st i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))))
    have f := cellUnique hy (tt i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))))
    cases e
    cases f
    intro no
    apply no (readNat l i)
    intro reject
    exact reject (st (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ live))) (tt (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ live)))
  exact k a b c d first first' last last' step

def headNat (l : List Nat) : Nat := @List.headI Nat ⟨0⟩ l

theorem subZero {x y : Nat} (h : x≤y) : x-y=0 := by
  induction x generalizing y with
  | zero => exact Nat.zero_sub _
  | succ x ih =>
    cases y with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ y => exact (Nat.succ_sub_succ x y).trans (ih (Nat.le_of_succ_le_succ h))

theorem addSub {x y : Nat} (h : x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩ := Nat.le.dest h
  exact (congrArg (fun v => x+v) (readSub e)).symm.trans e

theorem subRead (x y z : Nat) (h : NPair (NLe y x → y+z=x) (NLe x y → z=0)) : z=x-y := by
  apply Decidable.byContradiction
  intro bad
  apply h
  intro lo hi
  cases Nat.le_total y x with
  | inl e => exact bad (readSub (lo ((nLeIff _ _).mpr e)))
  | inr e => exact bad ((hi ((nLeIff _ _).mpr e)).trans (subZero e).symm)

-- These division facts are proved directly from the pinned core recursion,
-- not its extensionality-bearing convenience lemmas.
theorem splitFuel (m : Nat) (hm : 0<m) (fuel n : Nat) (hn : n<fuel) :
    m * Nat.div.go m hm fuel n hn + Nat.modCore.go m hm fuel n hn = n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h : m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_ * _),Nat.add_assoc]
      exact (congrArg (fun r => m+r) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h,dif_neg h]; exact Nat.zero_add _

theorem splitCore {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact splitFuel m hm _ n _

theorem remSmall {m n : Nat} (h : n<m) : Nat.modCore n m=n := by
  have hm : 0<m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]

theorem splitNat {m : Nat} (hm : 0<m) (n : Nat) : m*(n/m)+n%m=n := by
  have e : n%m=Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h : m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (fun r => m*(n/m)+r) e).trans (splitCore hm n)

theorem remZero (n : Nat) : n%0=n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if 0≤n.succ then Nat.modCore n.succ 0 else n.succ)=n.succ
    unfold Nat.modCore
    rw [if_pos (Nat.zero_le _),dif_neg (Nat.not_lt_zero _)]

abbrev RGraph (n m r : Nat) := NPair (m=0 → r=n) (NLt 0 m → NPair (NLt r m) (NEx fun q => n=m*q+r))

theorem remGraph (n m : Nat) : RGraph n m (n%m) := by
  intro no
  apply no
  · intro e; cases e; exact remZero n
  · intro h reject
    have hp := (nLtIff _ _).mp h
    apply reject ((nLtIff _ _).mpr (Nat.mod_lt n hp))
    intro none
    exact none (n/m) (splitNat hp n).symm

theorem mapLen {α : Type u} {β : Type v} (f : α → β) (l : List α) : (l.map f).length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

theorem readMap (f : Nat → Nat) (l : List Nat) (i : Nat) (h : i<l.length) :
    readNat (l.map f) i=f (readNat l i) := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

def foldScan (op : Nat → Nat → Nat) (l : List Nat) (v : Nat) : Nat → Nat
  | 0 => v
  | i+1 => op (foldScan op l v i) (readNat l i)

theorem foldScanCons (op : Nat → Nat → Nat) (a : Nat) (l : List Nat) (v i : Nat) :
    foldScan op (a::l) v (i+1)=foldScan op l (op v a) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t => op t (readNat l i)) ih

theorem foldEndAdd (l : List Nat) (v : Nat) : foldScan Nat.add l v l.length=v+sumNat l := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => exact (foldScanCons Nat.add a l v l.length).trans ((ih (v+a)).trans (Nat.add_assoc v a (sumNat l)))

def prodNat (l : List Nat) : Nat := l.foldr Nat.mul 1

theorem mulAssoc (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ,Nat.mul_succ b,Nat.mul_add,ih]

theorem foldEndMul (l : List Nat) (v : Nat) : foldScan Nat.mul l v l.length=v*prodNat l := by
  induction l generalizing v with
  | nil => exact (Nat.mul_one v).symm
  | cons a l ih => exact (foldScanCons Nat.mul a l v l.length).trans ((ih (v*a)).trans (mulAssoc v a (prodNat l)))

abbrev ModStep (op : Nat → Nat → Nat) (a b c d n m : Nat) := ∀ i x y, NLt i n → Cell a b i x → Cell c d i y →
    NEx fun p => NEx fun q => NPair (RGraph p m q) (NPair (Cell a b (i+1) (op x p)) (Cell c d (i+1) (op y q)))

theorem withModTables (append : AppendLaw) (op : Nat → Nat → Nat) (l : List Nat) (v m : Nat)
    (k : ∀ a b c d, Cell a b 0 v → Cell c d 0 v → Cell a b l.length (foldScan op l v l.length) →
      Cell c d l.length (foldScan op (l.map (·%m)) v l.length) → ModStep op a b c d l.length m → False) : False := by
  let f := fun x : Nat => x%m
  let r := l.map f
  apply tableExists append (foldScan op l v) (l.length+1)
  intro a na
  apply na
  intro b st
  apply tableExists append (foldScan op r v) (l.length+1)
  intro c nc
  apply nc
  intro d tt
  have first : Cell a b 0 v := st 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have first' : Cell c d 0 v := tt 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have last := st l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have last' := tt l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have step : ModStep op a b c d l.length m := by
    intro i x y hi hx hy
    have live := (nLtIff _ _).mp hi
    have e := cellUnique hx (st i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))))
    have g := cellUnique hy (tt i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))))
    cases e
    cases g
    intro no
    apply no (readNat l i)
    intro none
    apply none ((readNat l i)%m)
    intro deny
    apply deny (remGraph (readNat l i) m)
    intro reject
    have hi' : NLt (i+1) (l.length+1) := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
    apply reject (st (i+1) hi')
    have er : readNat r i = readNat l i % m := readMap f l i live
    rw [← er]
    exact tt (i+1) hi'
  exact k a b c d first first' last last' step
end Peanlib.ScopeListSum



namespace Peanlib.ScopeListSum
abbrev RGraphPA (n m r : Nat) := NPair (m=0 → r=n) (NLt 0 m → NPair (NLt r m) (NEx fun q => m*q+r=n))

theorem remGraphPA (n m : Nat) : RGraphPA n m (n%m) := by
  intro no
  apply no
  · intro e; cases e; exact remZero n
  · intro h reject
    have hp := (nLtIff _ _).mp h
    apply reject ((nLtIff _ _).mpr (Nat.mod_lt n hp))
    intro none
    exact none (n/m) (splitNat hp n)

abbrev ModStepPA (op : Nat → Nat → Nat) (a b c d n m : Nat) := ∀ i x y, NLt i n → Cell a b i x → Cell c d i y →
    NEx fun p => NEx fun q => NPair (RGraphPA p m q) (NPair (Cell a b (i+1) (op x p)) (Cell c d (i+1) (op y q)))

theorem withModTablesPA (append : AppendLaw) (op : Nat → Nat → Nat) (l : List Nat) (v m : Nat)
    (k : ∀ a b c d, Cell a b 0 v → Cell c d 0 v → Cell a b l.length (foldScan op l v l.length) →
      Cell c d l.length (foldScan op (l.map (·%m)) v l.length) → ModStepPA op a b c d l.length m → False) : False := by
  let f := fun x : Nat => x%m
  let r := l.map f
  apply tableExists append (foldScan op l v) (l.length+1)
  intro a na
  apply na
  intro b st
  apply tableExists append (foldScan op r v) (l.length+1)
  intro c nc
  apply nc
  intro d tt
  have first : Cell a b 0 v := st 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have first' : Cell c d 0 v := tt 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have last := st l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have last' := tt l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have step : ModStepPA op a b c d l.length m := by
    intro i x y hi hx hy
    have live := (nLtIff _ _).mp hi
    have e := cellUnique hx (st i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))))
    have g := cellUnique hy (tt i ((nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))))
    cases e
    cases g
    intro no
    apply no (readNat l i)
    intro none
    apply none ((readNat l i)%m)
    intro deny
    apply deny (remGraphPA (readNat l i) m)
    intro reject
    have hi' : NLt (i+1) (l.length+1) := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
    apply reject (st (i+1) hi')
    have er : readNat r i = readNat l i % m := readMap f l i live
    rw [← er]
    exact tt (i+1) hi'
  exact k a b c d first first' last last' step
end Peanlib.ScopeListSum



namespace Peanlib.ScopeListSum
abbrev QGraphPA (n m q : Nat) := NPair (m=0 → q=0) (NLt 0 m → NEx fun r => NPair (NLt r m) (m*q+r=n))

theorem quotGraphPA (n m : Nat) : QGraphPA n m (n/m) := by
  intro reject
  apply reject
  · intro e; cases e; change Nat.div n 0 = 0; unfold Nat.div; rw [dif_neg (Nat.lt_irrefl 0)]
  · intro hp none
    have p := (nLtIff _ _).mp hp
    apply none (n%m)
    intro fail
    exact fail ((nLtIff _ _).mpr (Nat.mod_lt n p)) (splitNat p n)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem digitDecrease {b n : Nat} (hb : 2 ≤ b) (hn : 0<n) : n/b<n := by
  apply Nat.lt_of_not_ge
  intro h
  have bp : 0<b := Nat.lt_of_lt_of_le (by decide : 0<2) hb
  have split := splitNat bp n
  have qle : n+n ≤ n/b+n/b := Nat.add_le_add h h
  have dle : n/b+n/b ≤ b*(n/b) := by
    have a := Nat.mul_le_mul_right (n/b) hb
    rw [show 2*(n/b)=(n/b)+(n/b) from (Nat.succ_mul 1 _).trans (congrArg (fun x=>x+n/b) (Nat.one_mul _))] at a
    exact a
  have rle : b*(n/b) ≤ n := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq split)
  have bad := Nat.le_trans (Nat.le_trans qle dle) rle
  exact Nat.not_lt_of_ge bad ((Nat.add_zero n) ▸ Nat.add_lt_add_left hn n)

def cleanDigitStep (b : Nat) (hb : 2≤b) (n : Nat)
    (rec : (y : Nat) → InvImage (fun x y : Nat => x<y) (fun x : Nat=>x) y n → List Nat) : List Nat :=
  Nat.casesOn (motive := fun x : Nat => ((y : Nat) → InvImage (fun j k : Nat=>j<k) (fun t : Nat=>t) y x → List Nat) → List Nat) n
    (fun _ => []) (fun k r => (k+1)%b :: r ((k+1)/b) (digitDecrease hb (Nat.succ_pos k))) rec

def cleanDigitsAux (b : Nat) (hb : 2≤b) : Nat → List Nat :=
  WellFounded.Nat.fix (fun x : Nat => x) (cleanDigitStep b hb)

def cleanDigits : Nat → Nat → List Nat
  | 0 => Nat.digitsAux0
  | 1 => Nat.digitsAux1
  | b+2 => cleanDigitsAux (b+2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b)))

theorem digitGoCongr (b : Nat) (hb : 2≤b) (fuel1 fuel2 n : Nat)
    (h1 : n<fuel1) (h2 : n<fuel2) :
    WellFounded.Nat.fix.go (fun x : Nat=>x) (cleanDigitStep b hb) fuel1 n h1 =
    WellFounded.Nat.fix.go (fun x : Nat=>x) (cleanDigitStep b hb) fuel2 n h2 := by
  induction fuel1 generalizing fuel2 n with
  | zero => exact False.elim (Nat.not_lt_zero n h1)
  | succ f ih =>
    cases fuel2 with
    | zero => exact False.elim (Nat.not_lt_zero n h2)
    | succ g =>
      cases n with
      | zero => rfl
      | succ k =>
        have hq := digitDecrease hb (Nat.succ_pos k)
        exact congrArg (List.cons ((k+1)%b)) (ih g ((k+1)/b) (Nat.lt_of_lt_of_le hq (Nat.le_of_lt_succ h1)) (Nat.lt_of_lt_of_le hq (Nat.le_of_lt_succ h2)))

theorem digitsAuxFuel (b : Nat) (hb : 2≤b) (fuel n : Nat) (h : n<fuel) :
    cleanDigitsAux b hb n = WellFounded.Nat.fix.go (fun x : Nat=>x) (cleanDigitStep b hb) fuel n h := by
  unfold cleanDigitsAux WellFounded.Nat.fix
  exact digitGoCongr b hb _ _ _ _ _

theorem cleanDigitsAuxZero (b : Nat) (hb : 2≤b) : cleanDigitsAux b hb 0=[] := by
  exact (digitsAuxFuel b hb 1 0 (Nat.zero_lt_succ _)).trans rfl

theorem cleanDigitsAuxSucc (b : Nat) (hb : 2≤b) (k : Nat) :
    cleanDigitsAux b hb (k+1) = (k+1)%b :: cleanDigitsAux b hb ((k+1)/b) := by
  have h := digitsAuxFuel b hb (k+2) (k+1) (Nat.lt_succ_self _)
  exact h.trans (congrArg (List.cons ((k+1)%b))
    (digitsAuxFuel b hb (k+1) ((k+1)/b) (digitDecrease hb (Nat.succ_pos k))).symm)

theorem cleanDigitsZero (b : Nat) : cleanDigits b 0=[] := by
  cases b with
  | zero => rfl
  | succ b =>
    cases b with
    | zero => rfl
    | succ b => exact cleanDigitsAuxZero (b+2) _

theorem cleanDigitsStepEq {b n : Nat} (hb : 2≤b) (hn : 0<n) :
    cleanDigits b n = n%b :: cleanDigits b (n/b) := by
  cases b with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hb)
  | succ b =>
    cases b with
    | zero => exact False.elim (Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ hb))
    | succ b =>
      cases n with
      | zero => exact False.elim (Nat.not_lt_zero _ hn)
      | succ n => exact cleanDigitsAuxSucc (b+2) _ n

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev NatPS := PSigma (fun _ : Nat => Nat)

def bitPairMeasure (p : NatPS) : Nat := PSigma.casesOn p (fun n _=>n)

def cleanBitwiseStep (f : Bool→Bool→Bool) (p : NatPS)
    (rec : (q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat) : Nat :=
  PSigma.casesOn (motive := fun p : NatPS => ((q : NatPS) → InvImage (fun x y : Nat=>x<y) bitPairMeasure q p → Nat)→Nat) p
    (fun n m r =>
      if h : n=0 then
        if _h' : f false true=true then m else 0
      else if _h' : m=0 then
        if _h'' : f true false=true then n else 0
      else
        let n' := n/2
        let m' := m/2
        let b1 := n%2=1
        let b2 := m%2=1
        let val := r ⟨n',m'⟩ (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero h))
        if _h'' : f (decide b1) (decide b2)=true then val+val+1 else val+val) rec

def cleanNatBitwise (f : Bool→Bool→Bool) (n m : Nat) : Nat :=
  WellFounded.Nat.fix bitPairMeasure (cleanBitwiseStep f) ⟨n,m⟩

def cleanLand (n m : Nat) : Nat := cleanNatBitwise and n m

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

def logFuel : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,n => bif Nat.ble 2 n then (logFuel k (n/2)).succ else 0

theorem logFuelCongr (f g n : Nat) (hf : n≤f) (hg : n≤g) : logFuel f n=logFuel g n := by
  induction f generalizing g n with
  | zero =>
    cases n with
    | zero => cases g <;> rfl
    | succ n => exact False.elim (Nat.not_succ_le_zero _ hf)
  | succ f ih =>
    cases g with
    | zero =>
      cases n with
      | zero => rfl
      | succ n => exact False.elim (Nat.not_succ_le_zero _ hg)
    | succ g =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
          have qlt := digitDecrease (Nat.le_refl 2) (Nat.succ_pos n.succ)
          exact congrArg Nat.succ (ih g ((n+2)/2) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le qlt hf)) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le qlt hg)))

theorem logFuelCore (f n : Nat) :
    logFuel f n = Nat.rec (motive:=fun _=>Nat→Nat) (fun _=>0) (fun _ ih n=>Bool.rec 0 (ih (n/2)).succ (Nat.ble 2 n)) f n := by
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    change (bif Nat.ble 2 n then (logFuel f (n/2)).succ else 0) =
      Bool.rec 0 ((Nat.rec (motive:=fun _=>Nat→Nat) (fun _=>0) (fun _ ih n=>Bool.rec 0 (ih (n/2)).succ (Nat.ble 2 n)) f (n/2)).succ) (Nat.ble 2 n)
    rw [ih]
    cases Nat.ble 2 n <;> rfl

theorem logFuelEq (n : Nat) : logFuel n n=Nat.log2 n := logFuelCore n n

theorem log2TwoStepClean (n : Nat) : Nat.log2 (n+2)=Nat.log2 ((n+2)/2)+1 := by
  have qlt := digitDecrease (Nat.le_refl 2) (Nat.succ_pos n.succ)
  have eqf := logFuelCongr (n+1) ((n+2)/2) ((n+2)/2) (Nat.le_of_lt_succ qlt) (Nat.le_refl _)
  exact (logFuelEq (n+2)).symm.trans (congrArg Nat.succ (eqf.trans (logFuelEq ((n+2)/2))))

def bitMeasure (n : Nat) : Nat := if n=0 then 0 else n.log2.succ

theorem bitMeasureDecrease (n : Nat) (h : n≠0) : bitMeasure (n>>>1)<bitMeasure n := by
  cases n with
  | zero => exact False.elim (h rfl)
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      have hs : n+2≠0 := fun h=>by cases h
      have log := log2TwoStepClean n
      change bitMeasure ((n+2)/2)<bitMeasure (n+2)
      unfold bitMeasure
      rw [if_neg hs,log]
      by_cases q : (n+2)/2=0
      · rw [if_pos q]; exact Nat.zero_lt_succ _
      · rw [if_neg q]; exact Nat.lt_succ_self _

def cleanBitIndexStep (n : Nat) (rec : (y : Nat) → InvImage (fun x y : Nat=>x<y) bitMeasure y n → List Nat) : List Nat :=
  if h : n=0 then [] else
    let l := rec (n>>>1) (bitMeasureDecrease n h)
    Bool.casesOn (cleanLand 1 n != 0) (l.map (·+1)) (0::l.map (·+1))

def cleanBitIndices : Nat→List Nat := WellFounded.Nat.fix bitMeasure cleanBitIndexStep

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem cleanLandOne (n : Nat) : cleanLand 1 n =
    if _h : n=0 then 0 else if _h' : (decide (n%2=1) : Bool)=true then 1 else 0 := rfl

theorem cleanLandEven (n : Nat) (e : n%2=0) : cleanLand 1 n=0 := by
  rw [cleanLandOne]
  by_cases z : n=0
  · rw [dif_pos z]
  · rw [dif_neg z,e]
    rfl

theorem cleanLandOdd (n : Nat) (e : n%2=1) : cleanLand 1 n=1 := by
  have nz : n≠0 := by
    intro h
    cases h
    exact Nat.noConfusion e
  rw [cleanLandOne,dif_neg nz,e]
  rfl

theorem bitGoSucc (fuel n : Nat) (h : bitMeasure n<fuel+1) :
    WellFounded.Nat.fix.go bitMeasure cleanBitIndexStep (fuel+1) n h =
    if nz : n=0 then [] else
      let l := WellFounded.Nat.fix.go bitMeasure cleanBitIndexStep fuel (n>>>1)
        (Nat.lt_of_lt_of_le (bitMeasureDecrease n nz) (Nat.le_of_lt_succ h))
      Bool.casesOn (cleanLand 1 n != 0) (l.map (·+1)) (0::l.map (·+1)) := rfl

theorem bitGoCongr (f g n : Nat) (hf : bitMeasure n<f) (hg : bitMeasure n<g) :
    WellFounded.Nat.fix.go bitMeasure cleanBitIndexStep f n hf =
    WellFounded.Nat.fix.go bitMeasure cleanBitIndexStep g n hg := by
  induction f generalizing g n with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ f ih =>
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero _ hg)
    | succ g =>
      rw [bitGoSucc,bitGoSucc]
      by_cases nz : n=0
      · rw [dif_pos nz,dif_pos nz]
      · rw [dif_neg nz,dif_neg nz]
        exact congrArg (fun l : List Nat => Bool.casesOn (motive:=fun _=>List Nat) (cleanLand 1 n != 0) (l.map (·+1)) (0::l.map (·+1)))
          (ih g (n>>>1) (Nat.lt_of_lt_of_le (bitMeasureDecrease n nz) (Nat.le_of_lt_succ hf))
            (Nat.lt_of_lt_of_le (bitMeasureDecrease n nz) (Nat.le_of_lt_succ hg)))

theorem bitIndicesFuel (fuel n : Nat) (h : bitMeasure n<fuel) :
    cleanBitIndices n = WellFounded.Nat.fix.go bitMeasure cleanBitIndexStep fuel n h := by
  unfold cleanBitIndices WellFounded.Nat.fix
  exact bitGoCongr _ _ _ _ _

theorem bitIndicesZeroClean : cleanBitIndices 0=[] :=
  (bitIndicesFuel 1 0 (Nat.zero_lt_succ _)).trans rfl

theorem bitIndicesStepClean (n : Nat) (h : n≠0) :
    cleanBitIndices n = Bool.casesOn (cleanLand 1 n != 0) ((cleanBitIndices (n>>>1)).map (·+1))
      (0::(cleanBitIndices (n>>>1)).map (·+1)) := by
  have e := bitIndicesFuel (bitMeasure n+1) n (Nat.lt_succ_self _)
  rw [bitGoSucc,dif_neg h] at e
  exact e.trans (congrArg (fun l : List Nat=>Bool.casesOn (motive:=fun _=>List Nat) (cleanLand 1 n != 0) (l.map (·+1)) (0::l.map (·+1)))
    (bitIndicesFuel (bitMeasure n) (n>>>1) (bitMeasureDecrease n h)).symm)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem cleanMulAssoc (a b c : Nat) : a*b*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ,Nat.mul_succ b,Nat.mul_add,ih]

theorem cleanAddMul (a b c : Nat) : (a+b)*c=a*c+b*c :=
  (Nat.mul_comm _ _).trans ((Nat.mul_add c a b).trans
    ((congrArg (fun x => x+c*b) (Nat.mul_comm c a)).trans (congrArg (fun x => a*c+x) (Nat.mul_comm c b))))

@[instance_reducible] def cleanSemiring : Semiring Nat where
  add := Nat.add
  add_assoc := Nat.add_assoc
  zero := 0
  zero_add := Nat.zero_add
  add_zero := Nat.add_zero
  nsmul := fun n x => n*x
  nsmul_zero := Nat.zero_mul
  nsmul_succ := Nat.succ_mul
  add_comm := Nat.add_comm
  mul := Nat.mul
  mul_assoc := cleanMulAssoc
  one := 1
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  npow := fun n x => Nat.pow x n
  npow_zero := fun _x => rfl
  npow_succ := fun _n _x => rfl
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  left_distrib := Nat.mul_add
  right_distrib := cleanAddMul
  natCast := id
  natCast_zero := rfl
  natCast_succ := fun _n => rfl

def hornerNat (b : Nat) (l : List Nat) : Nat := @Nat.ofDigits Nat cleanSemiring b l



def hornerInit (b : Nat) (l : List Nat) (v : Nat) : Nat := l.foldr (fun d x => d+b*x) v

theorem hornerInitZero (b : Nat) (l : List Nat) : hornerInit b l 0 = hornerNat b l := by
  induction l with
  | nil => rfl
  | cons d l ih => exact congrArg (fun t => d+b*t) ih

theorem hornerAppendInit (b : Nat) (l r : List Nat) : hornerNat b (l++r) = hornerInit b l (hornerNat b r) := by
  induction l with
  | nil => rfl
  | cons d l ih => exact congrArg (fun t => d+b*t) ih

theorem hornerSingleton (b d : Nat) : hornerNat b [d] = d := Nat.add_zero d

theorem appendLen {α : Type u} (l r : List α) : (l++r).length = l.length+r.length := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem appendAssoc {α : Type u} (l r s : List α) : (l++r)++s=l++(r++s) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem reverseAuxAppend {α : Type u} (l r : List α) : l.reverseAux r = l.reverseAux []++r := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    change l.reverseAux (a::r)=l.reverseAux [a]++r
    exact (ih (a::r)).trans ((appendAssoc (l.reverseAux []) [a] r).symm.trans (congrArg (fun t=>t++r) (ih [a]).symm))

theorem reverseCons {α : Type u} (a : α) (l : List α) : (a::l).reverse=l.reverse++[a] := reverseAuxAppend l [a]

theorem reverseLen {α : Type u} (l : List α) : l.reverse.length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [reverseCons,appendLen]
    exact congrArg Nat.succ ih

theorem readAppendLeft (l r : List Nat) (i : Nat) (h : i<l.length) : readNat (l++r) i=readNat l i := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem readAppendLast (l : List Nat) (a : Nat) : readNat (l++[a]) l.length=a := by
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

theorem scanPrefix (op : Nat → Nat → Nat) (l r : List Nat) (v i : Nat) (h : i≤l.length) :
    foldScan op (l++r) v i = foldScan op l v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h' : i<l.length := h
    exact (congrArg (fun t=>op t (readNat (l++r) i)) (ih (Nat.le_of_lt h'))).trans
      (congrArg (op (foldScan op l v i)) (readAppendLeft l r i h'))

theorem revScanEnd (op : Nat → Nat → Nat) (l : List Nat) (v : Nat) :
    foldScan op l.reverse v l.length = l.foldr (fun d x=>op x d) v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [reverseCons]
    change op (foldScan op (l.reverse++[a]) v l.length) (readNat (l.reverse++[a]) l.length)=op (l.foldr (fun d x=>op x d) v) a
    have h : l.length≤l.reverse.length := (reverseLen l).symm ▸ Nat.le_refl l.length
    have p := scanPrefix op l.reverse [a] v l.length h
    have q : readNat (l.reverse++[a]) l.length=a := reverseLen l ▸ readAppendLast l.reverse a
    exact (congrArg (fun t=>op t (readNat (l.reverse++[a]) l.length)) (p.trans ih)).trans
      (congrArg (op (l.foldr (fun d x=>op x d) v)) q)

abbrev hStep (b : Nat) (v d : Nat) : Nat := d+b*v
abbrev hornerScan (b : Nat) (l : List Nat) (v : Nat) (i : Nat) : Nat := foldScan (hStep b) l.reverse v i

theorem hornerScanEnd (b : Nat) (l : List Nat) : hornerScan b l 0 l.length = hornerNat b l :=
  (revScanEnd (hStep b) l 0).trans (hornerInitZero b l)

theorem hornerOffsetEnd (b : Nat) (l r : List Nat) : hornerScan b l (hornerNat b r) l.length = hornerNat b (l++r) :=
  (revScanEnd (hStep b) l (hornerNat b r)).trans (hornerAppendInit b l r).symm

theorem mapAppend {α : Type u} {β : Type v} (f : α → β) (l r : List α) : (l++r).map f = l.map f++r.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (f a)) ih

theorem reverseMap {α : Type u} {β : Type v} (f : α → β) (l : List α) : (l.map f).reverse = l.reverse.map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (f a::l.map f).reverse=(a::l).reverse.map f
    rw [reverseCons,reverseCons,mapAppend,ih]
    rfl

theorem replicateAppendOne {α : Type u} (a : α) (n : Nat) : List.replicate n a++[a]=List.replicate (n+1) a := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons a) ih

theorem reverseReplicate {α : Type u} (a : α) (n : Nat) : (List.replicate n a).reverse=List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (a::List.replicate n a).reverse=a::List.replicate n a
    rw [reverseCons,ih]
    exact replicateAppendOne a n

theorem readZeroReplicate (n i : Nat) : readNat (List.replicate n 0) i=0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem memAppend {α : Type u} {x : α} (l r : List α) (h : x∈l++r) : x∈l ∨ x∈r := by
  induction l with
  | nil => exact Or.inr h
  | cons a l ih =>
    cases h with
    | head _ => exact Or.inl (.head l)
    | tail _ h => exact (ih h).elim (fun h=>.inl (.tail a h)) Or.inr

theorem memReverse {α : Type u} {x : α} (l : List α) (h : x∈l.reverse) : x∈l := by
  induction l with
  | nil => exact h
  | cons a l ih =>
    rw [reverseCons] at h
    cases memAppend l.reverse [a] h with
    | inl h => exact .tail a (ih h)
    | inr h => cases h with
      | head _ => exact .head l
      | tail _ h => cases h

theorem readReverseMem (l : List Nat) (i : Nat) (h : i<l.length) : readNat l.reverse i∈l :=
  memReverse l (readNatMem l.reverse i ((reverseLen l).symm ▸ h))

-- Generic continuation of two or three finite tables. No actual choice of
-- beta code is made: only the audited negative append law is consumed.
theorem withTwoTables (append : AppendLaw) (n : Nat) (f g : Nat → Nat)
    (k : ∀ a b c d, Table a b (n+1) f → Table c d (n+1) g → False) : False := by
  apply tableExists append f (n+1)
  intro a ax; apply ax; intro b tf
  apply tableExists append g (n+1)
  intro c cx; apply cx; intro d tg
  exact k a b c d tf tg

theorem withThreeTables (append : AppendLaw) (n : Nat) (f g h : Nat → Nat)
    (k : ∀ a b c d e w, Table a b (n+1) f → Table c d (n+1) g → Table e w (n+1) h → False) : False := by
  apply withTwoTables append n f g
  intro a b c d tf tg
  apply tableExists append h (n+1)
  intro e ex; apply ex; intro w th
  exact k a b c d e w tf tg th

theorem firstCell {a b n : Nat} {f : Nat → Nat} (t : Table a b (n+1) f) : Cell a b 0 (f 0) :=
  t 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))

theorem lastCell {a b n : Nat} {f : Nat → Nat} (t : Table a b (n+1) f) : Cell a b n (f n) :=
  t n ((nLtIff _ _).mpr (Nat.lt_succ_self _))

abbrev Joint1Zero (F : Nat → Nat → Nat) (a b n : Nat) := ∀ i x, NLt i n → Cell a b i x →
    NEx fun d => NPair (d=0) (Cell a b (i+1) (F x d))
abbrev Joint2 (F G : Nat → Nat → Nat) (a b c d n : Nat) := ∀ i x y, NLt i n → Cell a b i x → Cell c d i y →
    NEx fun w => NPair (Cell a b (i+1) (F x w)) (Cell c d (i+1) (G y w))
abbrev Joint3 (F G H : Nat → Nat → Nat) (a b c d e w n : Nat) := ∀ i x y z, NLt i n → Cell a b i x → Cell c d i y → Cell e w i z →
    NEx fun u => NPair (Cell a b (i+1) (F x u)) (NPair (Cell c d (i+1) (G y u)) (Cell e w (i+1) (H z u)))
abbrev Joint2Bound (F G : Nat → Nat → Nat) (a b c d n m : Nat) := ∀ i x y, NLt i n → Cell a b i x → Cell c d i y →
    NEx fun u => NPair (NLt u m) (NPair (Cell a b (i+1) (F x u)) (Cell c d (i+1) (G y u)))

theorem joint1Law {F : Nat → Nat → Nat} {a b n : Nat} {f δ : Nat → Nat} (tf : Table a b (n+1) f)
    (rf : ∀ i, i<n → f (i+1)=F (f i) (δ i)) (rz : ∀ i, i<n → δ i=0) : Joint1Zero F a b n := by
  intro i x hi hx no
  have il := (nLtIff _ _).mp hi
  have old : NLt i (n+1) := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
  have nextLive : NLt (i+1) (n+1) := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
  have ex := cellUnique hx (tf i old)
  cases ex
  apply no (δ i)
  intro reject
  exact reject (rz i il) (rf i il ▸ tf (i+1) nextLive)

theorem joint2Law {F G : Nat → Nat → Nat} {a b c d n : Nat} {f g δ : Nat → Nat}
    (tf : Table a b (n+1) f) (tg : Table c d (n+1) g)
    (rf : ∀ i, i<n → f (i+1)=F (f i) (δ i)) (rg : ∀ i, i<n → g (i+1)=G (g i) (δ i)) : Joint2 F G a b c d n := by
  intro i x y hi hx hy no
  have il := (nLtIff _ _).mp hi
  have old : NLt i (n+1) := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
  have nextLive : NLt (i+1) (n+1) := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
  have ex := cellUnique hx (tf i old); have ey := cellUnique hy (tg i old)
  cases ex; cases ey
  apply no (δ i)
  intro reject
  exact reject (rf i il ▸ tf (i+1) nextLive) (rg i il ▸ tg (i+1) nextLive)

theorem joint3Law {F G H : Nat → Nat → Nat} {a b c d e w n : Nat} {f g h δ : Nat → Nat}
    (tf : Table a b (n+1) f) (tg : Table c d (n+1) g) (th : Table e w (n+1) h)
    (rf : ∀ i, i<n → f (i+1)=F (f i) (δ i)) (rg : ∀ i, i<n → g (i+1)=G (g i) (δ i))
    (rh : ∀ i, i<n → h (i+1)=H (h i) (δ i)) : Joint3 F G H a b c d e w n := by
  intro i x y z hi hx hy hz no
  have il := (nLtIff _ _).mp hi
  have old : NLt i (n+1) := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
  have nextLive : NLt (i+1) (n+1) := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
  have ex := cellUnique hx (tf i old); have ey := cellUnique hy (tg i old); have ez := cellUnique hz (th i old)
  cases ex; cases ey; cases ez
  apply no (δ i)
  intro reject
  apply reject (rf i il ▸ tf (i+1) nextLive)
  intro reject'
  exact reject' (rg i il ▸ tg (i+1) nextLive) (rh i il ▸ th (i+1) nextLive)

theorem joint2BoundLaw {F G : Nat → Nat → Nat} {a b c d n m : Nat} {f g δ : Nat → Nat}
    (tf : Table a b (n+1) f) (tg : Table c d (n+1) g)
    (rf : ∀ i, i<n → f (i+1)=F (f i) (δ i)) (rg : ∀ i, i<n → g (i+1)=G (g i) (δ i))
    (rb : ∀ i, i<n → δ i<m) : Joint2Bound F G a b c d n m := by
  intro i x y hi hx hy no
  have il := (nLtIff _ _).mp hi
  have old : NLt i (n+1) := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
  have nextLive : NLt (i+1) (n+1) := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
  have ex := cellUnique hx (tf i old); have ey := cellUnique hy (tg i old)
  cases ex; cases ey
  apply no (δ i)
  intro reject
  apply reject ((nLtIff _ _).mpr (rb i il))
  intro reject'
  exact reject' (rf i il ▸ tf (i+1) nextLive) (rg i il ▸ tg (i+1) nextLive)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev AffineLaw := ∀ a b c d e w n base tail x y z : Nat,
  Cell a b 0 tail → Cell c d 0 0 → Cell e w 0 1 → Cell a b n x → Cell c d n y → Cell e w n z →
  Joint3 (hStep base) (hStep base) (fun p _ => p*base) a b c d e w n → x=y+z*tail
abbrev ZeroOffsetLaw := ∀ a b c d e w n base x y z : Nat,
  Cell a b 0 0 → Cell c d 0 0 → Cell e w 0 1 → Cell a b n x → Cell c d n y → Cell e w n z →
  Joint3 (hStep base) (hStep base) (fun p _ => p*base) a b c d e w n → x=y
abbrev ZeroHornerLaw := ∀ a b n base x : Nat,
  Cell a b 0 0 → Cell a b n x → Joint1Zero (hStep base) a b n → x=0

theorem affineValue (append : AppendLaw) (claim : AffineLaw) (base : Nat) (l r : List Nat) :
    hornerNat base (l++r) = hornerNat base l + Nat.pow base l.length * hornerNat base r := by
  apply Decidable.byContradiction
  intro bad
  let t := hornerNat base r
  let f := hornerScan base l t
  let g := hornerScan base l 0
  let h := fun i => Nat.pow base i
  let δ := readNat l.reverse
  apply withThreeTables append l.length f g h
  intro a b c d e w tf tg th
  have step := joint3Law (F:=hStep base) (G:=hStep base) (H:=fun p _=>p*base) (δ:=δ) tf tg th (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
  have p := claim a b c d e w l.length base t (f l.length) (g l.length) (h l.length)
    (firstCell tf) (firstCell tg) (firstCell th) (lastCell tf) (lastCell tg) (lastCell th) step
  have e1 := hornerOffsetEnd base l r
  have e2 := hornerScanEnd base l
  exact bad (e1.symm.trans (p.trans (congrArg (fun x=>x+Nat.pow base l.length*t) e2)))

theorem zeroOffsetValue (append : AppendLaw) (claim : ZeroOffsetLaw) (base : Nat) (l r : List Nat)
    (hz : hornerNat base r=0) : hornerNat base (l++r) = hornerNat base l := by
  apply Decidable.byContradiction
  intro bad
  let f := hornerScan base l 0
  let h := fun i => Nat.pow base i
  let δ := readNat l.reverse
  apply withThreeTables append l.length f f h
  intro a b c d e w tf tg th
  have step := joint3Law (F:=hStep base) (G:=hStep base) (H:=fun p _=>p*base) (δ:=δ) tf tg th (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
  have p := claim a b c d e w l.length base (f l.length) (f l.length) (h l.length)
    (firstCell tf) (firstCell tg) (firstCell th) (lastCell tf) (lastCell tg) (lastCell th) step
  have e1 : f l.length = hornerNat base (l++r) := by
    have q := hornerOffsetEnd base l r
    rw [hz] at q
    exact q
  have e2 := hornerScanEnd base l
  exact bad (e1.symm.trans (p.trans e2))

theorem replicateZeroValue (append : AppendLaw) (claim : ZeroHornerLaw) (base k : Nat) :
    hornerNat base (List.replicate k 0) = 0 := by
  apply Decidable.byContradiction
  intro bad
  let l := List.replicate k 0
  let f := hornerScan base l 0
  let δ := readNat l.reverse
  apply tableExists append f (l.length+1)
  intro a ax
  apply ax
  intro b tf
  have rz : ∀ i, i<l.length → δ i=0 := by
    intro i hi
    change readNat (List.replicate k 0).reverse i=0
    rw [reverseReplicate]
    exact readZeroReplicate k i
  have step := joint1Law (F:=hStep base) (δ:=δ) tf (fun _ _=>rfl) rz
  have p := claim a b l.length base (f l.length) (firstCell tf) (lastCell tf) step
  exact bad ((hornerScanEnd base l).symm.trans p)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

def quotientScan (b n : Nat) : Nat → Nat
  | 0 => n
  | i+1 => quotientScan b n i / b

theorem quotientShift (b n i : Nat) : quotientScan b n (i+1)=quotientScan b (n/b) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t => t/b) ih

theorem quotientEnd (b n : Nat) (hb : 2≤b) : quotientScan b n (cleanDigits b n).length=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [cleanDigitsZero]; rfl
    | succ n =>
      rw [cleanDigitsStepEq hb (Nat.succ_pos n)]
      change quotientScan b (n+1) ((cleanDigits b ((n+1)/b)).length+1)=0
      exact (quotientShift b (n+1) _).trans (ih _ (digitDecrease hb (Nat.succ_pos n)))

theorem quotientDigit (b n : Nat) (hb : 2≤b) (i : Nat) (hi : i<(cleanDigits b n).length) :
    readNat (cleanDigits b n) i=quotientScan b n i % b := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    cases n with
    | zero =>
      rw [cleanDigitsZero] at hi
      exact False.elim (Nat.not_lt_zero _ hi)
    | succ n =>
      rw [cleanDigitsStepEq hb (Nat.succ_pos n)] at hi ⊢
      cases i with
      | zero => rfl
      | succ i =>
        exact (ih _ (digitDecrease hb (Nat.succ_pos n)) i (Nat.lt_of_succ_lt_succ hi)).trans
          (congrArg (fun t=>t%b) (quotientShift b (n+1) i)).symm

theorem readReverseIndex (l : List Nat) (i j : Nat) (h : i+j+1=l.length) :
    readNat l.reverse i=readNat l j := by
  induction l generalizing i j with
  | nil => exact False.elim (Nat.noConfusion h)
  | cons x l ih =>
    cases j with
    | zero =>
      have e : i=l.length := Nat.succ.inj h
      rw [reverseCons,e]
      exact reverseLen l ▸ readAppendLast l.reverse x
    | succ j =>
      rw [reverseCons]
      have e : i+j+1=l.length := Nat.succ.inj (h.trans rfl)
      have live : i<l.reverse.length := (reverseLen l).symm ▸
        (e ▸ Nat.lt_of_le_of_lt (Nat.le_add_right i j) (Nat.lt_succ_self (i+j)))
      exact (readAppendLeft l.reverse [x] i live).trans (ih i j e)

theorem subIndex (l i : Nat) (h : i<l) : l-i=(l-(i+1))+1 := by
  have e := addSub h
  have f : i+((l-(i+1))+1)=l :=
    (Nat.add_succ i _).trans ((Nat.succ_add i _).symm.trans e)
  exact (readSub f).symm
theorem readRevSub (l : List Nat) (i : Nat) (h : i<l.length) :
    readNat l.reverse i = readNat l (l.length-(i+1)) := by
  apply readReverseIndex
  exact (Nat.add_succ i _).symm.trans ((Nat.succ_add i _).symm.trans (addSub h))

abbrev QuotientReverseStep (b a c d e l : Nat) :=
  ∀ i x y, NLt i l → Cell a c i x → Cell d e i y →
    NEx fun dig => NEx fun next => NPair (QGraphPA next b y) (NPair (RGraphPA next b dig)
       (NPair (Cell a c (i+1) (dig+b*x)) (Cell d e (i+1) next)))

theorem reverseQuotientStepLaw (b n : Nat) (hb : 2≤b) (a c d e : Nat)
  (tf : Table a c ((cleanDigits b n).length+1) (hornerScan b (cleanDigits b n) 0))
  (tg : Table d e ((cleanDigits b n).length+1) (fun i=>quotientScan b n ((cleanDigits b n).length-i))) :
  QuotientReverseStep b a c d e (cleanDigits b n).length := by
  let l := cleanDigits b n
  let f := hornerScan b l 0
  let g := fun i=>quotientScan b n (l.length-i)
  intro i x y hi hx hy no
  have live := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
  have ex := cellUnique hx (tf i old)
  have ey := cellUnique hy (tg i old)
  cases ex
  cases ey
  apply no (readNat l.reverse i)
  intro deny
  apply deny (g (i+1))
  intro reject
  have hq : g i = g (i+1)/b := congrArg (quotientScan b n) (subIndex _ _ live)
  have jlive : l.length-(i+1)<l.length := by
    have sum := addSub live
    have hlt := Nat.add_lt_add_left (Nat.zero_lt_succ i) (l.length-(i+1))
    rw [Nat.add_zero] at hlt
    exact Nat.lt_of_lt_of_le hlt (Nat.le_of_eq ((Nat.add_comm (l.length-(i+1)) (i+1)).trans sum))
  have hm : readNat l.reverse i = g (i+1)%b :=
    (readRevSub l i live).trans (quotientDigit b n hb _ jlive) 
  apply reject (Eq.mpr (congrArg (QGraphPA (g (i+1)) b) hq) (quotGraphPA (g (i+1)) b))
  intro reject'
  apply reject' (Eq.mpr (congrArg (RGraphPA (g (i+1)) b) hm) (remGraphPA (g (i+1)) b))
  intro reject''
  exact reject'' (tf (i+1) fresh) (tg (i+1) fresh)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem lenReplicateNat (n x : Nat) : (List.replicate n x).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem readReplicateLive (n x i : Nat) (h : i<n) : readNat (List.replicate n x) i=x := by
  induction n generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem unaryStepLaw {a c n : Nat} (tf : Table a c (n+1) (hornerScan 1 (List.replicate n 1) 0)) :
    ∀ i x, NLt i n → Cell a c i x → Cell a c (i+1) (1+1*x) := by
  intro i x hi hx
  have live := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
  have e := cellUnique hx (tf i old)
  cases e
  have r : readNat (List.replicate n 1).reverse i=1 := by
    rw [reverseReplicate]
    exact readReplicateLive n 1 i live
  have p := tf (i+1) fresh
  change Cell a c (i+1) (readNat (List.replicate n 1).reverse i+1*hornerScan 1 (List.replicate n 1) 0 i) at p
  rw [r] at p
  exact p

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev ReverseQuotientLaw := ∀ a c d e l b x y : Nat,
    Cell a c 0 0 → Cell d e 0 0 → Cell a c l x → Cell d e l y →
    QuotientReverseStep b a c d e l → x=y

abbrev UnaryDigitLaw := ∀ a c n x : Nat, Cell a c 0 0 → Cell a c n x →
    (∀ i y, NLt i n → Cell a c i y → Cell a c (i+1) (1+1*y)) → x=n

abbrev ZeroDigitLaw := ∀ x : Nat, x+0*0=x

theorem inverseValue (app : AppendLaw) (trace : ReverseQuotientLaw) (unary : UnaryDigitLaw)
    (zeroCase : ZeroDigitLaw) (b n : Nat) : hornerNat b (cleanDigits b n)=n := by
  apply Decidable.byContradiction
  intro bad
  cases b with
  | zero =>
    cases n with
    | zero => exact bad rfl
    | succ n => exact bad (zeroCase (n+1))
  | succ b =>
    cases b with
    | zero =>
      let l := List.replicate n 1
      let f := hornerScan 1 l 0
      apply tableExists app f (n+1)
      intro a no
      apply no
      intro c tf
      have ts := unaryStepLaw tf
      have result := unary a c n (f n) (firstCell tf) (lastCell tf) ts
      have p : f n=hornerNat 1 l := (congrArg f (lenReplicateNat n 1).symm).trans (hornerScanEnd 1 l)
      exact bad (p.symm.trans result)
    | succ b =>
      let p := b+2
      have hp : 2≤p := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b))
      let l := cleanDigits p n
      let f := hornerScan p l 0
      let g := fun i=>quotientScan p n (l.length-i)
      apply withTwoTables app l.length f g
      intro a c d e tf tg
      have g0 : g 0=0 := quotientEnd p n hp
      have gn : g l.length=n := congrArg (quotientScan p n) (Nat.sub_self l.length)
      have st := firstCell tg
      have en := lastCell tg
      have res := trace a c d e l.length p (f l.length) (g l.length) (firstCell tf) (Eq.mp (congrArg (Cell d e 0) g0) st) (lastCell tf) en (reverseQuotientStepLaw p n hp a c d e tf tg)
      exact bad ((hornerScanEnd p l).symm.trans (res.trans gn))
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev SumScaleTwoLaw := ∀ a b c d n x y : Nat,
   Cell a b 0 0 → Cell c d 0 0 → Cell a b n x → Cell c d n y →
   Joint2 (fun x d=>d+x) (fun y d=>2*d+y) a b c d n → y=2*x

theorem sumScaleTwoValue (app : AppendLaw) (claim : SumScaleTwoLaw) (l : List Nat) :
    sumNat (l.map (2*·))=2*sumNat l := by
  apply Decidable.byContradiction
  intro bad
  let r := l.map (2*·)
  let f := foldScan (fun x d=>d+x) l.reverse 0
  let g := foldScan (fun y d=>d+y) r.reverse 0
  let δ := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a b c d tf tg
  have rg : ∀ i, i<l.length → g (i+1)=2*(δ i)+g i := by
    intro i hi
    have live : i<l.reverse.length := (reverseLen l).symm ▸ hi
    have hd : readNat r.reverse i=2*(δ i) := by
      change readNat (l.map (2*·)).reverse i=2*δ i
      rw [reverseMap]
      exact readMap (2*·) l.reverse i live
    exact congrArg (fun x=>x+g i) hd
  have step := joint2Law (F:=fun x d=>d+x) (G:=fun y d=>2*d+y) (δ:=δ) tf tg (fun _ _=>rfl) rg
  have p := claim a b c d l.length (f l.length) (g l.length) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step
  have ef : f l.length=sumNat l := revScanEnd (fun x d=>d+x) l 0
  have eg : g l.length=sumNat r := (congrArg g (mapLen (2*·) l).symm).trans (revScanEnd (fun x d=>d+x) r 0)
  exact bad (eg.symm.trans (p.trans (congrArg (2*·) ef)))

def bitWeights (l : List Nat) : List Nat := l.map (fun i=>Nat.pow 2 i)

theorem bitWeightShift (l : List Nat) :
    bitWeights (l.map (·+1))=(bitWeights l).map (2*·) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    exact congrArg₂ List.cons (Nat.mul_comm (Nat.pow 2 x) 2) ih

theorem binaryWeightsHorner (app : AppendLaw) (scale : SumScaleTwoLaw) (n : Nat) :
    sumNat (bitWeights (cleanBitIndices n))=hornerNat 2 (cleanDigits 2 n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases nz : n=0
    · cases nz
      rw [bitIndicesZeroClean,cleanDigitsZero]
      rfl
    · let q := n/2
      have ihq := ih q (digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero nz))
      have bstep := bitIndicesStepClean n nz
      have dstep := cleanDigitsStepEq (b:=2) (n:=n) (Nat.le_refl 2) (Nat.pos_of_ne_zero nz)
      change cleanBitIndices n=Bool.casesOn (cleanLand 1 n !=0) ((cleanBitIndices q).map (·+1))
        (0::(cleanBitIndices q).map (·+1)) at bstep
      have wshift := bitWeightShift (cleanBitIndices q)
      have scaleValue := sumScaleTwoValue app scale (bitWeights (cleanBitIndices q))
      by_cases z : n%2=0
      · rw [cleanLandEven n z] at bstep
        have bstep' : cleanBitIndices n=(cleanBitIndices q).map (·+1) := bstep
        rw [bstep',dstep,z,wshift]
        change sumNat ((bitWeights (cleanBitIndices q)).map (2*·))=0+2*hornerNat 2 (cleanDigits 2 q)
        exact scaleValue.trans ((congrArg (2*·) ihq).trans (Nat.zero_add _).symm)
      · have one : n%2=1 := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.zero_lt_succ 1))) (Nat.pos_of_ne_zero z)
        rw [cleanLandOdd n one] at bstep
        have bstep' : cleanBitIndices n=0::(cleanBitIndices q).map (·+1) := bstep
        rw [bstep',dstep,one]
        change 1+sumNat (bitWeights ((cleanBitIndices q).map (·+1)))=1+2*hornerNat 2 (cleanDigits 2 q)
        rw [wshift]
        exact congrArg (1+·) (scaleValue.trans (congrArg (2*·) ihq))

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem indexOfMem {l : List Nat} {x : Nat} (h : x∈l) : ∃ i, i<l.length ∧ readNat l i=x := by
  induction h with
  | head l => exact ⟨0,Nat.zero_lt_succ _,rfl⟩
  | tail a h ih =>
    obtain ⟨i,hi,e⟩ := ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩

abbrev DigitResidues (a c l b : Nat) :=
    ∀ j x, NLt j l → Cell a c j x → NEx fun q => RGraphPA q b x

abbrev DigitBoundLaw := ∀ a c l b i x : Nat, NLt 0 b → NLt i l → Cell a c i x →
    DigitResidues a c l b → NLt x b

theorem digitBoundValue (app : AppendLaw) (claim : DigitBoundLaw) {b n x : Nat}
    (hb : 1<b) (hx : x∈cleanDigits b n) : x<b := by
  apply Decidable.byContradiction
  intro bad
  obtain ⟨i,hi,ex⟩ := indexOfMem hx
  let l := cleanDigits b n
  let f := readNat l
  apply tableExists app f l.length
  intro a no
  apply no
  intro c tf
  have bounded : DigitResidues a c l.length b := by
    intro j z hj hz reject
    have hj' := (nLtIff _ _).mp hj
    have e := cellUnique hz (tf j hj)
    cases e
    apply reject (quotientScan b n j)
    exact Eq.mpr (congrArg (RGraphPA (quotientScan b n j) b) (quotientDigit b n hb j hj')) (remGraphPA _ _)
  have cell : Cell a c i x := Eq.mp (congrArg (Cell a c i) ex) (tf i ((nLtIff _ _).mpr hi))
  exact bad ((nLtIff _ _).mp (claim a c l.length b i x ((nLtIff _ _).mpr (Nat.lt_trans (Nat.zero_lt_succ _) hb)) ((nLtIff _ _).mpr hi) cell bounded))

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev HornerInputStep (b a c d e l : Nat) := ∀ i x y, NLt i l → Cell a c i x → Cell d e i y →
    Cell a c (i+1) (y+b*x)

abbrev DigitValueBoundLaw := ∀ a c d e l b z : Nat, NLt 0 b → Cell a c 0 0 → Cell a c l z →
    HornerInputStep b a c d e l → ∀ i y, NLt i l → Cell d e i y → NLe y z

theorem hornerInputLaw (b a c d e : Nat) (l : List Nat)
    (tf : Table a c (l.length+1) (hornerScan b l 0))
    (tg : Table d e (l.length+1) (readNat l.reverse)) :
    HornerInputStep b a c d e l.length := by
  intro i x y hi hx hy
  have il := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
  have ex := cellUnique hx (tf i old)
  have ey := cellUnique hy (tg i old)
  cases ex; cases ey
  exact tf (i+1) fresh

theorem zeroDigitsValue (app : AppendLaw) (claim : DigitValueBoundLaw) (b : Nat) (bp : 0<b)
    (l : List Nat) (h : hornerNat b l=0) (x : Nat) (hx : x∈l) : x=0 := by
  apply Decidable.byContradiction
  intro bad
  obtain ⟨j,hj,ej⟩ := indexOfMem hx
  let i := l.length-(j+1)
  have sum := addSub hj
  have eij : i+j+1=l.length := (Nat.add_succ i j).symm.trans ((Nat.add_comm i (j+1)).trans sum)
  have hi : i<l.length := by
    have hlt := Nat.add_lt_add_left (Nat.zero_lt_succ j) i
    rw [Nat.add_zero] at hlt
    exact Nat.lt_of_lt_of_le hlt (Nat.le_of_eq ((Nat.add_comm i (j+1)).trans sum))
  have er : readNat l.reverse i=x := (readReverseIndex l i j eij).trans ej
  let f := hornerScan b l 0
  let g := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a c d e tf tg
  have cell : Cell d e i x := Eq.mp (congrArg (Cell d e i) er) (tg i ((nLtIff _ _).mpr (Nat.lt_trans hi (Nat.lt_succ_self _))))
  have p := (nLeIff _ _).mp (claim a c d e l.length b (f l.length) ((nLtIff _ _).mpr bp)
    (firstCell tf) (lastCell tf) (hornerInputLaw b a c d e l tf tg) i x ((nLtIff _ _).mpr hi) cell)
  have pe : f l.length=0 := (hornerScanEnd b l).trans h
  exact bad (Nat.le_antisymm (Eq.mp (congrArg (Nat.le x) pe) p) (Nat.zero_le x))

abbrev DigitAddLaw := ∀ b x y q r : Nat, NLt x b →
    QGraphPA (x+b*y) b q → RGraphPA (x+b*y) b r → NPair (q=y) (r=x)

theorem digitAddValue (claim : DigitAddLaw) (b : Nat) (hb : 1<b) (x y : Nat) (hx : x<b) (hxy : x≠0 ∨ y≠0) :
    cleanDigits b (x+b*y)=x::cleanDigits b y := by
  let n := x+b*y
  have bp : 0<b := Nat.lt_trans (Nat.zero_lt_succ _) hb
  have hn : 0<n := by
    cases hxy with
    | inl h => exact Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero h) (Nat.le_add_right _ _)
    | inr h => exact Nat.lt_of_lt_of_le (Nat.mul_pos bp (Nat.pos_of_ne_zero h)) (Nat.le_add_left _ _)
  have p : n/b=y ∧ n%b=x := by
    apply Decidable.byContradiction
    intro bad
    apply claim b x y (n/b) (n%b) ((nLtIff _ _).mpr hx) (quotGraphPA _ _) (remGraphPA _ _)
    intro q r
    exact bad ⟨q,r⟩
  exact (cleanDigitsStepEq hb hn).trans (congrArg₂ List.cons p.2 (congrArg (cleanDigits b) p.1))

theorem lastMemClean (l : List Nat) (h : l≠[]) : l.getLast h∈l := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons x l ih =>
    cases l with
    | nil => exact List.Mem.head _
    | cons y l => exact List.Mem.tail x (ih (fun e=>by cases e))

theorem digitsOfHornerValue (app : AppendLaw) (zeroLaw : DigitValueBoundLaw) (addLaw : DigitAddLaw)
    (b : Nat) (hb : 1<b) (l : List Nat) (hl : ∀ x∈l,x<b) (last : ∀ h:l≠[],l.getLast h≠0) :
    cleanDigits b (hornerNat b l)=l := by
  induction l with
  | nil => exact cleanDigitsZero b
  | cons x l ih =>
    have bp : 0<b := Nat.lt_trans (Nat.zero_lt_succ _) hb
    have lastTail : ∀ h:l≠[],l.getLast h≠0 := by
      intro h
      cases l with
      | nil => exact False.elim (h rfl)
      | cons y l => exact last (fun e=>by cases e)
    have tailBound : ∀ y∈l,y<b := fun y hy=>hl y (List.Mem.tail x hy)
    have nonzero : x≠0 ∨ hornerNat b l≠0 := by
      cases l with
      | nil => exact Or.inl (last (fun e=>by cases e))
      | cons y l =>
        apply Or.inr
        intro hz
        have ne : y::l≠[] := fun e=>by cases e
        have z := zeroDigitsValue app zeroLaw b bp (y::l) hz ((y::l).getLast ne) (lastMemClean (y::l) ne)
        exact lastTail ne z
    exact (digitAddValue addLaw b hb x _ (hl x (List.Mem.head _)) nonzero).trans (congrArg (List.cons x) (ih tailBound lastTail))

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem memberHornerBoundValue (app : AppendLaw) (claim : DigitValueBoundLaw) (b : Nat) (bp : 0<b)
    (l : List Nat) (x : Nat) (hx : x∈l) : x≤hornerNat b l := by
  apply Decidable.byContradiction
  intro bad
  obtain ⟨j,hj,ej⟩ := indexOfMem hx
  let i := l.length-(j+1)
  have sum := addSub hj
  have eij : i+j+1=l.length := (Nat.add_succ i j).symm.trans ((Nat.add_comm i (j+1)).trans sum)
  have hi : i<l.length := by
    have hlt := Nat.add_lt_add_left (Nat.zero_lt_succ j) i
    rw [Nat.add_zero] at hlt
    exact Nat.lt_of_lt_of_le hlt (Nat.le_of_eq ((Nat.add_comm i (j+1)).trans sum))
  have er : readNat l.reverse i=x := (readReverseIndex l i j eij).trans ej
  let f := hornerScan b l 0
  let g := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a c d e tf tg
  have cell : Cell d e i x := Eq.mp (congrArg (Cell d e i) er) (tg i ((nLtIff _ _).mpr (Nat.lt_trans hi (Nat.lt_succ_self _))))
  have p := (nLeIff _ _).mp (claim a c d e l.length b (f l.length) ((nLtIff _ _).mpr bp)
    (firstCell tf) (lastCell tf) (hornerInputLaw b a c d e l tf tg) i x ((nLtIff _ _).mpr hi) cell)
  exact bad (Eq.mp (congrArg (Nat.le x) (hornerScanEnd b l)) p)

theorem hornerOneSum (l : List Nat) : hornerNat 1 l=sumNat l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change x+1*hornerNat 1 l=x+sumNat l
    exact congrArg (x+·) ((Nat.one_mul _).trans ih)

theorem bitWeightMem {l : List Nat} {x : Nat} (h:x∈l) : Nat.pow 2 x∈bitWeights l := by
  induction h with
  | head l => exact List.Mem.head _
  | tail y h ih => exact List.Mem.tail (Nat.pow 2 y) ih

theorem memberBitPowerValue (app : AppendLaw) (trace : ReverseQuotientLaw) (unary : UnaryDigitLaw)
    (zeroLaw : ZeroDigitLaw) (scale : SumScaleTwoLaw) (member : DigitValueBoundLaw)
    (a n : Nat) (h : a∈cleanBitIndices n) : Nat.pow 2 a≤n := by
  let l := bitWeights (cleanBitIndices n)
  have sumEq : sumNat l=n := (binaryWeightsHorner app scale n).trans (inverseValue app trace unary zeroLaw 2 n)
  have p : Nat.pow 2 a≤hornerNat 1 l := memberHornerBoundValue app member 1 (Nat.zero_lt_succ _) l _ (bitWeightMem h)
  exact Eq.mp (congrArg (Nat.le (Nat.pow 2 a)) ((hornerOneSum l).trans sumEq)) p

abbrev BitPowerGraph (n x : Nat) := NEx fun a => NEx fun c =>
  NPair (Cell a c 0 1)
    (NPair (∀ i y, NLt i n → Cell a c i y → Cell a c (i+1) (y*2)) (Cell a c n x))

abbrev BinaryPowerStrictLaw := ∀ n x : Nat, BitPowerGraph n x → NLt n x

theorem bitPowerGraph (app : AppendLaw) (n : Nat) : BitPowerGraph n (Nat.pow 2 n) := by
  intro no
  apply tableExists app (fun i=>Nat.pow 2 i) (n+1)
  intro a na
  apply na
  intro c tf
  apply no a
  intro nc
  apply nc c
  intro reject
  apply reject (firstCell tf)
  intro reject'
  have step : ∀ i x, NLt i n → Cell a c i x → Cell a c (i+1) (x*2) := by
    intro i x hi hx
    have il := (nLtIff _ _).mp hi
    have old := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
    have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
    exact Eq.mpr (congrArg (fun z=>Cell a c (i+1) (z*2)) (cellUnique hx (tf i old))) (tf (i+1) fresh)
  exact reject' step (lastCell tf)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev MulDigitLaw := ∀ b m q r : Nat, NLt 0 b → QGraphPA (b*m) b q → RGraphPA (b*m) b r →
  NPair (q=m) (r=0)

theorem digitMulValue (claim : MulDigitLaw) (b m : Nat) (hb : 1<b) (hm : 0<m) :
    cleanDigits b (b*m)=0::cleanDigits b m := by
  have bp : 0<b := Nat.lt_trans (Nat.zero_lt_succ _) hb
  have p : (b*m)/b=m ∧ (b*m)%b=0 := by
    apply Decidable.byContradiction
    intro bad
    apply claim b m _ _ ((nLtIff _ _).mpr bp) (quotGraphPA _ _) (remGraphPA _ _)
    intro q r
    exact bad ⟨q,r⟩
  exact (cleanDigitsStepEq hb (Nat.mul_pos bp hm)).trans (congrArg₂ List.cons p.2 (congrArg (cleanDigits b) p.1))

def mulScan (b m : Nat) : Nat → Nat
  | 0 => m
  | i+1 => b*mulScan b m i

theorem mulScanPos (b m i : Nat) (hb : 0<b) (hm : 0<m) : 0<mulScan b m i := by
  induction i with
  | zero => exact hm
  | succ i ih => exact Nat.mul_pos hb ih

theorem mulScanDigits (claim : MulDigitLaw) (b m i : Nat) (hb : 1<b) (hm : 0<m) :
    cleanDigits b (mulScan b m i)=List.replicate i 0++cleanDigits b m := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (digitMulValue claim b (mulScan b m i) hb (mulScanPos b m i (Nat.lt_trans (Nat.zero_lt_succ _) hb) hm)).trans (congrArg (List.cons 0) ih)

abbrev MulPowerTraceLaw := ∀ a c d e l b m x y : Nat,
  Cell a c 0 m → Cell d e 0 1 → Cell a c l x → Cell d e l y →
  Joint2 (fun x z=>b*x+z*m) (fun y z=>y*b+z) a c d e l → x=y*m

theorem mulScanPower (app : AppendLaw) (trace : MulPowerTraceLaw) (b m k : Nat) :
    mulScan b m k=Nat.pow b k*m := by
  apply Decidable.byContradiction
  intro bad
  let f := mulScan b m
  let g := fun i=>Nat.pow b i
  apply withTwoTables app k f g
  intro a c d e tf tg
  have step := joint2Law (F:=fun x z=>b*x+z*m) (G:=fun y z=>y*b+z) (δ:=fun _=>0)
    tf tg (fun i _=>(congrArg (fun z=>b*f i+z) (Nat.zero_mul m)).symm) (fun _ _=>rfl)
  exact bad (trace a c d e k b m (f k) (g k) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev BitEvenLaw := ∀ n q r : Nat, QGraphPA (2*n) 2 q → RGraphPA (2*n) 2 r → NPair (q=n) (r=0)
abbrev BitOddLaw := ∀ n q r : Nat, QGraphPA (2*n+1) 2 q → RGraphPA (2*n+1) 2 r → NPair (q=n) (r=1)

theorem bitEvenValue (claim : BitEvenLaw) (n : Nat) : cleanBitIndices (2*n)=(cleanBitIndices n).map (·+1) := by
  have p : (2*n)/2=n ∧ (2*n)%2=0 := by
    apply Decidable.byContradiction
    intro bad
    apply claim n _ _ (quotGraphPA _ _) (remGraphPA _ _)
    intro q r
    exact bad ⟨q,r⟩
  by_cases hn : n=0
  · cases hn
    have e : cleanBitIndices 0=[] := bitIndicesZeroClean
    exact e.trans (congrArg (List.map (·+1)) e).symm
  · have hn' : 2*n≠0 := Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_succ _) (Nat.pos_of_ne_zero hn))
    have e := bitIndicesStepClean (2*n) hn'
    change cleanBitIndices (2*n)=Bool.casesOn (cleanLand 1 (2*n) != 0)
      ((cleanBitIndices ((2*n)/2)).map (·+1)) (0::(cleanBitIndices ((2*n)/2)).map (·+1)) at e
    rw [cleanLandEven _ p.2,p.1] at e
    exact e

theorem bitOddValue (claim : BitOddLaw) (n : Nat) : cleanBitIndices (2*n+1)=0::(cleanBitIndices n).map (·+1) := by
  have p : (2*n+1)/2=n ∧ (2*n+1)%2=1 := by
    apply Decidable.byContradiction
    intro bad
    apply claim n _ _ (quotGraphPA _ _) (remGraphPA _ _)
    intro q r
    exact bad ⟨q,r⟩
  have hn' : 2*n+1≠0 := fun h=>by cases h
  have e := bitIndicesStepClean (2*n+1) hn'
  change cleanBitIndices (2*n+1)=Bool.casesOn (cleanLand 1 (2*n+1) != 0)
    ((cleanBitIndices ((2*n+1)/2)).map (·+1)) (0::(cleanBitIndices ((2*n+1)/2)).map (·+1)) at e
  rw [cleanLandOdd _ p.2,p.1] at e
  exact e

theorem bitMapZero (l : List Nat) : l.map (·+0)=l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (List.cons x) ih

theorem bitMapSucc (l : List Nat) (k : Nat) : (l.map (·+k)).map (·+1)=l.map (·+(k+1)) := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (List.cons (x+k+1)) ih

theorem bitMulScan (evenLaw : BitEvenLaw) (n k : Nat) :
    cleanBitIndices (mulScan 2 n k)=(cleanBitIndices n).map (·+k) := by
  induction k with
  | zero => exact (bitMapZero _).symm
  | succ k ih =>
    exact (bitEvenValue evenLaw (mulScan 2 n k)).trans ((congrArg (List.map (·+1)) ih).trans (bitMapSucc _ k))

theorem bitPowerShiftValue (app : AppendLaw) (trace : MulPowerTraceLaw) (evenLaw : BitEvenLaw) (k n : Nat) :
    cleanBitIndices (Nat.pow 2 k*n)=(cleanBitIndices n).map (·+k) :=
  (congrArg cleanBitIndices (mulScanPower app trace 2 n k)).symm.trans (bitMulScan evenLaw n k)

theorem bitOneValue (oddLaw : BitOddLaw) : cleanBitIndices 1=[0] :=
  (bitOddValue oddLaw 0).trans (congrArg (fun l=>0::l.map (·+1)) bitIndicesZeroClean)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev SumScaleLaw := ∀ a b c d n m x y : Nat,
   Cell a b 0 0 → Cell c d 0 0 → Cell a b n x → Cell c d n y →
   Joint2 (fun x d=>d+x) (fun y d=>m*d+y) a b c d n → y=m*x

theorem sumScaleValue (app : AppendLaw) (claim : SumScaleLaw) (m : Nat) (l : List Nat) :
    sumNat (l.map (m*·))=m*sumNat l := by
  apply Decidable.byContradiction
  intro bad
  let r := l.map (m*·)
  let f := foldScan (fun x d=>d+x) l.reverse 0
  let g := foldScan (fun y d=>d+y) r.reverse 0
  let δ := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a b c d tf tg
  have rg : ∀ i, i<l.length → g (i+1)=m*(δ i)+g i := by
    intro i hi
    have live : i<l.reverse.length := (reverseLen l).symm ▸ hi
    have hd : readNat r.reverse i=m*(δ i) := by
      change readNat (l.map (m*·)).reverse i=m*δ i
      rw [reverseMap]
      exact readMap (m*·) l.reverse i live
    exact congrArg (fun x=>x+g i) hd
  have step := joint2Law (F:=fun x d=>d+x) (G:=fun y d=>m*d+y) (δ:=δ) tf tg (fun _ _=>rfl) rg
  have p := claim a b c d l.length m (f l.length) (g l.length) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step
  have ef : f l.length=sumNat l := revScanEnd (fun x d=>d+x) l 0
  have eg : g l.length=sumNat r := (congrArg g (mapLen (m*·) l).symm).trans (revScanEnd (fun x d=>d+x) r 0)
  exact bad (eg.symm.trans (p.trans (congrArg (m*·) ef)))

abbrev BinaryPowerAddLaw := ∀ k m x y z : Nat, BitPowerGraph k x → BitPowerGraph m y →
    BitPowerGraph (k+m) z → z=x*y
abbrev BinaryWeightFactorLaw := ∀ x y : Nat, x+(x*2)*y=x*(2*y+1)

theorem binaryPowAddValue (app : AppendLaw) (claim : BinaryPowerAddLaw) (k m : Nat) :
    Nat.pow 2 (k+m)=Nat.pow 2 k*Nat.pow 2 m :=
  claim k m _ _ _ (bitPowerGraph app k) (bitPowerGraph app m) (bitPowerGraph app (k+m))

theorem weightMapAdd (app : AppendLaw) (claim : BinaryPowerAddLaw) (l : List Nat) (k : Nat) :
    bitWeights (l.map (·+k))=(bitWeights l).map (Nat.pow 2 k*·) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    exact congrArg₂ List.cons ((binaryPowAddValue app claim x k).trans (Nat.mul_comm _ _)) ih

theorem weightShiftSum (app : AppendLaw) (scale : SumScaleLaw) (powerAdd : BinaryPowerAddLaw) (l : List Nat) (k : Nat) :
    sumNat (bitWeights (l.map (·+k)))=Nat.pow 2 k*sumNat (bitWeights l) := by
  exact (congrArg sumNat (weightMapAdd app powerAdd l k)).trans (sumScaleValue app scale (Nat.pow 2 k) (bitWeights l))

theorem mapSubOrigin (k : Nat) (l : List Nat) {x : Nat} (h : x∈l.map (·-k)) :
    ∃ y,y∈l ∧ x=y-k := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | head => exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ h =>
      obtain ⟨y,hm,e⟩ := ih h
      exact ⟨y,List.Mem.tail a hm,e⟩

theorem subLtOfLtClean {k a b : Nat} (ka : k≤a) (ab : a<b) : a-k<b-k := by
  have kb := Nat.le_trans ka (Nat.le_of_lt ab)
  apply Nat.lt_of_not_ge
  intro h
  have hh := Nat.add_le_add_left h k
  exact Nat.not_le_of_gt ab (Eq.mp (congrArg₂ Nat.le (addSub kb) (addSub ka)) hh)

theorem pairwiseSubClean (k : Nat) (l : List Nat) (h : l.Pairwise (fun a b : Nat=>a<b))
    (hk : ∀ x∈l,k≤x) : (l.map (·-k)).Pairwise (fun a b : Nat=>a<b) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a l head tail ih =>
    constructor
    · intro y hy
      obtain ⟨x,hx,e⟩ := mapSubOrigin k l hy
      exact Eq.mpr (congrArg (Nat.lt (a-k)) e) (subLtOfLtClean (hk a (List.Mem.head _)) (head x hx))
    · exact ih (fun x hx=>hk x (List.Mem.tail a hx))

theorem mapSubAddClean (k : Nat) (l : List Nat) (hk : ∀ x∈l,k≤x) :
    (l.map (·-k)).map (·+k)=l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    exact congrArg₂ List.cons ((Nat.add_comm _ _).trans (addSub (hk a (List.Mem.head _)))) (ih (fun x hx=>hk x (List.Mem.tail a hx)))

theorem mapSuccThenAdd (l : List Nat) (a : Nat) : (l.map (·+1)).map (·+a)=l.map (·+(a+1)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    exact congrArg₂ List.cons ((Nat.add_assoc x 1 a).trans (congrArg (x+·) (Nat.add_comm 1 a))) ih

theorem getIndexMemNat {l : List Nat} {x : Nat} (h:x∈l) : ∃ i : Fin l.length, l.get i=x := by
  induction h with
  | head l => exact ⟨⟨0,Nat.zero_lt_succ _⟩,rfl⟩
  | tail y h ih =>
    obtain ⟨i,e⟩ := ih
    exact ⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,e⟩

theorem pairwiseFromGetLt (l : List Nat)
    (h : ∀ i j : Fin l.length, i.val<j.val → l.get i<l.get j) :
    l.Pairwise (fun a b : Nat=>a<b) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    constructor
    · intro y hy
      obtain ⟨j,e⟩ := getIndexMemNat hy
      have res := h ⟨0,Nat.zero_lt_succ _⟩ ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩ (Nat.zero_lt_succ _)
      exact Eq.mp (congrArg (Nat.lt a) e) res
    · exact ih (fun i j hij=>h ⟨i.val+1,Nat.succ_lt_succ i.isLt⟩ ⟨j.val+1,Nat.succ_lt_succ j.isLt⟩ (Nat.succ_lt_succ hij))

theorem bitIndicesInverseValue (app : AppendLaw) (trace : MulPowerTraceLaw) (evenLaw : BitEvenLaw) (oddLaw : BitOddLaw)
    (scale : SumScaleLaw) (powerAdd : BinaryPowerAddLaw) (factor : BinaryWeightFactorLaw)
    (l : List Nat) (hl : l.Pairwise (fun a b : Nat=>a<b)) : cleanBitIndices (sumNat (bitWeights l))=l := by
  have aux : ∀ k, ∀ l : List Nat, l.length=k → l.Pairwise (fun a b : Nat=>a<b) → cleanBitIndices (sumNat (bitWeights l))=l := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro l len hl
      cases l with
      | nil => exact bitIndicesZeroClean
      | cons a l =>
        cases hl with
        | cons head tail =>
          let s := a+1
          let r := l.map (·-s)
          have hsub : ∀ x∈l,s≤x := fun x hx=>head x hx
          have hrange : r.map (·+s)=l := mapSubAddClean s l hsub
          have sortedR := pairwiseSubClean s l tail hsub
          have lenR : r.length=l.length := mapLen _ _
          have lr : r.length<k := Eq.mp (congrArg (Nat.lt r.length) len) (Eq.mpr (congrArg (fun z=>z<l.length+1) lenR) (Nat.lt_succ_self l.length))
          have ihR := ih r.length lr r rfl sortedR
          let v := sumNat (bitWeights r)
          have wtail : sumNat (bitWeights l)=Nat.pow 2 s*v := (congrArg (fun t=>sumNat (bitWeights t)) hrange).symm.trans (weightShiftSum app scale powerAdd r s)
          have ww : sumNat (bitWeights (a::l))=Nat.pow 2 a*(2*v+1) := by
            change Nat.pow 2 a+sumNat (bitWeights l)=Nat.pow 2 a*(2*v+1)
            rw [wtail]
            exact factor (Nat.pow 2 a) v
          have shift := bitPowerShiftValue app trace evenLaw a (2*v+1)
          have odd := bitOddValue oddLaw v
          have rshift : (0::(cleanBitIndices v).map (·+1)).map (·+a)=a::l := by
            change (0+a)::((cleanBitIndices v).map (·+1)).map (·+a)=a::l
            rw [ihR]
            exact congrArg₂ List.cons (Nat.zero_add a) ((mapSuccThenAdd r a).trans hrange)
          exact (congrArg cleanBitIndices ww).trans (shift.trans ((congrArg (List.map (·+a)) odd).trans rshift))
  exact aux l.length l rfl hl

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem bitindices_exact_inverse_weight : ∀ {l : List Nat}, (∀ {i j : Fin l.length}, i.val<j.val → l.get i<l.get j) → Peanlib.ScopeListSum.cleanBitIndices (Peanlib.ScopeListSum.sumNat (l.map (fun i=>Nat.pow 2 i)))=l := by
  intro l h
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro trace rest
  apply rest
  intro evenLaw rest
  apply rest
  intro oddLaw rest
  apply rest
  intro scale rest
  apply rest
  intro powerAdd factor
  exact bad (bitIndicesInverseValue app trace evenLaw oddLaw scale powerAdd factor l (pairwiseFromGetLt l (fun i j hlt=>h hlt)))
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.bitindices_exact_inverse_weight
