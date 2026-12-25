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

abbrev BitShiftOrder := ∀ x y : Nat, NLt x y → NLt (x+1) (y+1)
abbrev BitPositive := ∀ x : Nat, NLt 0 (x+1)

theorem bitMapOrigin (l : List Nat) {x : Nat} (h : x∈l.map (·+1)) :
    ∃ y,y∈l ∧ x=y+1 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | head => exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ h =>
      obtain ⟨y,hm,e⟩ := ih h
      exact ⟨y,List.Mem.tail a hm,e⟩

theorem bitPairwiseMap (order : BitShiftOrder) (l : List Nat) (h : List.Pairwise (fun a b : Nat=>a<b) l) :
    List.Pairwise (fun a b : Nat=>a<b) (l.map (·+1)) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a l head tail ih =>
    exact List.Pairwise.cons (fun y hy=>by
      obtain ⟨x,hx,e⟩ := bitMapOrigin l hy
      exact Eq.mpr (congrArg (Nat.lt (a+1)) e) ((nLtIff _ _).mp (order a x ((nLtIff _ _).mpr (head x hx))))) ih

theorem bitIndicesPairwise (order : BitShiftOrder) (pos : BitPositive) (n : Nat) :
    (cleanBitIndices n).Pairwise (fun a b : Nat=>a<b) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases nz : n=0
    · cases nz
      rw [bitIndicesZeroClean]
      exact List.Pairwise.nil
    · have small : n>>>1<n := digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero nz)
      have shifted := bitPairwiseMap order (cleanBitIndices (n>>>1)) (ih _ small)
      rw [bitIndicesStepClean n nz]
      cases cleanLand 1 n !=0 with
      | false => exact shifted
      | true =>
        exact List.Pairwise.cons (fun y hy=>by
          obtain ⟨x,_,e⟩ := bitMapOrigin (cleanBitIndices (n>>>1)) hy
          exact Eq.mpr (congrArg (Nat.lt 0) e) ((nLtIff _ _).mp (pos x))) shifted

theorem getMemNatClean (l : List Nat) (i : Fin l.length) : l.get i∈l := by
  induction l with
  | nil => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih =>
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => exact List.Mem.head _
    | succ i => exact List.Mem.tail a (ih ⟨i,Nat.lt_of_succ_lt_succ hi⟩)

theorem pairwiseGetLt (l : List Nat) (h : l.Pairwise (fun a b : Nat=>a<b)) (i j : Fin l.length)
    (hij : i.val<j.val) : l.get i<l.get j := by
  induction l with
  | nil => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih =>
    cases h with
    | cons head tail =>
      obtain ⟨i,hi⟩ := i
      obtain ⟨j,hj⟩ := j
      cases i with
      | zero =>
        cases j with
        | zero => exact False.elim (Nat.lt_irrefl _ hij)
        | succ j => exact head _ (getMemNatClean l ⟨j,Nat.lt_of_succ_lt_succ hj⟩)
      | succ i =>
        cases j with
        | zero => exact False.elim (Nat.not_lt_zero _ hij)
        | succ j => exact ih tail ⟨i,Nat.lt_of_succ_lt_succ hi⟩ ⟨j,Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hij)

theorem bitPairwiseNodup (l : List Nat) (h : l.Pairwise (fun a b : Nat=>a<b)) : l.Nodup := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons head tail ih => exact List.Pairwise.cons (fun y hy=>Nat.ne_of_lt (head y hy)) ih

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

def cleanTestBit (n i : Nat) : Bool := cleanLand 1 (n>>>i) !=0

abbrev BitSuccInj := ∀ x y : Nat, x+1=y+1 → x=y
abbrev BitSuccNonzero := ∀ x : Nat, 0≠x+1

theorem shiftRightSwap (n i : Nat) : n>>>(i+1)=(n>>>1)>>>i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t=>t/2) ih

theorem shiftRightZeroClean (i : Nat) : 0>>>i=0 := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t=>t/2) ih

theorem cleanTestBitZero (i : Nat) : cleanTestBit 0 i=false := by
  unfold cleanTestBit
  rw [shiftRightZeroClean]
  rfl

theorem cleanTestBitSucc (n i : Nat) : cleanTestBit n (i+1)=cleanTestBit (n>>>1) i :=
  congrArg (fun x=>cleanLand 1 x !=0) (shiftRightSwap n i)

theorem memMapSuccForward {l : List Nat} {i : Nat} (h:i∈l) : i+1∈l.map (·+1) := by
  induction h with
  | head l => exact List.Mem.head _
  | tail y h ih => exact List.Mem.tail (y+1) ih

theorem memMapSuccBackward (inj : BitSuccInj) {l : List Nat} {i : Nat} (h:i+1∈l.map (·+1)) : i∈l := by
  obtain ⟨j,hj,e⟩ := bitMapOrigin l h
  exact Eq.mpr (congrArg (fun x=>x∈l) (inj i j e)) hj

theorem zeroNotMemMapSucc (nz : BitSuccNonzero) (l : List Nat) : 0∉l.map (·+1) := by
  intro h
  obtain ⟨j,_,e⟩ := bitMapOrigin l h
  exact nz j e

theorem memBitIndicesValue (inj : BitSuccInj) (nz : BitSuccNonzero) (n i : Nat) :
    i∈cleanBitIndices n ↔ cleanTestBit n i=true := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    by_cases h : n=0
    · cases h
      rw [bitIndicesZeroClean,cleanTestBitZero]
      constructor
      · intro h; cases h
      · intro h; cases h
    · let q := n>>>1
      have small : q<n := digitDecrease (Nat.le_refl 2) (Nat.pos_of_ne_zero h)
      have step := bitIndicesStepClean n h
      cases i with
      | zero =>
        change 0∈cleanBitIndices n ↔ (cleanLand 1 n != 0)=true
        cases low : (cleanLand 1 n !=0) with
        | false =>
          rw [low] at step
          have eq : cleanBitIndices n=(cleanBitIndices q).map (·+1) := step
          rw [eq]
          constructor
          · intro hm; exact False.elim (zeroNotMemMapSucc nz _ hm)
          · intro hm; cases hm
        | true =>
          rw [low] at step
          have eq : cleanBitIndices n=0::(cleanBitIndices q).map (·+1) := step
          rw [eq]
          constructor
          · intro hm; rfl
          · intro _; exact List.Mem.head _
      | succ i =>
        rw [cleanTestBitSucc]
        have prev := ih q small i
        cases low : (cleanLand 1 n !=0) with
        | false =>
          rw [low] at step
          have eq : cleanBitIndices n=(cleanBitIndices q).map (·+1) := step
          rw [eq]
          exact ⟨fun h=>prev.mp (memMapSuccBackward inj h),fun h=>memMapSuccForward (prev.mpr h)⟩
        | true =>
          rw [low] at step
          have eq : cleanBitIndices n=0::(cleanBitIndices q).map (·+1) := step
          rw [eq]
          constructor
          · intro hm
            cases hm with
            | tail _ ht => exact prev.mp (memMapSuccBackward inj ht)
          · intro hb
            exact List.Mem.tail 0 (memMapSuccForward (prev.mpr hb))

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

def cleanMemDec (x : Nat) (l : List Nat) : Decidable (x∈l) :=
  match l with
  | [] => isFalse (fun h=>by cases h)
  | y::l =>
    if e : x=y then isTrue (Eq.mpr (congrArg (fun t=>t∈y::l) e) (List.Mem.head l))
    else
      match cleanMemDec x l with
      | isTrue h => isTrue (List.Mem.tail y h)
      | isFalse h => isFalse (fun m=>by cases m with
                             | head => exact e rfl
                             | tail _ m => exact h m)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem bitindices_exact_mem : ∀ {i n : Nat}, i∈Peanlib.ScopeListSum.cleanBitIndices n ↔ Peanlib.ScopeListSum.cleanTestBit n i=true := by
  intro i n
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro inj nz
    exact bad ((memBitIndicesValue inj nz n i).mp h)
  · intro h
    let : Decidable (i∈cleanBitIndices n) := cleanMemDec i (cleanBitIndices n)
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro inj nz
    exact bad ((memBitIndicesValue inj nz n i).mpr h)
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.bitindices_exact_mem
