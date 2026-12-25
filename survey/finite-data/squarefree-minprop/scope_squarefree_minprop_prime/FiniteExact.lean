import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Factors
import Mathlib.NumberTheory.ArithmeticFunction.Misc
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

namespace Peanlib.ScopeListSum.MinFacRoot

open Peanlib.ScopeListSum

theorem doubleClean (n : Nat) : 2*n=n+n :=
  (Nat.succ_mul 1 n).trans (congrArg (fun x=>x+n) (Nat.one_mul n))

-- Bounds on floor division, the binary logarithm and Newton's method.
-- We use the defining recursions and elementary arithmetic throughout.
theorem cancelAdd {a b c : Nat} (h : a + b ≤ a + c) : b ≤ c :=
  Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge h (Nat.add_lt_add_left lt a)

theorem divLower (n k : Nat) : k * (n / k) ≤ n := by
  cases k with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ k =>
    exact Nat.le.intro (splitNat (Nat.succ_pos k) n)

theorem divUpper (n : Nat) {k : Nat} (hk : 0 < k) : n < k * (n / k + 1) := by
  have e := Nat.add_lt_add_left (Nat.mod_lt n hk) (k * (n / k))
  rw [splitNat hk n] at e
  rw [Nat.mul_succ]
  exact e

theorem halfBounds {n : Nat} (h : 2 ≤ n) : 0 < n / 2 ∧ n / 2 < n := by
  have p : 0 < n / 2 := by
    apply Nat.pos_of_ne_zero
    intro e
    have t := divUpper n (Nat.succ_pos 1)
    rw [e] at t
    exact Nat.not_lt_of_ge h t
  have t := Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ Nat.zero_lt_one) p
  rw [Nat.one_mul] at t
  exact ⟨p,Nat.lt_of_lt_of_le t (divLower n 2)⟩

noncomputable abbrev logFuel (fuel n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ f t => (Nat.ble 2 t).rec 0 (f (t / 2)).succ) fuel n

def logSpec (n l : Nat) :=
  n < Nat.pow 2 l.succ ∧ (0 < n → Nat.pow 2 l ≤ n) ∧ (n = 0 → l = 0)

theorem logNext {n l : Nat} (p : 2 ≤ n) (h : logSpec (n / 2) l) :
    logSpec n l.succ := by
  have e (u : Nat) : Nat.pow 2 u.succ = 2 * Nat.pow 2 u := Nat.mul_comm _ _
  refine ⟨?_,fun _ => ?_,fun eq => ?_⟩
  · rw [e]
    exact Nat.lt_of_lt_of_le (divUpper n (Nat.succ_pos 1)) (Nat.mul_le_mul_left 2 h.1)
  · rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (h.2.1 (halfBounds p).1)) (divLower n 2)
  · subst n
    exact False.elim (Nat.not_lt_zero _ p)

theorem logZero : logSpec 0 0 :=
  ⟨Nat.succ_pos 1, fun p => p,fun _ => rfl⟩

theorem logBounds (fuel n : Nat) (p : n ≤ fuel) : logSpec n (logFuel fuel n) := by
  induction fuel generalizing n with
  | zero => cases p; exact logZero
  | succ k ih =>
    cases n with
    | zero => exact logZero
    | succ n =>
      cases n with
      | zero => exact ⟨Nat.lt_succ_self _,fun _ => Nat.le_refl _,fun e => nomatch e⟩
      | succ n =>
        have h : 2 ≤ n.succ.succ := Nat.succ_le_succ (Nat.succ_pos _)
        exact logNext h (ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (halfBounds h).2 p)))

theorem binaryLogSpec (n : Nat) : logSpec n n.log2 :=
  logBounds n n (Nat.le_refl n)

theorem twoMono {m n : Nat} (e : m ≤ n) : Nat.pow 2 m ≤ Nat.pow 2 n := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    exact Nat.le_trans ih (Nat.le.intro (congrArg (· + Nat.pow 2 n) (Nat.mul_one (Nat.pow 2 n)).symm))

theorem twoAdd (a b : Nat) : Nat.pow 2 (a+b) = Nat.pow 2 a * Nat.pow 2 b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ b ih =>
    exact (congrArg (· * 2) ih).trans (mulAssoc _ _ _)

theorem shiftNat (v n : Nat) : v <<< n = v * Nat.pow 2 n := by
  induction n generalizing v with
  | zero => exact (Nat.mul_one _).symm
  | succ i ih =>
    change (2*v) <<< i = v * (Nat.pow 2 i * 2)
    rw [ih, mulAssoc, Nat.mul_comm 2, mulAssoc]

theorem shiftBound (n : Nat) :
    n < (1 <<< (n.log2 / 2 + 1)) * (1 <<< (n.log2 / 2 + 1)) := by
  have h := divUpper n.log2 (Nat.succ_pos 1)
  have l := (binaryLogSpec n).1
  have v := Nat.lt_of_lt_of_le l (twoMono h)
  rw [doubleClean,twoAdd] at v
  rw [shiftNat,Nat.one_mul]
  exact v

theorem halfAM {a b t : Nat} (ha : a ≤ t) (h : a + b ≤ t + t) : a*b ≤ t*t := by
  obtain ⟨u,e⟩ := Nat.le.dest ha
  have hb : b ≤ t + u := by
    apply cancelAdd (a := a)
    rw [Nat.add_comm t u, ← Nat.add_assoc, e]
    exact h
  apply Nat.le_trans (Nat.mul_le_mul_left a hb)
  rw [Nat.mul_add, Nat.mul_comm a t]
  have v := Nat.add_le_add_left (Nat.mul_le_mul_right u ha) (t*a)
  rw [← Nat.mul_add, e] at v
  exact v

theorem productBound {a b t : Nat} (h : a + b ≤ t + t) : a*b ≤ t*t := by
  by_cases ha : a ≤ t
  · exact halfAM ha h
  have hb : b ≤ t := Nat.le_of_not_gt fun e =>
    Nat.not_lt_of_ge h (Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left e t) (Nat.add_le_add_right (Nat.le_of_lt (Nat.lt_of_not_ge ha)) b))
  rw [Nat.mul_comm,Nat.add_comm a b] at *
  exact halfAM hb h

abbrev newGuess (n k : Nat) := (k + n/k)/2
def safe (n k : Nat) := n < k.succ * k.succ
theorem guessSafe {n k : Nat} (p : 0 < k) : safe n (newGuess n k) := by
  have e := divUpper (k + n/k) (Nat.succ_pos 1)
  rw [doubleClean] at e
  exact Nat.lt_of_lt_of_le (divUpper n p)
    (productBound (a := k) (b := n/k + 1) (t := (newGuess n k).succ) e)

theorem guessStops {n k : Nat} (h : ¬newGuess n k < k) : k*k ≤ n := by
  have v := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_not_gt h))
    (divLower (k + n/k) 2)
  rw [doubleClean] at v
  exact Nat.le_trans (Nat.mul_le_mul_left k (cancelAdd v)) (divLower n k)

abbrev rootStep (n k : Nat) (cont : (j : Nat) → j < k → Nat) :=
  if e : newGuess n k < k then cont (newGuess n k) e else k

abbrev rootRun (n fuel k : Nat) (h : k < fuel) : Nat :=
  WellFounded.Nat.fix.go (motive := fun _ => Nat) (fun x => x) (rootStep n) fuel k h

theorem rootFuel (n k : Nat) : Nat.sqrt.iter n k =
    rootRun n (WellFounded.Nat.eager (k+1)) k (by rw [WellFounded.Nat.eager_eq]; exact Nat.lt_succ_self _) := by
  delta Nat.sqrt.iter
  rfl

abbrev rootSpec (n k : Nat) := k*k ≤ n ∧ n < k.succ*k.succ

theorem runRootSpec (n fuel k : Nat) (h : k < fuel) (upper : safe n k) :
    rootSpec n (rootRun n fuel k h) := by
  induction fuel generalizing k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    have dec (e : newGuess n k < k) : newGuess n k < f :=
      Nat.lt_of_lt_of_le e (Nat.le_of_lt_succ h)
    change rootSpec n (if e : newGuess n k < k then rootRun n f _ (dec e) else k)
    by_cases e : newGuess n k < k
    · rw [dif_pos e]
      exact ih _ _ (guessSafe (Nat.lt_of_le_of_lt (Nat.zero_le _) e))
    · rw [dif_neg e]
      exact ⟨guessStops e, upper⟩

theorem rootCorrect (n : Nat) : rootSpec n n.sqrt := by
  unfold Nat.sqrt
  by_cases small : n ≤ 1
  · rw [if_pos small]
    cases n with
    | zero => exact ⟨Nat.le_refl _,Nat.zero_lt_one⟩
    | succ n =>
      cases Nat.le_of_succ_le_succ small
      exact ⟨Nat.le_refl _,Nat.succ_le_succ (Nat.succ_pos _)⟩
  · rw [if_neg small, rootFuel]
    exact runRootSpec n _ _ _ (Nat.lt_of_lt_of_le (shiftBound n)
      (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))


end Peanlib.ScopeListSum.MinFacRoot

namespace Peanlib.ScopeListSum

theorem dvdModClean (m n : Nat) : m∣n ↔ n%m=0 := by
  constructor
  · rintro ⟨q,hq⟩
    cases m with
    | zero => exact (remZero n).trans (hq.trans (Nat.zero_mul q))
    | succ m =>
      have h := Nat.succ_pos m
      exact (splitUnique (Nat.mod_lt n h) h ((splitNat h n).trans hq)).2
  · intro e
    cases m with
    | zero => exact ⟨0,(remZero n).symm.trans e⟩
    | succ m => exact ⟨n/m.succ,(splitNat (Nat.succ_pos m) n).symm.trans (congrArg (_+·) e)⟩

def cleanDvdDec (m n : Nat) : Decidable (m∣n) :=
  decidable_of_decidable_of_iff (dvdModClean m n).symm

def minFacMeasure (n k : Nat) : Nat := n.sqrt+2-k

theorem minFacMeasureDecrease (n k : Nat) (h : ¬ n<k*k) :
    minFacMeasure n (k+2)<minFacMeasure n k := by
  have hsq := Nat.le_of_not_gt h
  have root := MinFacRoot.rootCorrect n
  have hk : k≤n.sqrt := Nat.le_of_not_gt (fun q=>Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul q q) hsq) root.2)
  let limit := n.sqrt+2
  let d := limit-(k+2)
  have hk2 : k+2≤limit := Nat.add_le_add_right hk 2
  have sum := addSub hk2
  have e : k+(d+2)=limit :=
    ((Nat.add_assoc k 2 d).trans (congrArg (k+·) (Nat.add_comm 2 d))).symm.trans sum
  exact Eq.mp (congrArg (Nat.lt d) (readSub e)) (Nat.lt_trans (Nat.lt_succ_self d) (Nat.lt_succ_self (d+1)))

def cleanMinFacStep (n k : Nat)
    (rec : (y : Nat) → InvImage (fun x y : Nat=>x<y) (minFacMeasure n) y k → Nat) : Nat :=
  if h : n<k*k then n else
    @dite Nat (k∣n) (cleanDvdDec k n) (fun _=>k) (fun _=>rec (k+2) (minFacMeasureDecrease n k h))

def cleanMinFacAux (n : Nat) : Nat → Nat := WellFounded.Nat.fix (minFacMeasure n) (cleanMinFacStep n)

def cleanMinFac (n : Nat) : Nat := @ite Nat (2∣n) (cleanDvdDec 2 n) 2 (cleanMinFacAux n 3)

theorem minFacGoLower (n k f : Nat) (h : minFacMeasure n k<f) (hn : 2≤n) (hk : 2≤k) :
    2≤WellFounded.Nat.fix.go (minFacMeasure n) (cleanMinFacStep n) f k h := by
  induction f generalizing k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    change 2≤(if h1 : n<k*k then n else @dite Nat (k∣n) (cleanDvdDec k n) (fun _=>k)
      (fun _=>WellFounded.Nat.fix.go (minFacMeasure n) (cleanMinFacStep n) f (k+2) (Nat.lt_of_lt_of_le (minFacMeasureDecrease n k h1) (Nat.le_of_lt_succ h))))
    by_cases h1 : n<k*k
    · rw [dif_pos h1]; exact hn
    · rw [dif_neg h1]
      let : Decidable (k∣n) := cleanDvdDec k n
      by_cases h2 : k∣n
      · rw [dif_pos h2]; exact hk
      · rw [dif_neg h2]
        exact ih _ _ (Nat.le_trans hk (Nat.le_add_right k 2))

theorem cleanMinFacLower (n : Nat) (hn : 2≤n) : 2≤cleanMinFac n := by
  unfold cleanMinFac
  let : Decidable (2∣n) := cleanDvdDec 2 n
  by_cases h : 2∣n
  · rw [if_pos h]
  · rw [if_neg h]
    unfold cleanMinFacAux WellFounded.Nat.fix
    exact minFacGoLower n 3 _ _ hn (Nat.le_succ _)

def cleanFactorsStep (n : Nat)
    (rec : (y : Nat) → InvImage (fun x y : Nat=>x<y) (fun x : Nat=>x) y n → List Nat) : List Nat :=
  Nat.casesOn (motive:=fun n : Nat=>((y : Nat)→y<n→List Nat)→List Nat) n
    (fun _=>[])
    (fun k=>Nat.casesOn (motive:=fun k : Nat=>((y : Nat)→y<k+1→List Nat)→List Nat) k
      (fun _=>[]) (fun t r=>let m:=cleanMinFac (t+2); m::r ((t+2)/m) (digitDecrease (cleanMinFacLower (t+2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le t)))) (Nat.succ_pos t.succ))))
    rec

def cleanPrimeFactorsList : Nat→List Nat := WellFounded.Nat.fix (fun x : Nat=>x) cleanFactorsStep

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem minFacGoDvd (n k f : Nat) (h : minFacMeasure n k<f) :
    WellFounded.Nat.fix.go (minFacMeasure n) (cleanMinFacStep n) f k h ∣ n := by
  induction f generalizing k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    change (if h1 : n<k*k then n else @dite Nat (k∣n) (cleanDvdDec k n) (fun _=>k)
      (fun _=>WellFounded.Nat.fix.go (minFacMeasure n) (cleanMinFacStep n) f (k+2) (Nat.lt_of_lt_of_le (minFacMeasureDecrease n k h1) (Nat.le_of_lt_succ h)))) ∣ n
    by_cases h1 : n<k*k
    · exact Eq.mpr (congrArg (fun t=>t∣n) (dif_pos h1)) ⟨1,(Nat.mul_one n).symm⟩
    · rw [dif_neg h1]
      let : Decidable (k∣n) := cleanDvdDec k n
      by_cases h2 : k∣n
      · rw [dif_pos h2]; exact h2
      · rw [dif_neg h2]
        exact ih _ _

theorem cleanMinFacDvd (n : Nat) : cleanMinFac n ∣ n := by
  unfold cleanMinFac
  let : Decidable (2∣n) := cleanDvdDec 2 n
  by_cases h : 2∣n
  · rw [if_pos h]; exact h
  · rw [if_neg h]
    unfold cleanMinFacAux WellFounded.Nat.fix
    exact minFacGoDvd n 3 _ _

theorem factorsGoTwo (fuel n : Nat) (h : n+2<fuel+1) :
    WellFounded.Nat.fix.go (fun x : Nat=>x) cleanFactorsStep (fuel+1) (n+2) h =
      cleanMinFac (n+2)::WellFounded.Nat.fix.go (fun x : Nat=>x) cleanFactorsStep fuel ((n+2)/cleanMinFac (n+2))
        (Nat.lt_of_lt_of_le (digitDecrease (cleanMinFacLower (n+2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))) (Nat.succ_pos n.succ)) (Nat.le_of_lt_succ h)) := rfl

theorem factorsGoCongr (f g n : Nat) (hf : n<f) (hg : n<g) :
    WellFounded.Nat.fix.go (fun x : Nat=>x) cleanFactorsStep f n hf =
    WellFounded.Nat.fix.go (fun x : Nat=>x) cleanFactorsStep g n hg := by
  induction f generalizing g n with
  | zero => exact False.elim (Nat.not_lt_zero _ hf)
  | succ f ih =>
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero _ hg)
    | succ g =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
          rw [factorsGoTwo,factorsGoTwo]
          exact congrArg (List.cons (cleanMinFac (n+2))) (ih _ _ _ _)

theorem factorsFuel (fuel n : Nat) (h : n<fuel) :
    cleanPrimeFactorsList n=WellFounded.Nat.fix.go (fun x : Nat=>x) cleanFactorsStep fuel n h := by
  unfold cleanPrimeFactorsList WellFounded.Nat.fix
  exact factorsGoCongr _ _ _ _ _

theorem cleanFactorsZero : cleanPrimeFactorsList 0=[] :=
  (factorsFuel 1 0 (Nat.zero_lt_succ _)).trans rfl

theorem cleanFactorsOne : cleanPrimeFactorsList 1=[] :=
  (factorsFuel 2 1 (Nat.lt_succ_self _)).trans rfl

theorem cleanFactorsTwoStep (n : Nat) :
    cleanPrimeFactorsList (n+2)=cleanMinFac (n+2)::cleanPrimeFactorsList ((n+2)/cleanMinFac (n+2)) := by
  have e := factorsFuel (n+3) (n+2) (Nat.lt_succ_self _)
  rw [factorsGoTwo] at e
  have tail := factorsFuel (n+2) ((n+2)/cleanMinFac (n+2))
    (digitDecrease (cleanMinFacLower (n+2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n)))) (Nat.succ_pos n.succ))
  exact e.trans (congrArg (List.cons (cleanMinFac (n+2))) tail.symm)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

def factorScan (n : Nat) : Nat → Nat
  | 0 => n
  | i+1 => factorScan n i / cleanMinFac (factorScan n i)

theorem factorScanShift (n i : Nat) : factorScan n (i+1)=factorScan (n/cleanMinFac n) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t=>t/cleanMinFac t) ih

theorem factorQuotPos (n : Nat) (hn : 2≤n) : 0<n/cleanMinFac n := by
  have mpos : 0<cleanMinFac n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (cleanMinFacLower n hn)
  have rem := (dvdModClean _ _).mp (cleanMinFacDvd n)
  have e := splitNat mpos n
  rw [rem,Nat.add_zero] at e
  apply Nat.pos_of_ne_zero
  intro h
  rw [h,Nat.mul_zero] at e
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn) e.symm

theorem factorScanEnd (n : Nat) (hn : 0<n) : factorScan n (cleanPrimeFactorsList n).length=1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ hn)
    | succ n =>
      cases n with
      | zero => rw [cleanFactorsOne]; rfl
      | succ n =>
        let m := cleanMinFac (n+2)
        have h2 : 2≤n+2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
        rw [cleanFactorsTwoStep]
        change factorScan (n+2) ((cleanPrimeFactorsList ((n+2)/m)).length+1)=1
        exact (factorScanShift (n+2) _).trans (ih ((n+2)/m) (digitDecrease (cleanMinFacLower _ h2) (Nat.succ_pos n.succ)) (factorQuotPos _ h2))

theorem factorDigit (n i : Nat) (hi : i<(cleanPrimeFactorsList n).length) :
    readNat (cleanPrimeFactorsList n) i=cleanMinFac (factorScan n i) := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    cases n with
    | zero =>
      rw [cleanFactorsZero] at hi
      exact False.elim (Nat.not_lt_zero _ hi)
    | succ n =>
      cases n with
      | zero =>
        rw [cleanFactorsOne] at hi
        exact False.elim (Nat.not_lt_zero _ hi)
      | succ n =>
        let m := cleanMinFac (n+2)
        have h2 : 2≤n+2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
        rw [cleanFactorsTwoStep] at hi ⊢
        cases i with
        | zero => rfl
        | succ i =>
          exact (ih ((n+2)/m) (digitDecrease (cleanMinFacLower _ h2) (Nat.succ_pos n.succ)) i
            (Nat.lt_of_succ_lt_succ hi)).trans (congrArg cleanMinFac (factorScanShift (n+2) i)).symm

abbrev DvdGraphPA (m n : Nat) := NEx fun q=>m*q=n

theorem dvdGraphPA {m n : Nat} (h : m∣n) : DvdGraphPA m n := by
  intro no
  obtain ⟨q,e⟩ := h
  exact no q e.symm

abbrev FactorReverseStep (a c d e l : Nat) :=
  ∀ i x y, NLt i l → Cell a c i x → Cell d e i y →
    NEx fun factor => NEx fun next => NPair (QGraphPA next factor y) (NPair (DvdGraphPA factor next)
      (NPair (Cell a c (i+1) (factor*x)) (Cell d e (i+1) next)))

theorem reverseFactorStepLaw (n a c d e : Nat)
    (tf : Table a c ((cleanPrimeFactorsList n).length+1) (foldScan (fun x y=>y*x) (cleanPrimeFactorsList n).reverse 1))
    (tg : Table d e ((cleanPrimeFactorsList n).length+1) (fun i=>factorScan n ((cleanPrimeFactorsList n).length-i))) :
    FactorReverseStep a c d e (cleanPrimeFactorsList n).length := by
  let l := cleanPrimeFactorsList n
  let f := foldScan (fun x y=>y*x) l.reverse 1
  let g := fun i=>factorScan n (l.length-i)
  intro i x y hi hx hy no
  have live := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
  have ex := cellUnique hx (tf i old)
  have ey := cellUnique hy (tg i old)
  cases ex; cases ey
  apply no (readNat l.reverse i)
  intro deny
  apply deny (g (i+1))
  intro reject
  have hq : g i=g (i+1)/cleanMinFac (g (i+1)) := congrArg (factorScan n) (subIndex _ _ live)
  have jlive : l.length-(i+1)<l.length := by
    have sum := addSub live
    have hlt := Nat.add_lt_add_left (Nat.zero_lt_succ i) (l.length-(i+1))
    rw [Nat.add_zero] at hlt
    exact Nat.lt_of_lt_of_le hlt (Nat.le_of_eq ((Nat.add_comm (l.length-(i+1)) (i+1)).trans sum))
  have hm : readNat l.reverse i=cleanMinFac (g (i+1)) :=
    (readRevSub l i live).trans (factorDigit n _ jlive)
  have qg : QGraphPA (g (i+1)) (readNat l.reverse i) (g i) :=
    Eq.mpr (congrArg₂ (QGraphPA (g (i+1))) hm hq) (quotGraphPA (g (i+1)) (cleanMinFac (g (i+1))))
  apply reject qg
  intro reject'
  apply reject' (Eq.mpr (congrArg (fun m=>DvdGraphPA m (g (i+1))) hm) (dvdGraphPA (cleanMinFacDvd (g (i+1)))))
  intro reject''
  exact reject'' (tf (i+1) fresh) (tg (i+1) fresh)

abbrev FactorProductLaw := ∀ a c d e l x y : Nat,
    Cell a c 0 1 → Cell d e 0 1 → Cell a c l x → Cell d e l y → FactorReverseStep a c d e l → x=y

theorem cleanFactorsProductValue (app : AppendLaw) (claim : FactorProductLaw) (n : Nat) (hn : n≠0) :
    prodNat (cleanPrimeFactorsList n)=n := by
  apply Decidable.byContradiction
  intro bad
  let l := cleanPrimeFactorsList n
  let f := foldScan (fun x y=>y*x) l.reverse 1
  let g := fun i=>factorScan n (l.length-i)
  apply withTwoTables app l.length f g
  intro a c d e tf tg
  have g0 : g 0=1 := factorScanEnd n (Nat.pos_of_ne_zero hn)
  have gn : g l.length=n := congrArg (factorScan n) (Nat.sub_self l.length)
  have res := claim a c d e l.length (f l.length) (g l.length) (firstCell tf)
    (Eq.mp (congrArg (Cell d e 0) g0) (firstCell tg)) (lastCell tf) (lastCell tg) (reverseFactorStepLaw n a c d e tf tg)
  have ef : f l.length=prodNat l := revScanEnd (fun x y=>y*x) l 1
  exact bad (ef.symm.trans (res.trans gn))

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem prodPermValue {l r : List Nat} (h : l.Perm r) : prodNat l=prodNat r := by
  induction h with
  | nil => rfl
  | cons x h ih => exact congrArg (x*·) ih
  | swap x y l =>
    exact (mulAssoc _ _ _).symm.trans ((congrArg (fun t=>t*prodNat l) (Nat.mul_comm _ _)).trans (mulAssoc _ _ _))
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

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

abbrev NoSmallPA (n k : Nat) := ∀ d : Nat, NLt 1 d → NLt d k → DvdGraphPA d n → False
abbrev LeastFactorPA (n m : Nat) := NPair (NLt 1 m) (NPair (DvdGraphPA m n) (NoSmallPA n m))
abbrev PrimePA (p : Nat) := NPair (NLt 1 p) (∀ d : Nat, DvdGraphPA d p → d≠1 → d=p)

abbrev MinBaseLaw := ∀ n : Nat, (DvdGraphPA 2 n → False) → NoSmallPA n 3
abbrev MinEvenLaw := ∀ n : Nat, DvdGraphPA 2 n → LeastFactorPA n 2
abbrev MinAdvanceLaw := ∀ n t : Nat, NoSmallPA n (2*t+1) → (DvdGraphPA (2*t+1) n → False) →
    (DvdGraphPA 2 n → False) → NoSmallPA n ((2*t+1)+2)
abbrev MinTerminalLaw := ∀ n k : Nat, NLt 1 n → NLt 1 k → NLt n (k*k) → NoSmallPA n k → LeastFactorPA n n

theorem noDvdGraph {m n : Nat} (h : ¬ m∣n) : DvdGraphPA m n → False :=
  fun d=>d (fun q e=>h ⟨q,e.symm⟩)

theorem minSearchGoLeast (advance : MinAdvanceLaw) (terminal : MinTerminalLaw)
    (n t fuel : Nat) (h : minFacMeasure n (2*t+1)<fuel) (hn : 2≤n) (hk : 2≤2*t+1)
    (noTwo : ¬ 2∣n) (prior : NoSmallPA n (2*t+1)) :
    LeastFactorPA n (WellFounded.Nat.fix.go (minFacMeasure n) (cleanMinFacStep n) fuel (2*t+1) h) := by
  induction fuel generalizing t with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    let k := 2*t+1
    change LeastFactorPA n (if h1 : n<k*k then n else
      @dite Nat (k∣n) (cleanDvdDec k n) (fun _=>k)
        (fun _=>WellFounded.Nat.fix.go (minFacMeasure n) (cleanMinFacStep n) f (k+2)
          (Nat.lt_of_lt_of_le (minFacMeasureDecrease n k h1) (Nat.le_of_lt_succ h))))
    by_cases h1 : n<k*k
    · rw [dif_pos h1]
      exact terminal n k ((nLtIff _ _).mpr hn) ((nLtIff _ _).mpr hk) ((nLtIff _ _).mpr h1) prior
    · rw [dif_neg h1]
      let : Decidable (k∣n) := cleanDvdDec k n
      by_cases h2 : k∣n
      · rw [dif_pos h2]
        intro reject
        apply reject ((nLtIff _ _).mpr hk)
        intro reject'
        exact reject' (dvdGraphPA h2) prior
      · rw [dif_neg h2]
        exact ih (t+1) _ (Nat.le_trans hk (Nat.le_add_right k 2))
          (advance n t prior (noDvdGraph h2) (noDvdGraph noTwo))

theorem minFacLeastValue (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (n : Nat) (hn : 2≤n) : LeastFactorPA n (cleanMinFac n) := by
  unfold cleanMinFac
  let : Decidable (2∣n) := cleanDvdDec 2 n
  by_cases h : 2∣n
  · rw [if_pos h]
    exact evenLaw n (dvdGraphPA h)
  · rw [if_neg h]
    unfold cleanMinFacAux WellFounded.Nat.fix
    exact minSearchGoLeast advance terminal n 1 _ _ hn (Nat.le_succ _) h (base n (noDvdGraph h))

theorem factorScanLive (n i : Nat) (hi : i<(cleanPrimeFactorsList n).length) : 2≤factorScan n i := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    cases n with
    | zero =>
      rw [cleanFactorsZero] at hi
      exact False.elim (Nat.not_lt_zero _ hi)
    | succ n =>
      cases n with
      | zero =>
        rw [cleanFactorsOne] at hi
        exact False.elim (Nat.not_lt_zero _ hi)
      | succ n =>
        let m := cleanMinFac (n+2)
        have h2 : 2≤n+2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
        rw [cleanFactorsTwoStep] at hi
        cases i with
        | zero => exact h2
        | succ i =>
          exact Eq.mpr (congrArg (Nat.le 2) (factorScanShift (n+2) i))
            (ih ((n+2)/m) (digitDecrease (cleanMinFacLower _ h2) (Nat.succ_pos n.succ)) i (Nat.lt_of_succ_lt_succ hi))

abbrev FactorLeastRows (a b n : Nat) := ∀ i m : Nat, NLt i n → Cell a b i m → NEx fun q=>LeastFactorPA q m

theorem factorLeastRowsValue (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (n a b : Nat)
    (tf : Table a b (cleanPrimeFactorsList n).length (readNat (cleanPrimeFactorsList n))) :
    FactorLeastRows a b (cleanPrimeFactorsList n).length := by
  intro i m hi hm reject
  have live := (nLtIff _ _).mp hi
  have eq := (cellUnique hm (tf i hi)).trans (factorDigit n i live)
  exact reject (factorScan n i) (Eq.mpr (congrArg (LeastFactorPA (factorScan n i)) eq)
    (minFacLeastValue base evenLaw advance terminal (factorScan n i) (factorScanLive n i live)))

abbrev FactorPrimeMemberLaw := ∀ a b n i m : Nat, NLt i n → Cell a b i m → FactorLeastRows a b n → PrimePA m

@[instance_reducible] def factorMonoid : Monoid Nat where
  mul := Nat.mul
  mul_assoc := mulAssoc
  one := 1
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  npow := fun k x=>Nat.pow x k
  npow_zero := fun _x=>rfl
  npow_succ := fun _k _x=>rfl

abbrev factorPrime (n : Nat) := @Irreducible Nat factorMonoid n
abbrev factorUnit (n : Nat) := @IsUnit Nat factorMonoid n

theorem factorUnitOne (n : Nat) : factorUnit n ↔ n=1 := by
  constructor
  · rintro ⟨u,rfl⟩
    have e : u.val*u.inv=1 := u.val_inv
    have h1 : 0<u.val := Nat.pos_of_ne_zero (fun hz=>by rw [hz,Nat.zero_mul] at e; cases e)
    have h2 : 0<u.inv := Nat.pos_of_ne_zero (fun hz=>by rw [hz,Nat.mul_zero] at e; cases e)
    have le1 : u.val*1≤u.val*u.inv := Nat.mul_le_mul_left u.val h2
    have le2 : u.val≤u.val*u.inv := Eq.mp (congrArg (fun t=>t≤u.val*u.inv) (Nat.mul_one u.val)) le1
    have le : u.val≤1 := Nat.le_trans le2 (Nat.le_of_eq e)
    exact Nat.le_antisymm le h1
  · intro e; cases e
    exact ⟨⟨1,1,rfl,rfl⟩,rfl⟩

theorem primePAValue (p : Nat) (h : PrimePA p) : factorPrime p := by
  have hp : 1<p := by
    apply Decidable.byContradiction
    intro bad
    apply h
    intro lo _
    exact bad ((nLtIff _ _).mp lo)
  constructor
  · intro u; exact Nat.ne_of_gt hp ((factorUnitOne p).mp u)
  · intro a b e
    by_cases ha : a=1
    · exact Or.inl ((factorUnitOne a).mpr ha)
    · apply Or.inr
      have ae : a=p := by
        apply Decidable.byContradiction
        intro bad
        apply h
        intro _ claim
        exact bad (claim a (dvdGraphPA ⟨b,e⟩) ha)
      have eq : p*b=p*1 := (Eq.mp (congrArg (fun t=>p=t*b) ae) e).symm.trans (Nat.mul_one _).symm
      exact (factorUnitOne b).mpr (Nat.eq_of_mul_eq_mul_left (Nat.lt_trans (Nat.zero_lt_succ _) hp) eq)

theorem factorPrimeMemberValue (app : AppendLaw) (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (claim : FactorPrimeMemberLaw) {n p : Nat} (h : p∈cleanPrimeFactorsList n) :
    factorPrime p := by
  obtain ⟨i,hi,e⟩ := indexOfMem h
  -- The negative table continuation is discharged separately for each stable
  -- arithmetic component of the exact normalized prime predicate.
  have negPrime : (PrimePA p → False) → False := by
    intro deny
    apply tableExists app (readNat (cleanPrimeFactorsList n)) (cleanPrimeFactorsList n).length
    intro a no
    apply no
    intro b tf
    have cell : Cell a b i p := Eq.mp (congrArg (Cell a b i) e) (tf i ((nLtIff _ _).mpr hi))
    exact deny (claim a b (cleanPrimeFactorsList n).length i p ((nLtIff _ _).mpr hi) cell (factorLeastRowsValue base evenLaw advance terminal n a b tf))
  constructor
  · intro u
    apply negPrime
    intro q
    exact (primePAValue p q).not_isUnit u
  · intro a b e
    by_cases ha : a=1
    · exact Or.inl ((factorUnitOne a).mpr ha)
    · apply Or.inr
      apply (factorUnitOne b).mpr
      apply Decidable.byContradiction
      intro nb
      apply negPrime
      intro q
      cases (primePAValue p q).isUnit_or_isUnit e with
      | inl u => exact ha ((factorUnitOne a).mp u)
      | inr u => exact nb ((factorUnitOne b).mp u)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem factorPrimeLower (p : Nat) (h : factorPrime p) : 1<p := by
  cases p with
  | zero =>
    cases h.isUnit_or_isUnit (a:=0) (b:=0) rfl with
    | inl u => exact False.elim (Nat.noConfusion ((factorUnitOne 0).mp u))
    | inr u => exact False.elim (Nat.noConfusion ((factorUnitOne 0).mp u))
  | succ p =>
    cases p with
    | zero => exact False.elim (h.not_isUnit ((factorUnitOne 1).mpr rfl))
    | succ p => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le p))

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev ProductInputStep (a b c d l : Nat) := ∀ i x y, NLt i l → Cell a b i x → Cell c d i y →
    Cell a b (i+1) (y*x)

abbrev ProductMemberDvdLaw := ∀ a b c d l z : Nat, Cell a b 0 1 → Cell a b l z →
    ProductInputStep a b c d l → ∀ i y, NLt i l → Cell c d i y → DvdGraphPA y z

theorem productInputLaw (a b c d : Nat) (l : List Nat)
    (tf : Table a b (l.length+1) (foldScan (fun x y=>y*x) l.reverse 1))
    (tg : Table c d (l.length+1) (readNat l.reverse)) :
    ProductInputStep a b c d l.length := by
  intro i x y hi hx hy
  have il := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
  have ex := cellUnique hx (tf i old)
  have ey := cellUnique hy (tg i old)
  cases ex; cases ey
  exact tf (i+1) fresh

theorem memberProductDvdValue (app : AppendLaw) (claim : ProductMemberDvdLaw)
    (l : List Nat) (x : Nat) (hx : x∈l) : x∣prodNat l := by
  let : Decidable (x∣prodNat l) := cleanDvdDec x (prodNat l)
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
  let f := foldScan (fun x y=>y*x) l.reverse 1
  let g := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a c d e tf tg
  have cell : Cell d e i x := Eq.mp (congrArg (Cell d e i) er) (tg i ((nLtIff _ _).mpr (Nat.lt_trans hi (Nat.lt_succ_self _))))
  have p := claim a c d e l.length (f l.length) (firstCell tf) (lastCell tf)
    (productInputLaw a c d e l tf tg) i x ((nLtIff _ _).mpr hi) cell
  apply p
  intro q eq
  exact bad ⟨q, (revScanEnd (fun x y=>y*x) l 1).symm.trans eq.symm⟩

theorem factorMemberNonzero {n p : Nat} (h : p∈cleanPrimeFactorsList n) : n≠0 := by
  intro e
  cases e
  rw [cleanFactorsZero] at h
  cases h

theorem factorMemberDvdValue (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    {n p : Nat} (h : p∈cleanPrimeFactorsList n) : p∣n :=
  Eq.mp (congrArg (fun x=>p∣x) (cleanFactorsProductValue app product n (factorMemberNonzero h)))
    (memberProductDvdValue app member (cleanPrimeFactorsList n) p h)

abbrev DvdMemberLeLaw := ∀ p n : Nat, DvdGraphPA p n → n≠0 → NLe p n

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev DvdLeastPrimeLaw := ∀ n p : Nat, LeastFactorPA n p → PrimePA p

theorem primePAFromValue (p : Nat) (hp : factorPrime p) : PrimePA p := by
  intro reject
  apply reject ((nLtIff _ _).mpr (factorPrimeLower p hp))
  intro d dvd nd1
  apply Decidable.byContradiction
  intro bad
  apply dvd
  intro q e
  cases hp.isUnit_or_isUnit e.symm with
  | inl u => exact nd1 ((factorUnitOne d).mp u)
  | inr u =>
    have q1 := (factorUnitOne q).mp u
    exact bad (((congrArg (d*·) q1).trans (Nat.mul_one d)).symm.trans e)

theorem factorPrimeAtMember (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw) {n p : Nat} (h:p∈cleanPrimeFactorsList n) :
    factorPrime p := by
  obtain ⟨i,hi,e⟩ := indexOfMem h
  have eq := e.symm.trans (factorDigit n i hi)
  exact Eq.mpr (congrArg factorPrime eq) (primePAValue _ (leastPrime _ _ (minFacLeastValue base evenLaw advance terminal _ (factorScanLive n i hi))))

abbrev PrimeRows (a b n : Nat) := ∀ i x, NLt i n → Cell a b i x → PrimePA x

theorem factorPrimeReverseRows (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw) (n a b : Nat)
    (tf : Table a b ((cleanPrimeFactorsList n).length+1) (readNat (cleanPrimeFactorsList n).reverse)) :
    PrimeRows a b (cleanPrimeFactorsList n).length := by
  intro i x hi hx
  let l := cleanPrimeFactorsList n
  have il := (nLtIff _ _).mp hi
  have e := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
  let j := l.length-(i+1)
  have jlive : j<l.length := by
    have sum := addSub il
    have hlt := Nat.add_lt_add_left (Nat.zero_lt_succ i) j
    rw [Nat.add_zero] at hlt
    exact Nat.lt_of_lt_of_le hlt (Nat.le_of_eq ((Nat.add_comm j (i+1)).trans sum))
  have ev := e.trans ((readRevSub l i il).trans (factorDigit n j jlive))
  exact Eq.mpr (congrArg PrimePA ev) (leastPrime (factorScan n j) _ (minFacLeastValue base evenLaw advance terminal _ (factorScanLive n j jlive)))

abbrev PrimeDivisorOccurrenceLaw := ∀ a b c d n p z : Nat, PrimePA p → Cell a b 0 1 → Cell a b n z →
    DvdGraphPA p z → ProductInputStep a b c d n → PrimeRows c d n →
    NEx fun i=>NPair (NLt i n) (Cell c d i p)

def factorsMemDec (x : Nat) (l : List Nat) : Decidable (x∈l) :=
  match l with
  | [] => isFalse (fun h=>by cases h)
  | y::l =>
    if e : x=y then isTrue (Eq.mpr (congrArg (fun t=>t∈y::l) e) (List.Mem.head l))
    else
      match factorsMemDec x l with
      | isTrue h => isTrue (List.Mem.tail y h)
      | isFalse h => isFalse (fun m=>by cases m with
                             | head => exact e rfl
                             | tail _ m => exact h m)

theorem factorPrimeDvdMemberValue (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw)
    (leastPrime : DvdLeastPrimeLaw) (occurs : PrimeDivisorOccurrenceLaw) {n p : Nat}
    (hn : n≠0) (hp : factorPrime p) (hdvd : p∣n) : p∈cleanPrimeFactorsList n := by
  let : Decidable (p∈cleanPrimeFactorsList n) := factorsMemDec p (cleanPrimeFactorsList n)
  apply Decidable.byContradiction
  intro bad
  let l := cleanPrimeFactorsList n
  let f := foldScan (fun x y=>y*x) l.reverse 1
  let g := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a b c d tf tg
  have e : f l.length=n := (revScanEnd (fun x y=>y*x) l 1).trans (cleanFactorsProductValue app product n hn)
  have dp : DvdGraphPA p (f l.length) := Eq.mpr (congrArg (DvdGraphPA p) e) (dvdGraphPA hdvd)
  apply occurs a b c d l.length p (f l.length) (primePAFromValue p hp) (firstCell tf) (lastCell tf) dp
    (productInputLaw a b c d l tf tg) (factorPrimeReverseRows base evenLaw advance terminal leastPrime n c d tg)
  intro i reject
  apply reject
  intro live cell
  have il := (nLtIff _ _).mp live
  have e := cellUnique cell (tg i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
  exact bad (Eq.mpr (congrArg (fun x=>x∈l) e) (readReverseMem l i il))

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem primeRowsOrdValue (l : List Nat) (h : ∀ x∈l,factorPrime x) (a b : Nat)
    (tf : Table a b (l.length+1) (readNat l.reverse)) : PrimeRows a b l.length := by
  intro i x hi hx
  have il := (nLtIff _ _).mp hi
  have e := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
  exact primePAFromValue x (h x (Eq.mpr (congrArg (fun t=>t∈l) e) (readReverseMem l i il)))

theorem primeProductOccurrenceValue (app : AppendLaw) (occurs : PrimeDivisorOccurrenceLaw)
    (l : List Nat) (p : Nat) (hp : factorPrime p) (hdvd : p∣prodNat l)
    (hl : ∀ x∈l,factorPrime x) : p∈l := by
  let : Decidable (p∈l) := factorsMemDec p l
  apply Decidable.byContradiction
  intro bad
  let f := foldScan (fun x y=>y*x) l.reverse 1
  let g := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a b c d tf tg
  have e : f l.length=prodNat l := revScanEnd (fun x y=>y*x) l 1
  have dp : DvdGraphPA p (f l.length) := Eq.mpr (congrArg (DvdGraphPA p) e) (dvdGraphPA hdvd)
  apply occurs a b c d l.length p (f l.length) (primePAFromValue p hp) (firstCell tf) (lastCell tf) dp
    (productInputLaw a b c d l tf tg) (primeRowsOrdValue l hl c d tg)
  intro i reject
  apply reject
  intro live cell
  have il := (nLtIff _ _).mp live
  have e := cellUnique cell (tg i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
  exact bad (Eq.mpr (congrArg (fun x=>x∈l) e) (readReverseMem l i il))

theorem permSplitMember {l : List Nat} {p : Nat} (h:p∈l) :
    ∃ r : List Nat, l.Perm (p::r) ∧ ∀ x∈r,x∈l := by
  induction h with
  | head l => exact ⟨l,List.Perm.refl _,fun x hx=>List.Mem.tail _ hx⟩
  | tail y h ih =>
    obtain ⟨r,pr,sub⟩ := ih
    refine ⟨y::r,(List.Perm.cons y pr).trans (List.Perm.swap p y r),?_⟩
    intro x hx
    cases hx with
    | head => exact List.Mem.head _
    | tail _ hx => exact List.Mem.tail y (sub x hx)

abbrev ProductCancelLaw := ∀ p x y : Nat, NLt 0 p → p*x=p*y → x=y

theorem primeProductPermValue (app : AppendLaw) (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw)
    (l r : List Nat) (hl : ∀ x∈l,factorPrime x) (hr : ∀ x∈r,factorPrime x)
    (e : prodNat l=prodNat r) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact List.Perm.nil
    | cons x r =>
      have eq : x*prodNat r=1 := e.symm
      have u : factorUnit x := ⟨⟨x,prodNat r,eq,(Nat.mul_comm _ _).trans eq⟩,rfl⟩
      exact False.elim ((hr x (List.Mem.head _)).not_isUnit u)
  | cons x l ih =>
    have hp := hl x (List.Mem.head _)
    have d : x∣prodNat r := ⟨prodNat l,e.symm⟩
    have mem := primeProductOccurrenceValue app occurs r x hp d hr
    obtain ⟨s,perm,sub⟩ := permSplitMember mem
    have e' : x*prodNat l=x*prodNat s := e.trans (prodPermValue perm)
    have equal := cancel x _ _ ((nLtIff _ _).mpr (Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower x hp))) e'
    have tail := ih s (fun y hy=>hl y (List.Mem.tail x hy)) (fun y hy=>hr y (sub y hy)) equal
    exact (List.Perm.cons x tail).trans perm.symm

theorem prodPrimePos (l : List Nat) (h : ∀ x∈l,factorPrime x) : 0<prodNat l := by
  induction l with
  | nil => exact Nat.zero_lt_succ _
  | cons x l ih =>
    exact Nat.mul_pos (Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower x (h x (List.Mem.head _)))) (ih (fun y hy=>h y (List.Mem.tail x hy)))

theorem factorUniqueValue (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw)
    (n : Nat) (l : List Nat) (e : prodNat l=n) (h : ∀ p∈l,factorPrime p) : l.Perm (cleanPrimeFactorsList n) := by
  have hn : n≠0 := Nat.ne_of_gt (Eq.mp (congrArg (Nat.lt 0) e) (prodPrimePos l h))
  exact primeProductPermValue app occurs cancel l (cleanPrimeFactorsList n) h
    (fun p hp=>factorPrimeAtMember base evenLaw advance terminal leastPrime hp) (e.trans (cleanFactorsProductValue app product n hn).symm)

theorem prodAppendClean (l r : List Nat) : prodNat (l++r)=prodNat l*prodNat r := by
  induction l with
  | nil => exact (Nat.one_mul _).symm
  | cons x l ih => exact (congrArg (x*·) ih).trans (mulAssoc x _ _).symm

theorem memAppendCases {l r : List Nat} {x : Nat} (h : x∈l++r) : x∈l ∨ x∈r := by
  induction l with
  | nil => exact Or.inr h
  | cons a l ih =>
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h =>
      cases ih h with
      | inl h => exact Or.inl (List.Mem.tail a h)
      | inr h => exact Or.inr h

theorem factorPermMulValue (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw)
    (a b : Nat) (ha : a≠0) (hb : b≠0) : (cleanPrimeFactorsList (a*b)).Perm (cleanPrimeFactorsList a++cleanPrimeFactorsList b) := by
  have e : prodNat (cleanPrimeFactorsList a++cleanPrimeFactorsList b)=a*b :=
    (prodAppendClean _ _).trans (congrArg₂ Nat.mul (cleanFactorsProductValue app product a ha) (cleanFactorsProductValue app product b hb))
  have hp : ∀ x∈cleanPrimeFactorsList a++cleanPrimeFactorsList b,factorPrime x := by
    intro x hx
    cases memAppendCases hx with
    | inl h => exact factorPrimeAtMember base evenLaw advance terminal leastPrime h
    | inr h => exact factorPrimeAtMember base evenLaw advance terminal leastPrime h
  exact (factorUniqueValue app product base evenLaw advance terminal leastPrime occurs cancel (a*b) _ e hp).symm

theorem prodReplicateClean (n p : Nat) : prodNat (List.replicate n p)=Nat.pow p n := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (p*·) ih).trans (Nat.mul_comm _ _)

theorem replicateMemValue {n p x : Nat} (h:x∈List.replicate n p) : x=p := by
  induction n with
  | zero => cases h
  | succ n ih =>
    cases h with
    | head => rfl
    | tail _ h => exact ih h

theorem listAllReplicate (l : List Nat) (p : Nat) (h : ∀ x∈l,x=p) : l=List.replicate l.length p := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg₂ List.cons (h x (List.Mem.head _)) (ih (fun y hy=>h y (List.Mem.tail x hy)))

theorem permMemValue {l r : List Nat} (h : l.Perm r) {x : Nat} (hx:x∈l) : x∈r := by
  induction h with
  | nil => cases hx
  | cons a h ih =>
    cases hx with
    | head => exact List.Mem.head _
    | tail _ hx => exact List.Mem.tail a (ih hx)
  | swap a b l =>
    cases hx with
    | head => exact List.Mem.tail a (List.Mem.head _)
    | tail _ hx =>
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hx => exact List.Mem.tail a (List.Mem.tail b hx)
  | trans h1 h2 ih1 ih2 => exact ih2 (ih1 hx)

theorem permLenValue {l r : List Nat} (h:l.Perm r) : l.length=r.length := by
  induction h with
  | nil => rfl
  | cons a h ih => exact congrArg Nat.succ ih
  | swap a b l => rfl
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem replicateLenClean (n p : Nat) : (List.replicate n p).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem factorPowValue (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw)
    (p : Nat) (hp : factorPrime p) (n : Nat) : cleanPrimeFactorsList (Nat.pow p n)=List.replicate n p := by
  have perm := factorUniqueValue app product base evenLaw advance terminal leastPrime occurs cancel (Nat.pow p n) (List.replicate n p)
    (prodReplicateClean n p) (fun x hx=>Eq.mpr (congrArg factorPrime (replicateMemValue hx)) hp)
  let l := cleanPrimeFactorsList (Nat.pow p n)
  have h : ∀ x∈l,x=p := fun x hx=>replicateMemValue (permMemValue perm.symm hx)
  have len : l.length=n := (permLenValue perm.symm).trans (replicateLenClean n p)
  exact (listAllReplicate l p h).trans (congrArg (fun k=>List.replicate k p) len)

theorem factorUniquePrimePowerValue (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw)
    (leastPrime : DvdLeastPrimeLaw) (n p : Nat) (hn : n≠0)
    (h : ∀ {d : Nat},factorPrime d → d∣n → d=p) : n=Nat.pow p (cleanPrimeFactorsList n).length := by
  let l := cleanPrimeFactorsList n
  have eq := listAllReplicate l p (fun x hx=>h (factorPrimeAtMember base evenLaw advance terminal leastPrime hx)
    (factorMemberDvdValue app product member hx))
  exact (cleanFactorsProductValue app product n hn).symm.trans ((congrArg prodNat eq).trans (prodReplicateClean l.length p))

def permCount (x : Nat) : List Nat → Nat
  | [] => 0
  | y::ys => if x=y then (permCount x ys)+1 else permCount x ys

theorem permCountZero (x : Nat) (l : List Nat) (h : x∉l) : permCount x l=0 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    have ne : x≠y := fun eq=>h (Eq.mpr (congrArg (fun t=>t∈y::ys) eq) (List.Mem.head _))
    exact (if_neg ne).trans (ih (fun hm=>h (List.Mem.tail y hm)))

theorem permCountPos {x : Nat} {l : List Nat} (h : x∈l) : 0<permCount x l := by
  induction h with
  | head ys =>
    change 0 < (if x=x then permCount x ys+1 else permCount x ys)
    exact Eq.mpr (congrArg (Nat.lt 0) (if_pos rfl)) (Nat.zero_lt_succ _)
  | tail y hm ih =>
    change 0 < (if x=y then permCount x _+1 else permCount x _)
    by_cases e : x=y
    · exact Eq.mpr (congrArg (Nat.lt 0) (if_pos e)) (Nat.zero_lt_succ _)
    · exact Eq.mpr (congrArg (Nat.lt 0) (if_neg e)) ih

theorem permCountPerm {l r : List Nat} (h : l.Perm r) (x : Nat) : permCount x l=permCount x r := by
  induction h with
  | nil => rfl
  | cons y h ih =>
    change (if x=y then permCount x _+1 else permCount x _)=(if x=y then permCount x _+1 else permCount x _)
    exact congrArg (fun n=>if x=y then n+1 else n) ih
  | swap a b l =>
    change (if x=b then (if x=a then permCount x l+1 else permCount x l)+1 else (if x=a then permCount x l+1 else permCount x l))=
      (if x=a then (if x=b then permCount x l+1 else permCount x l)+1 else (if x=b then permCount x l+1 else permCount x l))
    by_cases ea : x=a
    · by_cases eb : x=b
      · repeat first | rw [if_pos ea] | rw [if_pos eb]
      · repeat first | rw [if_pos ea] | rw [if_neg eb]
    · by_cases eb : x=b
      · repeat first | rw [if_neg ea] | rw [if_pos eb]
      · repeat first | rw [if_neg ea] | rw [if_neg eb]
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem permCountComplete (l r : List Nat) (h : ∀ x,permCount x l=permCount x r) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact List.Perm.nil
    | cons x r =>
      have hp := permCountPos (x:=x) (List.Mem.head r)
      exact False.elim (Nat.ne_of_gt hp (h x).symm)
  | cons x l ih =>
    have mem : x∈r := by
      let : Decidable (x∈r) := factorsMemDec x r
      apply Decidable.byContradiction
      intro hn
      exact Nat.ne_of_gt (permCountPos (List.Mem.head l)) ((h x).trans (permCountZero x r hn))
    obtain ⟨s,ps,hs⟩ := permSplitMember mem
    have tail : ∀ y,permCount y l=permCount y s := by
      intro y
      have e := (h y).trans (permCountPerm ps y)
      by_cases he : y=x
      · change (if y=x then permCount y l+1 else permCount y l)=(if y=x then permCount y s+1 else permCount y s) at e
        rw [if_pos he,if_pos he] at e
        exact Nat.succ.inj e
      · change (if y=x then permCount y l+1 else permCount y l)=(if y=x then permCount y s+1 else permCount y s) at e
        rw [if_neg he,if_neg he] at e
        exact e
    exact (List.Perm.cons x (ih s tail)).trans ps.symm

def restrictedCountDec (l r : List Nat) : (k : List Nat) → Decidable (∀ x∈k,permCount x l=permCount x r)
  | [] => isTrue (fun _ h=> nomatch h)
  | a::as => match Nat.decEq (permCount a l) (permCount a r), restrictedCountDec l r as with
    | isTrue ha,isTrue hs => isTrue (fun x hx=> by cases hx with
      | head => exact ha
      | tail _ hx => exact hs x hx)
    | isFalse na,_ => isFalse (fun h=>na (h a (List.Mem.head _)))
    | _,isFalse ns => isFalse (fun h=>ns (fun x hx=>h x (List.Mem.tail a hx)))

def cleanPermDec (l r : List Nat) : Decidable (l.Perm r) :=
  match restrictedCountDec l r l,restrictedCountDec l r r with
  | isTrue hl,isTrue hr => isTrue (permCountComplete l r (fun x=>by
      let : Decidable (x∈l) := factorsMemDec x l
      let : Decidable (x∈r) := factorsMemDec x r
      by_cases hxl:x∈l
      · exact hl x hxl
      · by_cases hxr:x∈r
        · exact hr x hxr
        · exact (permCountZero x l hxl).trans (permCountZero x r hxr).symm))
  | isFalse nl,_ => isFalse (fun h=>nl (fun x _=>permCountPerm h x))
  | _,isFalse nr => isFalse (fun h=>nr (fun x _=>permCountPerm h x))

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem factorBaseFromPA (n : Nat) (h : NLt 1 n → False) : cleanPrimeFactorsList n=[] := by
  apply Decidable.byContradiction
  intro bad
  have live : 0<(cleanPrimeFactorsList n).length := by
    cases eq : cleanPrimeFactorsList n with
    | nil => exact False.elim (bad eq)
    | cons a l => exact Nat.zero_lt_succ _
  exact h ((nLtIff _ _).mpr (factorScanLive n 0 live))

abbrev RecQuotLaw := ∀ n m q : Nat, NLt 1 n → NLt 1 m → QGraphPA n m q → NLt q n

theorem factorRecStepFromPA (law : RecQuotLaw) (n : Nat) :
    cleanPrimeFactorsList (n+2)=cleanMinFac (n+2)::cleanPrimeFactorsList ((n+2)/cleanMinFac (n+2)) := by
  let m := cleanMinFac (n+2)
  let q := (n+2)/m
  have lower : 1<n+2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
  have ml : 1<m := cleanMinFacLower (n+2) lower
  have dec : q<n+2 := (nLtIff _ _).mp (law _ _ _ ((nLtIff _ _).mpr lower)
    ((nLtIff _ _).mpr ml) (quotGraphPA (n+2) m))
  have e := factorsFuel (n+3) (n+2) (Nat.lt_succ_self _)
  rw [factorsGoTwo] at e
  have tail := factorsFuel (n+2) q dec
  exact e.trans (congrArg (List.cons m) tail.symm)

end Peanlib.ScopeListSum


set_option linter.style.haveILetI false
local instance (priority := 2000) : HPow Nat Nat Nat := ⟨Nat.pow⟩



/- Lemmas used for comparing an exported theorem to a familiar Lean
   statement. There is no import of Mathlib and no reference to a theorem
   being ported. The independent PA derivation needs none of this file. -/
namespace Peanlib.Compare
set_option genInjectivity false

def delta (x y : Nat) : Nat := x - y + (y - x)
def below (a b : Nat) : Prop := ∃ k : Nat, a + k = b
def gap (a b z : Nat) : Prop := (a + z = b → False) → b + z = a

theorem leIff (x y : Nat) : below x y ↔ x ≤ y :=
  ⟨fun ⟨_, e⟩ => Nat.le.intro e, Nat.le.dest⟩

theorem ltIff (x y : Nat) : below x.succ y ↔ x < y :=
  leIff _ _

theorem dvdIff (x y : Nat) : (∃ z : Nat, x * z = y) ↔ x ∣ y :=
  ⟨fun ⟨z,e⟩ => ⟨z,e.symm⟩, fun ⟨z,e⟩ => ⟨z,e.symm⟩⟩

theorem biIff {P Q R S : Prop} (h : P ↔ R) (k : Q ↔ S) :
    ((P → Q) ∧ (Q → P)) ↔ (R ↔ S) :=
  ⟨fun f => ⟨(imp_congr h k).mp f.1, (imp_congr k h).mp f.2⟩,
   fun f => ⟨(imp_congr h k).mpr f.mp, (imp_congr k h).mpr f.mpr⟩⟩

theorem orIff (em : ∀ P : Prop, P ∨ ¬P) {P Q R S : Prop} (h : P ↔ R) (k : Q ↔ S) :
    ((P → False) → Q) ↔ (R ∨ S) :=
  ⟨fun f => (em P).elim (fun p => .inl (h.mp p)) (fun n => .inr (k.mp (f n))),
   fun f n => f.elim (fun r => False.elim (n (h.mpr r))) k.mpr⟩

-- Prove these calculations from the recursion equations to avoid
-- importing extensionality through simplification lemmas.
theorem subZero {x y : Nat} (h : x ≤ y) : x - y = 0 := by
  induction x generalizing y with
  | zero => exact Nat.zero_sub _
  | succ x ih =>
    cases y with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ y => exact (Nat.succ_sub_succ x y).trans (ih (Nat.le_of_succ_le_succ h))

theorem undo (x z : Nat) : x + z - x = z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih =>
    exact (congrArg (fun a => a - x.succ) (Nat.succ_add x z)).trans
      ((Nat.succ_sub_succ (x + z) x).trans ih)

theorem readSub {x y z : Nat} (h : x + z = y) : z = y - x :=
  (undo x z).symm.trans (congrArg (fun a => a - x) h)

theorem addSub {x y : Nat} (h : x ≤ y) : x + (y - x) = y :=
  let ⟨_,h⟩ := Nat.le.dest h
  (congrArg (fun a => x + a) (readSub h)).symm.trans h

theorem subIff (x y z : Nat) :
    ((below y x → y + z = x) ∧ (below x y → z = 0)) ↔ z = x - y := by
  constructor
  · intro h
    exact (Nat.le_total y x).elim
      (fun g => readSub (h.1 (Nat.le.dest g)))
      (fun g => (h.2 (Nat.le.dest g)).trans (subZero g).symm)
  · intro h
    subst z
    exact ⟨fun g => addSub ((leIff _ _).mp g), fun g => subZero ((leIff _ _).mp g)⟩

theorem distIff (x y z : Nat) : gap x y z ↔ z = delta x y := by
  constructor
  · intro h
    by_cases f : x + z = y
    · have e := subZero (Nat.le.intro f)
      exact (readSub f).trans ((Nat.zero_add _).symm.trans
        (congrArg (fun a => a + (y - x)) e.symm))
    · have g := h f
      exact (readSub g).trans (congrArg (fun a => (x - y) + a) (subZero (Nat.le.intro g)).symm)
  · intro h
    subst z
    intro f
    cases Nat.le_total x y with
    | inl le =>
      have e : delta x y = y - x :=
        (congrArg (fun a => a + (y - x)) (subZero le)).trans (Nat.zero_add _)
      exact False.elim (f ((congrArg (fun a => x + a) e).trans (addSub le)))
    | inr le =>
      have e : delta x y = x - y := congrArg (fun a => (x - y) + a) (subZero le)
      exact (congrArg (fun a => y + a) e).trans (addSub le)

theorem minRight {x y : Nat} (g : y ≤ x) : min x y = y := by
  by_cases h : x ≤ y
  · exact (Nat.min_eq_left h).trans (Nat.le_antisymm h g)
  · exact if_neg h

theorem maxLeft {x y : Nat} (g : y ≤ x) : max x y = x := by
  by_cases h : x ≤ y
  · exact (Nat.max_eq_right h).trans (Nat.le_antisymm g h)
  · exact if_neg h

theorem minIff (x y z : Nat) :
    ((below x y → z = x) ∧ (below y x → z = y)) ↔ z = min x y := by
  constructor
  · intro h
    exact (Nat.le_total x y).elim
      (fun g => (h.1 (Nat.le.dest g)).trans (Nat.min_eq_left g).symm)
      (fun g => (h.2 (Nat.le.dest g)).trans (minRight g).symm)
  · intro h
    exact ⟨fun g => h.trans (Nat.min_eq_left ((leIff _ _).mp g)),
           fun g => h.trans (minRight ((leIff _ _).mp g))⟩

theorem maxIff (x y z : Nat) :
    ((below x y → z = y) ∧ (below y x → z = x)) ↔ z = max x y := by
  constructor
  · intro h
    exact (Nat.le_total x y).elim
      (fun g => (h.1 (Nat.le.dest g)).trans (Nat.max_eq_right g).symm)
      (fun g => (h.2 (Nat.le.dest g)).trans (maxLeft g).symm)
  · intro h
    exact ⟨fun g => h.trans (Nat.max_eq_right ((leIff _ _).mp g)),
           fun g => h.trans (maxLeft ((leIff _ _).mp g))⟩

-- These statements use the unconditional negative export. Recover only
-- the specific decidable facts needed for this arithmetic fragment.
def nle (x y : Nat) : Prop := (∀ k : Nat, x + k = y → False) → False

theorem nleIff (x y : Nat) : nle x y ↔ x ≤ y :=
  ⟨fun h => Decidable.byContradiction (fun bad => h (fun _ e => bad (Nat.le.intro e))),
   fun h bad => let ⟨k,e⟩ := Nat.le.dest h; bad k e⟩

theorem nltIff (x y : Nat) : nle x.succ y ↔ x < y := nleIff _ _

theorem nside (x y a b c d : Nat) :
    (((nle x y → a = b) → (nle y x → c = d) → False) → False) ↔
      ((below x y → a = b) ∧ (below y x → c = d)) := by
  have xy := (nleIff x y).trans (leIff x y).symm
  have yx := (nleIff y x).trans (leIff y x).symm
  exact ⟨fun k => ⟨fun h => Decidable.byContradiction (fun f => k (fun p _ => f (p (xy.mpr h)))),
                    fun h => Decidable.byContradiction (fun f => k (fun _ q => f (q (yx.mpr h))))⟩,
         fun k f => f (fun h => k.1 (xy.mp h)) (fun h => k.2 (yx.mp h))⟩

theorem nsubIff (x y z : Nat) :
    (((nle y x → y + z = x) → (nle x y → z = 0) → False) → False) ↔ z = x - y :=
  (nside _ _ _ _ _ _).trans (subIff x y z)

theorem nminIff (x y z : Nat) :
    (((nle x y → z = x) → (nle y x → z = y) → False) → False) ↔ z = min x y :=
  (nside _ _ _ _ _ _).trans (minIff x y z)

theorem nmaxIff (x y z : Nat) :
    (((nle x y → z = y) → (nle y x → z = x) → False) → False) ↔ z = max x y :=
  (nside _ _ _ _ _ _).trans (maxIff x y z)

-- Quotients and remainders. The fuel arguments in the two Lean
-- definitions decrease in lockstep, so we can reason about both at once.
theorem splitFuel (m : Nat) (hm : 0 < m) (fuel n : Nat) (hn : n < fuel) :
    m * Nat.div.go m hm fuel n hn + Nat.modCore.go m hm fuel n hn = n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go, Nat.modCore.go]
    by_cases h : m ≤ n
    · rw [dif_pos h, dif_pos h, Nat.mul_succ, Nat.add_comm (_ * _), Nat.add_assoc]
      exact (congrArg (fun r => m + r) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h, dif_neg h]
      exact Nat.zero_add _

theorem splitCore {m : Nat} (hm : 0 < m) (n : Nat) :
    m * (n / m) + Nat.modCore n m = n := by
  change m * Nat.div n m + Nat.modCore n m = n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm, dif_pos hm]
  exact splitFuel m hm _ n _

theorem remSmall {m n : Nat} (h : n < m) : Nat.modCore n m = n := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm, Nat.modCore.go, dif_neg (Nat.not_le_of_lt h)]

theorem splitNat {m : Nat} (hm : 0 < m) (n : Nat) :
    m * (n / m) + n % m = n := by
  have e : n % m = Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m ≤ n.succ then Nat.modCore n.succ m else n.succ) = _
      by_cases h : m ≤ n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (fun r => m * (n / m) + r) e).trans (splitCore hm n)

theorem byZero (n : Nat) : n / 0 = 0 := by
  change Nat.div n 0 = _
  unfold Nat.div
  exact dif_neg (Nat.not_lt_zero _)

theorem modZero (n : Nat) : n % 0 = n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if 0 ≤ n.succ then Nat.modCore n.succ 0 else n.succ) = n.succ
    unfold Nat.modCore
    rw [if_pos (Nat.zero_le _), dif_neg (Nat.not_lt_zero _)]

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) :
    m * a + r < m * b + s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m * a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r < m) (hs : s < m)
    (he : m * a + r = m * b + s) : a = b ∧ r = s := by
  have eq : a = b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (smaller h hs))
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (smaller h hr))
  subst b
  exact ⟨rfl,(readSub he).trans (undo _ _)⟩
-- Decide divisibility via the remainder, without an axiom-dependent
-- decision instance. The zero-divisor case is included.
theorem dvdMod (m n : Nat) : m ∣ n ↔ n % m = 0 := by
  constructor
  · rintro ⟨q,hq⟩
    cases m with
    | zero => exact (modZero n).trans (hq.trans (Nat.zero_mul q))
    | succ m =>
      have h := Nat.succ_pos m
      exact (splitUnique (Nat.mod_lt n h) h ((splitNat h n).trans hq)).2
  · intro e
    cases m with
    | zero => exact ⟨0,(modZero n).symm.trans e⟩
    | succ m =>
      exact ⟨n / m.succ,(splitNat (Nat.succ_pos m) n).symm.trans (congrArg (_ + ·) e)⟩

class Stable (P : Prop) : Prop where
  take : (¬¬P) → P

instance eqStable (a b : Nat) : Stable (a = b) := ⟨Decidable.byContradiction⟩
instance ltStable (a b : Nat) : Stable (a < b) := ⟨Decidable.byContradiction⟩
instance leStable (a b : Nat) : Stable (a ≤ b) := ⟨Decidable.byContradiction⟩
instance notStable (p : Prop) : Stable (¬p) := ⟨fun h p => h (fun no => no p)⟩
instance falseStable : Stable False := ⟨fun h => h id⟩
instance dvdStable (a b : Nat) : Stable (a ∣ b) :=
  ⟨fun h => (dvdMod a b).mpr (Decidable.byContradiction fun k => h (fun p => k ((dvdMod _ _).mp p)))⟩
instance impStable {P Q : Prop} [Stable Q] : Stable (P → Q) :=
  ⟨fun h p => Stable.take fun f => h (fun k => f (k p))⟩
instance allStable {P : Nat → Prop} [∀ n, Stable (P n)] : Stable (∀ n, P n) :=
  ⟨fun h n => Stable.take fun f => h (fun k => f (k n))⟩
instance andStable {P Q : Prop} [Stable P] [Stable Q] : Stable (P ∧ Q) :=
  ⟨fun h => ⟨Stable.take fun f => h fun t => f t.1, Stable.take fun f => h fun t => f t.2⟩⟩
instance iffStable {P Q : Prop} [Stable P] [Stable Q] : Stable (P ↔ Q) :=
  ⟨fun h => ⟨fun p => Stable.take fun f => h fun t => f (t.mp p),
              fun q => Stable.take fun f => h fun t => f (t.mpr q)⟩⟩

theorem nDvdIff (a b : Nat) :
    ((∀ k : Nat, a * k = b → False) → False) ↔ a ∣ b :=
  ⟨fun k => Stable.take (fun f => k fun t h => f ⟨t,h.symm⟩),
   fun ⟨t,h⟩ k => k t h.symm⟩

theorem nAndIff {P Q R S : Prop} [Stable R] [Stable S] (a : P ↔ R) (b : Q ↔ S) :
    ((P → Q → False) → False) ↔ R ∧ S :=
  ⟨fun h => ⟨Stable.take fun k => h fun p _ => k (a.mp p),
             Stable.take fun k => h fun _ q => k (b.mp q)⟩,
   fun h k => k (a.mpr h.1) (b.mpr h.2)⟩

theorem nBiIff {P Q R S : Prop} [Stable R] [Stable S] (a : P ↔ R) (b : Q ↔ S) :
    (((P → Q) → (Q → P) → False) → False) ↔ (R ↔ S) :=
  (nAndIff (imp_congr a b) (imp_congr b a)).trans
    ⟨fun ⟨r,s⟩ => ⟨r,s⟩,fun h => ⟨h.mp,h.mpr⟩⟩

class Splits (P : Prop) : Prop where
  split : P ∨ ¬P

instance splitEq (a b : Nat) : Splits (a = b) := ⟨Decidable.em _⟩
instance splitLt (a b : Nat) : Splits (a < b) := ⟨Decidable.em _⟩
instance splitLe (a b : Nat) : Splits (a ≤ b) := ⟨Decidable.em _⟩
instance splitDvd (a b : Nat) : Splits (a ∣ b) :=
  ⟨(Decidable.em (b % a = 0)).elim
    (fun e => Or.inl ((dvdMod a b).mpr e))
    (fun e => Or.inr (fun h => e ((dvdMod a b).mp h)))⟩
instance orStable {P Q : Prop} [Splits P] [Stable Q] : Stable (P ∨ Q) :=
  ⟨fun h => Splits.split.elim Or.inl
    (fun f => Or.inr (Stable.take fun k => h (fun x => x.elim f k)))⟩

theorem nOrIff {P Q R S : Prop} [Splits R] (a : P ↔ R) (b : Q ↔ S) :
    ((P → False) → Q) ↔ (R ∨ S) :=
  ⟨fun h => Splits.split.elim Or.inl (fun e => Or.inr (b.mp (h fun p => e (a.mp p)))),
   fun h f => h.elim (fun r => False.elim (f (a.mpr r))) b.mpr⟩

theorem shifted {m : Nat} (h : 0 < m) (n u : Nat) :
    m * (u + n / m) + n % m = n + m * u :=
  (congrArg (· + n % m) (Nat.mul_add m u (n / m))).trans
    ((Nat.add_assoc _ _ _).trans ((congrArg (m*u + ·) (splitNat h n)).trans (Nat.add_comm _ _)))

theorem readBalanced {m a b u v : Nat} (h : a + m * u = b + m * v) :
    a % m = b % m := by
  cases m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul] at h
    exact (modZero a).trans (h.trans (modZero b).symm)
  | succ m =>
    have p := Nat.succ_pos m
    exact (splitUnique (Nat.mod_lt a p) (Nat.mod_lt b p)
      ((shifted p a u).trans (h.trans (shifted p b v).symm))).2

theorem writeBalanced {m a b : Nat} (h : a % m = b % m) :
    a + m * (b / m) = b + m * (a / m) := by
  cases m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul]
    exact (modZero a).symm.trans (h.trans (modZero b))
  | succ m =>
    have p := Nat.succ_pos m
    rw [← shifted p a, ← shifted p b, Nat.add_comm (b / m.succ), h]

abbrev sameMod (m a b : Nat) := a % m = b % m

theorem nModEqIff (m a b : Nat) :
    ((∀ u : Nat, ((∀ v : Nat, a + m * u = b + m * v → False) → False) → False) → False)
       ↔ a % m = b % m :=
  ⟨fun h => Decidable.byContradiction (fun bad => h fun _ k => k fun _ e => bad (readBalanced e)),
   fun e bad => bad (b / m) (fun k => k (a / m) (writeBalanced e))⟩

def nRem (a m r : Nat) : Prop :=
  ((m = 0 → r = a) →
    (nle 1 m → ((nle r.succ m → ((∀ q : Nat, m * q + r = a → False) → False) → False) → False)) →
    False) → False

theorem nmodIff (a m r : Nat) : nRem a m r ↔ r = a % m := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro hz hp
    cases m with
    | zero => exact bad ((hz rfl).trans (modZero a).symm)
    | succ m =>
      have p := Nat.succ_pos m
      apply hp ((nltIff _ _).mpr p)
      intro hr ex
      apply ex
      intro q e
      exact bad (splitUnique ((nltIff _ _).mp hr) (Nat.mod_lt a p) (e.trans (splitNat p a).symm)).2
  · intro h
    subst r
    intro k
    apply k
    · intro e; subst m; exact modZero a
    · intro hm deny
      have p := (nltIff 0 m).mp hm
      exact deny ((nltIff _ _).mpr (Nat.mod_lt a p)) (fun no => no (a / m) (splitNat p a))

def nQuot (a m q : Nat) : Prop :=
  ((m = 0 → q = 0) →
    (nle 1 m → ((∀ r : Nat, ((nle r.succ m → m * q + r = a → False) → False) → False) → False)) →
    False) → False

theorem ndivIff (a m q : Nat) : nQuot a m q ↔ q = a / m := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro hz hp
    cases m with
    | zero => exact bad ((hz rfl).trans (byZero a).symm)
    | succ m =>
      have p := Nat.succ_pos m
      apply hp ((nltIff _ _).mpr p)
      intro r hr
      apply hr
      intro lt e
      exact bad (splitUnique ((nltIff _ _).mp lt) (Nat.mod_lt a p) (e.trans (splitNat p a).symm)).1
  · intro h
    subst q
    intro k
    apply k
    · intro e; subst m; exact byZero a
    · intro hm deny
      have p := (nltIff 0 m).mp hm
      exact deny (a % m) (fun no => no ((nltIff _ _).mpr (Nat.mod_lt a p)) (splitNat p a))
-- Only recover an existential when its specific witness problem is
-- stable. An arbitrary double negated existential is insufficient.
theorem nExistsIff {P Q : Nat → Prop} [Stable (∃ n, Q n)] (h : ∀ n, P n ↔ Q n) :
    ((∀ n, P n → False) → False) ↔ ∃ n, Q n :=
  ⟨fun f => Stable.take fun no => f fun n p => no ⟨n,(h n).mp p⟩,
   fun ⟨n,q⟩ f => f n ((h n).mpr q)⟩

instance stableAddMul (a b c : Nat) : Stable (∃ n : Nat, c = b + a * n) :=
  ⟨fun h => by
    have le : b ≤ c := Stable.take (fun no => h (fun ⟨_,e⟩ => no (Nat.le.intro e.symm)))
    have dv : a ∣ c - b :=
      Stable.take (fun no => h (fun ⟨n,e⟩ => no ⟨n,(readSub e.symm).symm⟩))
    obtain ⟨n,t⟩ := dv
    exact ⟨n, (addSub le).symm.trans (congrArg (b + ·) t)⟩⟩
-- Parity can be decided by division even in the absence of a general
-- witness extraction principle.
abbrev twiceNat (a : Nat) := ∃ k : Nat, a = k + k

theorem double (n : Nat) : 2 * n = n + n := by
  rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_succ, Nat.mul_zero, Nat.zero_add]

theorem evenDvd (n : Nat) : twiceNat n ↔ 2 ∣ n :=
  ⟨fun ⟨k,h⟩ => ⟨k,h.trans (double k).symm⟩,
   fun ⟨k,h⟩ => ⟨k,h.trans (double k)⟩⟩

instance splitEven (a : Nat) : Splits (twiceNat a) :=
  ⟨(Splits.split (P := 2 ∣ a)).elim
    (fun h => Or.inl ((evenDvd a).mpr h))
    (fun h => Or.inr fun e => h ((evenDvd a).mp e))⟩

instance stableEven (a : Nat) : Stable (twiceNat a) :=
  ⟨fun h => (evenDvd a).mpr (Stable.take (fun no => h fun e => no ((evenDvd a).mp e)))⟩

theorem nEvenIff (a : Nat) :
    ((∀ k : Nat, a = k + k → False) → False) ↔ twiceNat a :=
  ⟨fun h => Stable.take (fun f => h fun k hk => f ⟨k,hk⟩),
   fun ⟨k,h⟩ no => no k h⟩
-- Work directly with the fuel used by Init's gcd implementation.
-- Its general recursion equation uses function extensionality. For
-- this step the recursive function is applied to just one smaller pair.
abbrev GKey := (_ : Nat) ×' Nat
abbrev measureG (p : GKey) : Nat := PSigma.casesOn p fun a _ => a
abbrev stepG : (p : GKey) → ((q : GKey) → measureG q < measureG p → Nat) → Nat :=
  fun p => PSigma.casesOn
    (motive := fun p => ((q : GKey) → measureG q < measureG p → Nat) → Nat) p
    (fun a b rec => if e : a = 0 then b else
      rec ⟨b % a,a⟩ (Nat.mod_lt b (Nat.pos_of_ne_zero e)))

abbrev runG (fuel a b : Nat) (h : a < fuel) : Nat :=
  WellFounded.Nat.fix.go (motive := fun _ => Nat) measureG stepG fuel ⟨a,b⟩ h

theorem gcdFuel (a b : Nat) :
    Nat.gcd a b = runG (WellFounded.Nat.eager (a + 1)) a b
      (by rw [WellFounded.Nat.eager_eq]; exact Nat.lt_succ_self _) := by
  delta Nat.gcd Nat.gcd._unary
  rfl

theorem mulAssoc (a b c : Nat) : a * b * c = a * (b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

theorem dvdToZero (a : Nat) : a ∣ 0 := ⟨0,rfl⟩
theorem dvdSelf (a : Nat) : a ∣ a := ⟨1,(Nat.mul_one a).symm⟩
theorem dvdComposes {a b c : Nat} (h : a ∣ b) (k : b ∣ c) : a ∣ c := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p*q,hq.trans ((congrArg (· * q) hp).trans (mulAssoc _ _ _))⟩

theorem dvdSmaller {a b : Nat} (d : a ∣ b) (ne : b ≠ 0) : a ≤ b := by
  obtain ⟨k,e⟩ := d
  cases k with
  | zero => exact False.elim (ne e)
  | succ k => rw [e, Nat.mul_succ]; exact Nat.le_add_left _ _

theorem dvdEqual {a b : Nat} (d : a ∣ b) (e : b ∣ a) : a = b := by
  by_cases ha : a = 0
  · subst a
    obtain ⟨k,h⟩ := d
    exact (h.trans (Nat.zero_mul k)).symm
  by_cases hb : b = 0
  · subst b
    obtain ⟨k,h⟩ := e
    exact h.trans (Nat.zero_mul k)
  exact Nat.le_antisymm (dvdSmaller d hb) (dvdSmaller e ha)

theorem dvdModStep {a d : Nat} (b : Nat) (ha : 0 < a) (hd : d ∣ a) :
    d ∣ b % a ↔ d ∣ b := by
  obtain ⟨k,hk⟩ := hd
  have balanced : b % a + d * (k * (b / a)) = b + d * 0 := by
    rw [← mulAssoc, ← hk, Nat.add_comm]
    exact splitNat ha b
  exact (dvdMod d _).trans ((iff_of_eq (congrArg (· = 0) (readBalanced balanced))).trans (dvdMod d b).symm)

def greatest (a b g : Nat) := g ∣ a ∧ g ∣ b ∧ ∀ d : Nat, d ∣ a → d ∣ b → d ∣ g

theorem stepGreatest {a b g : Nat} (ha : 0 < a) (h : greatest (b % a) a g) :
    greatest a b g :=
  ⟨h.2.1,(dvdModStep b ha h.2.1).mp h.1,
    fun d x y => h.2.2 d ((dvdModStep b ha x).mpr y) x⟩

theorem runGreatest (fuel a b : Nat) (h : a < fuel) :
    greatest a b (runG fuel a b h) := by
  induction fuel generalizing a b with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    cases a with
    | zero => exact ⟨dvdToZero b, dvdSelf b, fun _ _ y => y⟩
    | succ a =>
      have p := Nat.succ_pos a
      exact stepGreatest p (ih (b % a.succ) a.succ
        (Nat.lt_of_lt_of_le (Nat.mod_lt b p) (Nat.le_of_lt_succ h)))

theorem gcdGreatest (a b : Nat) : greatest a b (Nat.gcd a b) := by
  rw [gcdFuel]
  exact runGreatest _ _ _ _

theorem greatestIff (a b g : Nat) : greatest a b g ↔ g = Nat.gcd a b := by
  have c := gcdGreatest a b
  exact ⟨fun h => dvdEqual (c.2.2 g h.1 h.2.1) (h.2.2 _ c.1 c.2.1),
    fun e => e.symm ▸ c⟩

abbrev nPair (P Q : Prop) := (P → Q → False) → False
abbrev nDvd (a b : Nat) := (∀ k : Nat, a * k = b → False) → False

theorem nGcdIff (a b g : Nat) :
    nPair (nDvd g a) (nPair (nDvd g b) (∀ d, nDvd d a → nDvd d b → nDvd d g)) ↔
    g = Nat.gcd a b :=
  (nAndIff (nDvdIff _ _) (nAndIff (nDvdIff _ _)
    (forall_congr' fun d : Nat =>
      imp_congr (nDvdIff d a) (imp_congr (nDvdIff d b) (nDvdIff d g))))).trans (greatestIff a b g)

theorem nCoprimeIff (a b : Nat) :
    (∀ d, nDvd d a → nDvd d b → d = 1) ↔ Nat.Coprime a b := by
  have c := gcdGreatest a b
  constructor
  · intro h
    exact h _ ((nDvdIff _ _).mpr c.1) ((nDvdIff _ _).mpr c.2.1)
  · intro e d da db
    have k := c.2.2 d ((nDvdIff _ _).mp da) ((nDvdIff _ _).mp db)
    change Nat.gcd a b = 1 at e
    rw [e] at k
    exact dvdEqual k ⟨d,(Nat.one_mul _).symm⟩

instance stableTrue : Stable True := ⟨fun _ => True.intro⟩
theorem nTrueIff : (False → False) ↔ True := ⟨fun _ => True.intro, fun _ h => h⟩
-- Scaling and removing a common factor use cancellation only at a
-- positive factor. Treat the zero cases by the defining equations.
theorem mulCancel {k x y : Nat} (p : 0 < k) (e : k*x = k*y) : x = y :=
  (splitUnique p p (a := x) (b := y) e).1

theorem mulSwap (x y z : Nat) : x * (y*z) = y * (x*z) :=
  (mulAssoc _ _ _).symm.trans ((congrArg (· * z) (Nat.mul_comm x y)).trans (mulAssoc _ _ _))

theorem cancelDvd {a b k : Nat} (p : 0 < k) (h : k*a ∣ k*b) : a ∣ b := by
  obtain ⟨t,e⟩ := h
  exact ⟨t,mulCancel p (e.trans (mulAssoc _ _ _))⟩

theorem scaledCommon {a b d k : Nat} (x : d ∣ k*a) (y : d ∣ k*b) :
    d ∣ k * Nat.gcd a b := by
  by_cases hk : k = 0
  · rw [hk, Nat.zero_mul]
    exact dvdToZero d
  have h := gcdGreatest (k*a) (k*b)
  have kg := h.2.2 k ⟨a,rfl⟩ ⟨b,rfl⟩
  apply dvdComposes (h.2.2 d x y)
  obtain ⟨g,eg⟩ := kg
  have ga := h.1
  have gb := h.2.1
  rw [eg] at ga gb ⊢
  have pk := Nat.pos_of_ne_zero hk
  obtain ⟨q,hq⟩ := (gcdGreatest a b).2.2 g (cancelDvd pk ga) (cancelDvd pk gb)
  exact ⟨q,(congrArg (k * ·) hq).trans (mulAssoc _ _ _).symm⟩

theorem mulQuot {k a : Nat} (h : k ∣ a) : k * (a / k) = a := by
  by_cases hk : k = 0
  · subst k
    obtain ⟨t,e⟩ := h
    exact (Nat.zero_mul _).trans (e.trans (Nat.zero_mul t)).symm
  have e := splitNat (Nat.pos_of_ne_zero hk) a
  rw [(dvdMod k a).mp h] at e
  exact e

theorem lcmIdentity (a b : Nat) : Nat.gcd a b * Nat.lcm a b = a * b :=
  mulQuot (dvdComposes (gcdGreatest a b).1 ⟨b,rfl⟩)

def leastCommon (a b l : Nat) := a ∣ l ∧ b ∣ l ∧ ∀ n : Nat, a ∣ n → b ∣ n → l ∣ n

theorem lcmLeast (a b : Nat) : leastCommon a b (Nat.lcm a b) := by
  have g := gcdGreatest a b
  have e := lcmIdentity a b
  by_cases hz : Nat.gcd a b = 0
  · have z : Nat.lcm a b = 0 := by
      change a*b / Nat.gcd a b = 0
      rw [hz,byZero]
    rw [z]
    refine ⟨dvdToZero _,dvdToZero _,fun _ h _ => ?_⟩
    rw [hz] at g
    exact dvdComposes g.1 h
  have p := Nat.pos_of_ne_zero hz
  refine ⟨?_,?_,?_⟩
  · obtain ⟨q,t⟩ := g.2.1
    exact ⟨q,mulCancel p (e.trans ((congrArg (a * ·) t).trans (mulSwap _ _ _)))⟩
  · obtain ⟨q,t⟩ := g.1
    exact ⟨q,mulCancel p (e.trans ((Nat.mul_comm a b).trans
      ((congrArg (b * ·) t).trans (mulSwap _ _ _))))⟩
  · intro n h j
    obtain ⟨t,f⟩ := h
    have x : b ∣ t*a := by rw [Nat.mul_comm, ← f]; exact j
    have y : b ∣ t*b := ⟨t,Nat.mul_comm _ _⟩
    obtain ⟨q,hq⟩ := scaledCommon x y
    refine ⟨q,mulCancel p ?_⟩
    rw [f, mulSwap, Nat.mul_comm (Nat.gcd a b) t, hq, ← mulAssoc, ← e, mulAssoc]

theorem nLcmIff (a b l : Nat) :
    nPair (nDvd a l) (nPair (nDvd b l) (∀ d, nDvd a d → nDvd b d → nDvd l d)) ↔
    l = Nat.lcm a b := by
  have c := lcmLeast a b
  have h : leastCommon a b l ↔ l = Nat.lcm a b :=
    ⟨fun k => dvdEqual (k.2.2 _ c.1 c.2.1) (c.2.2 _ k.1 k.2.1), fun e => e.symm ▸ c⟩
  exact (nAndIff (nDvdIff _ _) (nAndIff (nDvdIff _ _)
    (forall_congr' fun d : Nat =>
      imp_congr (nDvdIff a d) (imp_congr (nDvdIff b d) (nDvdIff l d))))).trans h

instance splitPair {P Q : Prop} [Splits P] [Splits Q] : Splits (P ∧ Q) :=
  ⟨(Splits.split (P := P)).elim
    (fun hp => (Splits.split (P := Q)).elim
      (fun hq => Or.inl ⟨hp,hq⟩) (fun hq => Or.inr fun h => hq h.2))
    (fun hp => Or.inr fun h => hp h.1)⟩

-- Negative interpretations of beta-table computations. No choice of
-- representative is necessary. Graph totality is itself a PA theorem.
abbrev nEx (P : Nat → Prop) := (∀ x, P x → False) → False
abbrev cellMod (b i : Nat) := (i.succ * b).succ
abbrev nCell (a b i x : Nat) :=
  nPair (nle x.succ (cellMod b i)) (nEx fun q => a = q * cellMod b i + x)
abbrev nTrace (step : Nat → Nat → Nat) (n z : Nat) :=
  nEx fun a => nEx fun b => nPair (nCell a b 0 1)
    (nPair (∀ i x, nle i.succ n → nCell a b i x → nCell a b i.succ (step i x))
      (nCell a b n z))

theorem singleCell {a b i x y : Nat} (p : nCell a b i x) (q : nCell a b i y) :
    x = y := by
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
  have e : cellMod b i * u + x = cellMod b i * v + y := by
    rw [Nat.mul_comm (cellMod b i) u, Nat.mul_comm (cellMod b i) v]
    exact eu.symm.trans ev
  exact ne (splitUnique ((nltIff _ _).mp hx) ((nltIff _ _).mp hy) e).2

theorem readTrace {step : Nat → Nat → Nat} {f : Nat → Nat}
    (init : f 0 = 1) (next : ∀ i, f i.succ = step i (f i))
    {n z : Nat} (trace : nTrace step n z) : z = f n := by
  apply Decidable.byContradiction
  intro bad
  apply trace
  intro a row
  apply row
  intro b cells
  apply cells
  intro first rest
  apply rest
  intro advance last
  have atIndex (i : Nat) (hi : i ≤ n) : nCell a b i (f i) := by
    induction i with
    | zero => rw [init]; exact first
    | succ i ih =>
      rw [next]
      exact advance i _ ((nltIff i n).mpr hi) (ih (Nat.le_of_lt hi))
  exact bad (singleCell last (atIndex n (Nat.le_refl n)))

theorem traceIff {step : Nat → Nat → Nat} {f : Nat → Nat}
    (init : f 0 = 1) (next : ∀ i, f i.succ = step i (f i))
    (n z : Nat) (total : nEx (nTrace step n)) : nTrace step n z ↔ z = f n :=
  ⟨readTrace init next, fun e no => total fun k h =>
    have eq : k = z := (readTrace init next h).trans e.symm
    (eq ▸ h : nTrace step n z) no⟩

def facNat : Nat → Nat
  | 0 => 1
  | Nat.succ n => Nat.succ n * facNat n

theorem nPowerIff
    (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n))
    (a n z : Nat) : nTrace (fun _ x => x*a) n z ↔ z = a ^ n :=
  traceIff (f := fun i => a ^ i) rfl (fun _ => rfl) n z (total a n)
theorem nFactorialIff
    (total : ∀ n, nEx (nTrace (fun i x => i.succ*x) n))
    (n z : Nat) : nTrace (fun i x => i.succ*x) n z ↔ z = facNat n :=
  traceIff (f := facNat) rfl (fun _ => rfl) n z (total n)

-- Bounds on floor division, the binary logarithm and Newton's method.
-- We use the defining recursions and elementary arithmetic throughout.
theorem cancelAdd {a b c : Nat} (h : a + b ≤ a + c) : b ≤ c :=
  Nat.le_of_not_gt fun lt => Nat.not_lt_of_ge h (Nat.add_lt_add_left lt a)

theorem divLower (n k : Nat) : k * (n / k) ≤ n := by
  cases k with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ k =>
    exact Nat.le.intro (splitNat (Nat.succ_pos k) n)

theorem divUpper (n : Nat) {k : Nat} (hk : 0 < k) : n < k * (n / k + 1) := by
  have e := Nat.add_lt_add_left (Nat.mod_lt n hk) (k * (n / k))
  rw [splitNat hk n] at e
  rw [Nat.mul_succ]
  exact e

theorem halfBounds {n : Nat} (h : 2 ≤ n) : 0 < n / 2 ∧ n / 2 < n := by
  have p : 0 < n / 2 := by
    apply Nat.pos_of_ne_zero
    intro e
    have t := divUpper n (Nat.succ_pos 1)
    rw [e] at t
    exact Nat.not_lt_of_ge h t
  have t := Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ Nat.zero_lt_one) p
  rw [Nat.one_mul] at t
  exact ⟨p,Nat.lt_of_lt_of_le t (divLower n 2)⟩

noncomputable abbrev logFuel (fuel n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ f t => (Nat.ble 2 t).rec 0 (f (t / 2)).succ) fuel n

def logSpec (n l : Nat) :=
  n < 2 ^ l.succ ∧ (0 < n → 2 ^ l ≤ n) ∧ (n = 0 → l = 0)

theorem logNext {n l : Nat} (p : 2 ≤ n) (h : logSpec (n / 2) l) :
    logSpec n l.succ := by
  have e (u : Nat) : 2 ^ u.succ = 2 * 2 ^ u := Nat.mul_comm _ _
  refine ⟨?_,fun _ => ?_,fun eq => ?_⟩
  · rw [e]
    exact Nat.lt_of_lt_of_le (divUpper n (Nat.succ_pos 1)) (Nat.mul_le_mul_left 2 h.1)
  · rw [e]
    exact Nat.le_trans (Nat.mul_le_mul_left 2 (h.2.1 (halfBounds p).1)) (divLower n 2)
  · subst n
    exact False.elim (Nat.not_lt_zero _ p)

theorem logZero : logSpec 0 0 :=
  ⟨Nat.succ_pos 1, fun p => p,fun _ => rfl⟩

theorem logBounds (fuel n : Nat) (p : n ≤ fuel) : logSpec n (logFuel fuel n) := by
  induction fuel generalizing n with
  | zero => cases p; exact logZero
  | succ k ih =>
    cases n with
    | zero => exact logZero
    | succ n =>
      cases n with
      | zero => exact ⟨Nat.lt_succ_self _,fun _ => Nat.le_refl _,fun e => nomatch e⟩
      | succ n =>
        have h : 2 ≤ n.succ.succ := Nat.succ_le_succ (Nat.succ_pos _)
        exact logNext h (ih _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (halfBounds h).2 p)))

theorem binaryLogSpec (n : Nat) : logSpec n n.log2 :=
  logBounds n n (Nat.le_refl n)

theorem twoMono {m n : Nat} (e : m ≤ n) : 2 ^ m ≤ 2 ^ n := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    exact Nat.le_trans ih (Nat.le.intro (congrArg (· + 2^n) (Nat.mul_one (2^n)).symm))

theorem twoAdd (a b : Nat) : 2 ^ (a+b) = 2^a * 2^b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ b ih =>
    exact (congrArg (· * 2) ih).trans (mulAssoc _ _ _)

theorem shiftNat (v n : Nat) : v <<< n = v * 2^n := by
  induction n generalizing v with
  | zero => exact (Nat.mul_one _).symm
  | succ i ih =>
    change (2*v) <<< i = v * (2^i * 2)
    rw [ih, mulAssoc, Nat.mul_comm 2, mulAssoc]

theorem shiftBound (n : Nat) :
    n < (1 <<< (n.log2 / 2 + 1)) * (1 <<< (n.log2 / 2 + 1)) := by
  have h := divUpper n.log2 (Nat.succ_pos 1)
  have l := (binaryLogSpec n).1
  have v := Nat.lt_of_lt_of_le l (twoMono h)
  rw [double,twoAdd] at v
  rw [shiftNat,Nat.one_mul]
  exact v

theorem halfAM {a b t : Nat} (ha : a ≤ t) (h : a + b ≤ t + t) : a*b ≤ t*t := by
  obtain ⟨u,e⟩ := Nat.le.dest ha
  have hb : b ≤ t + u := by
    apply cancelAdd (a := a)
    rw [Nat.add_comm t u, ← Nat.add_assoc, e]
    exact h
  apply Nat.le_trans (Nat.mul_le_mul_left a hb)
  rw [Nat.mul_add, Nat.mul_comm a t]
  have v := Nat.add_le_add_left (Nat.mul_le_mul_right u ha) (t*a)
  rw [← Nat.mul_add, e] at v
  exact v

theorem productBound {a b t : Nat} (h : a + b ≤ t + t) : a*b ≤ t*t := by
  by_cases ha : a ≤ t
  · exact halfAM ha h
  have hb : b ≤ t := Nat.le_of_not_gt fun e =>
    Nat.not_lt_of_ge h (Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left e t) (Nat.add_le_add_right (Nat.le_of_lt (Nat.lt_of_not_ge ha)) b))
  rw [Nat.mul_comm,Nat.add_comm a b] at *
  exact halfAM hb h

abbrev newGuess (n k : Nat) := (k + n/k)/2
def safe (n k : Nat) := n < k.succ * k.succ
theorem guessSafe {n k : Nat} (p : 0 < k) : safe n (newGuess n k) := by
  have e := divUpper (k + n/k) (Nat.succ_pos 1)
  rw [double] at e
  exact Nat.lt_of_lt_of_le (divUpper n p)
    (productBound (a := k) (b := n/k + 1) (t := (newGuess n k).succ) e)

theorem guessStops {n k : Nat} (h : ¬newGuess n k < k) : k*k ≤ n := by
  have v := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_not_gt h))
    (divLower (k + n/k) 2)
  rw [double] at v
  exact Nat.le_trans (Nat.mul_le_mul_left k (cancelAdd v)) (divLower n k)

abbrev rootStep (n k : Nat) (cont : (j : Nat) → j < k → Nat) :=
  if e : newGuess n k < k then cont (newGuess n k) e else k

abbrev rootRun (n fuel k : Nat) (h : k < fuel) : Nat :=
  WellFounded.Nat.fix.go (motive := fun _ => Nat) (fun x => x) (rootStep n) fuel k h

theorem rootFuel (n k : Nat) : Nat.sqrt.iter n k =
    rootRun n (WellFounded.Nat.eager (k+1)) k (by rw [WellFounded.Nat.eager_eq]; exact Nat.lt_succ_self _) := by
  delta Nat.sqrt.iter
  rfl

abbrev rootSpec (n k : Nat) := k*k ≤ n ∧ n < k.succ*k.succ

theorem runRootSpec (n fuel k : Nat) (h : k < fuel) (upper : safe n k) :
    rootSpec n (rootRun n fuel k h) := by
  induction fuel generalizing k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ f ih =>
    have dec (e : newGuess n k < k) : newGuess n k < f :=
      Nat.lt_of_lt_of_le e (Nat.le_of_lt_succ h)
    change rootSpec n (if e : newGuess n k < k then rootRun n f _ (dec e) else k)
    by_cases e : newGuess n k < k
    · rw [dif_pos e]
      exact ih _ _ (guessSafe (Nat.lt_of_le_of_lt (Nat.zero_le _) e))
    · rw [dif_neg e]
      exact ⟨guessStops e, upper⟩

theorem rootCorrect (n : Nat) : rootSpec n n.sqrt := by
  unfold Nat.sqrt
  by_cases small : n ≤ 1
  · rw [if_pos small]
    cases n with
    | zero => exact ⟨Nat.le_refl _,Nat.zero_lt_one⟩
    | succ n =>
      cases Nat.le_of_succ_le_succ small
      exact ⟨Nat.le_refl _,Nat.succ_le_succ (Nat.succ_pos _)⟩
  · rw [if_neg small, rootFuel]
    exact runRootSpec n _ _ _ (Nat.lt_of_lt_of_le (shiftBound n)
      (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))

theorem rootOnly {n r s : Nat} (a : rootSpec n r) (b : rootSpec n s) : r = s :=
  Nat.le_antisymm
    (Nat.le_of_not_gt fun h => Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul h h) a.1) b.2)
    (Nat.le_of_not_gt fun h => Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul h h) b.1) a.2)

theorem nSqrtIff (n r : Nat) :
    nPair (nle (r*r) n) (nle n.succ (r.succ*r.succ)) ↔ r = n.sqrt :=
  (nAndIff (nleIff _ _) (nltIff _ _)).trans
    ⟨fun h => rootOnly h (rootCorrect n), fun e => e.symm ▸ rootCorrect n⟩

-- A square witness, if there is one, must be the integer square root.
theorem rootOfSquare {n r : Nat} (e : r*r = n) : n.sqrt = r := by
  subst n
  exact rootOnly (rootCorrect _) ⟨Nat.le_refl _, Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left r (Nat.le_succ _))
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self r) (Nat.succ_pos r))⟩

instance stableSquare (n : Nat) : Stable (∃ r : Nat, r*r = n) :=
  ⟨fun h => ⟨n.sqrt,Decidable.byContradiction fun bad => h fun ⟨_,e⟩ =>
    bad ((congrArg (fun x => x*x) (rootOfSquare e)).trans e)⟩⟩

theorem squarePow (r : Nat) : r ^ 2 = r*r :=
  congrArg (· * r) (Nat.one_mul r)

instance stableSquarePow (n : Nat) : Stable (∃ r : Nat, r ^ 2 = n) :=
  ⟨fun h => by
    have f : ∃ r : Nat, r*r = n :=
      Stable.take fun no => h fun ⟨r,e⟩ => no ⟨r,(squarePow r).symm.trans e⟩
    exact ⟨n.sqrt, (squarePow _).trans (by
      obtain ⟨r,e⟩ := f
      exact (congrArg (fun x => x*x) (rootOfSquare e)).trans e)⟩⟩

theorem binaryLogOnly {n r : Nat} (hn : 0 < n) (lo : 2 ^ r ≤ n)
    (hi : n < 2 ^ r.succ) : r = n.log2 :=
  Nat.le_antisymm
    (Nat.le_of_not_gt fun h => Nat.not_lt_of_ge (Nat.le_trans (twoMono h) lo) (binaryLogSpec n).1)
    (Nat.le_of_not_gt fun h =>
      Nat.not_lt_of_ge (Nat.le_trans (twoMono h) ((binaryLogSpec n).2.1 hn)) hi)

abbrev nLog2 (n z : Nat) := nPair (nle 2 1 → z = 0)
  (nPair (n = 0 → z = 0) (nle 2 2 → nle 1 n →
    nEx fun t => nPair (nTrace (fun _ x => x * 2) z t)
      (nPair (nle t n) (nle n.succ (t * 2)))))

theorem nLog2Iff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n))
    (n z : Nat) : nLog2 n z ↔ z = n.log2 := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro _ rest
    apply rest
    intro atZero atPos
    by_cases e : n = 0
    · exact no ((atZero e).trans ((binaryLogSpec n).2.2 e).symm)
    have p := Nat.pos_of_ne_zero e
    apply atPos ((nleIff 2 2).mpr (Nat.le_refl _)) ((nltIff _ _).mpr p)
    intro t ht
    apply ht
    intro hp size
    have eq := (nPowerIff total _ _ _).mp hp
    subst t
    apply size
    intro lo hi
    exact no (binaryLogOnly p ((nleIff _ _).mp lo) ((nltIff _ _).mp hi))
  · intro h
    subst z
    intro f
    apply f
    · intro h
      exact False.elim (Nat.not_lt_of_ge (Nat.le_refl 1) ((nleIff 2 1).mp h))
    · intro g
      apply g (binaryLogSpec n).2.2
      intro _ hn deny
      apply deny (2 ^ n.log2)
      intro k
      apply k ((nPowerIff total _ _ _).mpr rfl)
      intro j
      exact j ((nleIff _ _).mpr ((binaryLogSpec n).2.1 ((nltIff _ _).mp hn)))
        ((nltIff _ _).mpr (binaryLogSpec n).1)

-- Integer logarithms. The auxiliary computations deliberately mirror the
-- kernel definitions at the pinned revision. Reprove their specifications
-- here using only Nat arithmetic in stock Lean.
def floorAux (n : Nat) : Nat → Nat → Nat × Nat
  | _, 0 => (n, 0)
  | b, k+1 =>
    if n < b then (n, 0) else
      let (q, e) := floorAux n (b*b) k
      if q < b then (q, 2*e) else (q/b, 2*e+1)

def floorLog (b n : Nat) :=
  if b ≤ 1 then 0 else (floorAux n b n).2

def ceilAux (n : Nat) : Nat → Nat → Nat × Nat
  | b, 0 => (b/n, 0)
  | b, k+1 =>
    if n ≤ b then (b/n, 0) else
      let (q, e) := ceilAux n (b*b) k
      if q < b then (q, 2*e+1) else (q/b, 2*e)

def ceilLog (b n : Nat) :=
  if 1 < b ∧ 1 < n then (ceilAux n b n).2 + 1 else 0

theorem powDouble (b e : Nat) : b^(2*e) = (b*b)^e := by
  induction e with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    exact (mulAssoc (b^(2*k)) b b).trans (congrArg (· * (b*b)) ih)

theorem nextFuel {n b k : Nat} (hb : 1 < b)
    (fuel : n < b^k.succ) (enough : b ≤ n) : n < (b*b)^k := by
  cases k with
  | zero =>
    have e : b^1 = b := Nat.one_mul b
    exact False.elim (Nat.not_lt_of_ge enough (e ▸ fuel))
  | succ k =>
    rw [← powDouble]
    have h : k.succ.succ ≤ 2*k.succ := by
      rw [Nat.mul_succ, Nat.mul_comm 2 k, Nat.mul_succ k 1, Nat.mul_one]
      exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_right _ _))
    exact Nat.lt_of_lt_of_le fuel (Nat.pow_le_pow_right (Nat.lt_trans Nat.zero_lt_one hb) h)

theorem baseGrow {b : Nat} (hb : 1 < b) : b < b*b := by
  have h := Nat.mul_lt_mul_of_pos_right hb (Nat.lt_trans Nat.zero_lt_one hb)
  rw [Nat.one_mul] at h
  exact h

theorem fuelBound {b : Nat} (hb : 1 < b) (n : Nat) : n < b^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have h := Nat.mul_lt_mul_of_pos_right hb (Nat.lt_of_le_of_lt (Nat.zero_le _) ih)
    rw [Nat.one_mul, Nat.mul_comm] at h
    exact Nat.lt_of_le_of_lt ih h

theorem quotPositive {q b : Nat} (hb : 0 < b) (hq : b ≤ q) : 0 < q/b := by
  apply Nat.pos_of_ne_zero
  intro eq
  have t := divUpper q hb
  rw [eq, Nat.mul_one] at t
  exact Nat.not_lt_of_ge hq t

theorem quotBelow {q b : Nat} (hq : q < b*b) : q/b < b := by
  apply Nat.lt_of_not_ge
  intro e
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ e) (divLower _ _)) hq

def floorRange (n b : Nat) (r : Nat × Nat) : Prop :=
  0 < r.1 ∧ r.1 < b ∧ b^r.2*r.1 ≤ n ∧ n < b^r.2*r.1.succ

theorem floorRangeNext {n b q e : Nat} (hb : 1 < b)
    (h : floorRange n (b*b) (q,e)) :
    floorRange n b (if q < b then (q, 2*e) else (q/b, 2*e+1)) := by
  have bp := Nat.lt_trans Nat.zero_lt_one hb
  obtain ⟨p,size,left,right⟩ := h
  by_cases small : q < b
  · rw [if_pos small]
    refine ⟨p,small,?_,?_⟩
    · change b^(2*e)*q ≤ n
      rw [powDouble]
      exact left
    · change n < b^(2*e)*q.succ
      rw [powDouble]
      exact right
  · rw [if_neg small]
    refine ⟨quotPositive bp (Nat.le_of_not_lt small),quotBelow size,?_,?_⟩
    · change b^(2*e)*b*(q/b) ≤ n
      rw [powDouble, mulAssoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (divLower _ _)) left
    · change n < b^(2*e)*b*(q/b).succ
      rw [powDouble, mulAssoc]
      exact Nat.lt_of_lt_of_le right (Nat.mul_le_mul_left _ (divUpper _ bp))

theorem floorRangeProof {b n : Nat} (hb : 1 < b)
    (hn : 0 < n) (k : Nat) (fuel : n < b^k) : floorRange n b (floorAux n b k) := by
  induction k generalizing b with
  | zero => exact False.elim (Nat.not_lt_of_ge hn fuel)
  | succ k ih =>
    rw [floorAux]
    by_cases small : n < b
    · rw [if_pos small]
      refine ⟨hn,small,?_,?_⟩
      · change 1*n ≤ n
        rw [Nat.one_mul]
      · change n < 1*n.succ
        rw [Nat.one_mul]
        exact Nat.lt_succ_self _
    · rw [if_neg small]
      have t := ih (Nat.lt_trans hb (baseGrow hb)) (nextFuel hb fuel (Nat.le_of_not_lt small))
      cases h : floorAux n (b*b) k with
      | mk q e =>
        rw [h] at t
        exact floorRangeNext hb t

theorem floorRangeBounds {n b : Nat} {r : Nat × Nat} (h : floorRange n b r) :
    b^r.2 ≤ n ∧ n < b^r.2.succ := by
  refine ⟨?_,Nat.lt_of_lt_of_le h.2.2.2 (Nat.mul_le_mul_left _ h.2.1)⟩
  have p := Nat.mul_le_mul_left (b^r.2) h.1
  rw [Nat.mul_one] at p
  exact Nat.le_trans p h.2.2.1

theorem floorBounds {n b : Nat} (hb : 1 < b) (hn : 0 < n) :
    b^(floorLog b n) ≤ n ∧ n < b^(floorLog b n).succ := by
  rw [floorLog, if_neg (Nat.not_le_of_lt hb)]
  exact floorRangeBounds (floorRangeProof hb hn n (fuelBound hb n))

theorem floorSmall {b : Nat} (hb : b ≤ 1) (n : Nat) : floorLog b n = 0 := by
  rw [floorLog, if_pos hb]

theorem floorZero (b : Nat) : floorLog b 0 = 0 := by
  by_cases hb : b ≤ 1
  · exact floorSmall hb _
  · rw [floorLog, if_neg hb]
    rfl

theorem floorOnly {b n z : Nat} (hb : 1 < b) (hn : 0 < n)
    (lo : b^z ≤ n) (hi : n < b^z.succ) : z = floorLog b n := by
  have bp := Nat.lt_trans Nat.zero_lt_one hb
  obtain ⟨low,high⟩ := floorBounds hb hn
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun e =>
      Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right bp e) lo) high
  · exact Nat.le_of_not_gt fun e =>
      Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right bp e) low) hi

abbrev nLog (b n z : Nat) := nPair (nle b 1 → z = 0)
  (nPair (n = 0 → z = 0) (nle 2 b → nle 1 n →
    nEx fun t => nPair (nTrace (fun _ x => x * b) z t)
      (nPair (nle t n) (nle n.succ (t * b)))))

theorem nLogIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n))
    (b n z : Nat) : nLog b n z ↔ z = floorLog b n := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro small rest
    by_cases hb : b ≤ 1
    · exact no ((small ((nleIff _ _).mpr hb)).trans (floorSmall hb n).symm)
    have big := Nat.lt_of_not_ge hb
    apply rest
    intro zero positive
    by_cases hn : n = 0
    · subst n
      exact no ((zero rfl).trans (floorZero b).symm)
    have p := Nat.pos_of_ne_zero hn
    apply positive ((nltIff _ _).mpr big) ((nltIff _ _).mpr p)
    intro t ht
    apply ht
    intro trace size
    have eq := (nPowerIff total _ _ _).mp trace
    subst t
    apply size
    intro lo hi
    exact no (floorOnly big p ((nleIff _ _).mp lo) ((nltIff _ _).mp hi))
  · intro h
    subst z
    intro f
    apply f
    · intro hb
      exact floorSmall ((nleIff _ _).mp hb) n
    · intro g
      apply g
      · intro e
        subst n
        exact floorZero b
      · intro hb hn deny
        have h := floorBounds ((nltIff _ _).mp hb) ((nltIff _ _).mp hn)
        apply deny (b ^ floorLog b n)
        intro k
        apply k ((nPowerIff total _ _ _).mpr rfl)
        intro j
        exact j ((nleIff _ _).mpr h.1) ((nltIff _ _).mpr h.2)

-- For a ceiling logarithm the accumulated quotient runs in the other
-- direction. The exponent stored by ceilAux is the predecessor.
def ceilRange (n b : Nat) (r : Nat × Nat) : Prop :=
  0 < r.1 ∧ r.1 < b ∧ n*r.1 ≤ b^r.2.succ ∧ b^r.2.succ < n*r.1.succ

theorem ceilStart {b n : Nat} (hn : 1 < n) (h : n ≤ b) :
    ceilRange n b (b/n, 0) := by
  have np := Nat.lt_trans Nat.zero_lt_one hn
  refine ⟨quotPositive np h,?_,?_,?_⟩
  · apply Nat.lt_of_not_ge
    intro g
    have less := Nat.mul_lt_mul_of_pos_right hn (Nat.lt_of_lt_of_le np h)
    rw [Nat.one_mul] at less
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left n g) (divLower _ _)) less
  · change n*(b/n) ≤ 1*b
    rw [Nat.one_mul]
    exact divLower _ _
  · change 1*b < n*(b/n).succ
    rw [Nat.one_mul]
    exact divUpper _ np

theorem powLift (b e : Nat) : b^(2*e+1)*b = (b*b)^e.succ := by
  exact (mulAssoc (b^(2*e)) b b).trans (congrArg (· * (b*b)) (powDouble b e))

theorem ceilRangeNext {n b q e : Nat} (hb : 1 < b)
    (h : ceilRange n (b*b) (q,e)) :
    ceilRange n b (if q < b then (q,2*e+1) else (q/b,2*e)) := by
  have bp := Nat.lt_trans Nat.zero_lt_one hb
  obtain ⟨p,size,left,right⟩ := h
  by_cases small : q < b
  · rw [if_pos small]
    refine ⟨p,small,?_,?_⟩
    · change n*q ≤ b^(2*e+1)*b
      rw [powLift]
      exact left
    · change b^(2*e+1)*b < n*q.succ
      rw [powLift]
      exact right
  · rw [if_neg small]
    refine ⟨quotPositive bp (Nat.le_of_not_lt small),quotBelow size,?_,?_⟩
    · change n*(q/b) ≤ b^(2*e+1)
      apply Nat.le_of_not_gt
      intro lt
      have less := Nat.mul_lt_mul_of_pos_right lt bp
      rw [powLift, mulAssoc, Nat.mul_comm (q/b)] at less
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ (divLower _ _)) left) less
    · change b^(2*e+1) < n*(q/b).succ
      apply Nat.lt_of_not_ge
      intro ge
      have upper := Nat.mul_le_mul_right b ge
      rw [powLift, mulAssoc, Nat.mul_comm (q/b).succ] at upper
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ (divUpper _ bp)) upper) right

theorem ceilRangeProof {b n : Nat} (hb : 1 < b)
    (hn : 1 < n) (k : Nat) (fuel : n < b^k) : ceilRange n b (ceilAux n b k) := by
  induction k generalizing b with
  | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt hn) fuel)
  | succ k ih =>
    rw [ceilAux]
    by_cases small : n ≤ b
    · rw [if_pos small]
      exact ceilStart hn small
    · rw [if_neg small]
      have t := ih (Nat.lt_trans hb (baseGrow hb)) (nextFuel hb fuel
        (Nat.le_of_lt (Nat.lt_of_not_ge small)))
      cases h : ceilAux n (b*b) k with
      | mk q e =>
        rw [h] at t
        exact ceilRangeNext hb t

theorem ceilRangeBounds {n b : Nat} {r : Nat × Nat} (h : ceilRange n b r) :
    b^r.2 < n ∧ n ≤ b^r.2.succ := by
  constructor
  · apply Nat.lt_of_not_ge
    intro ge
    exact Nat.not_lt_of_ge (Nat.mul_le_mul ge h.2.1) h.2.2.2
  · have p := Nat.mul_le_mul_left n h.1
    rw [Nat.mul_one] at p
    exact Nat.le_trans p h.2.2.1

theorem ceilBounds {n b : Nat} (hb : 1 < b) (hn : 1 < n) :
    ∃ r, r.succ = ceilLog b n ∧ b^r < n ∧ n ≤ b^r.succ := by
  rw [ceilLog, if_pos (And.intro hb hn)]
  exact ⟨_,rfl,ceilRangeBounds (ceilRangeProof hb hn n (fuelBound hb n))⟩

theorem ceilOnly {n b r : Nat} (hb : 1 < b) (hn : 1 < n)
    (lo : b^r < n) (hi : n ≤ b^r.succ) : r.succ = ceilLog b n := by
  obtain ⟨k,e,low,high⟩ := ceilBounds hb hn
  have bp := Nat.lt_trans Nat.zero_lt_one hb
  have eq : r = k := Nat.le_antisymm
    (Nat.le_of_not_gt fun lt =>
      Nat.not_lt_of_ge (Nat.le_trans high (Nat.pow_le_pow_right bp lt)) lo)
    (Nat.le_of_not_gt fun lt =>
      Nat.not_lt_of_ge (Nat.le_trans hi (Nat.pow_le_pow_right bp lt)) low)
  exact (congrArg Nat.succ eq).trans e

theorem ceilSmall {b n : Nat} (h : ¬(1 < b ∧ 1 < n)) : ceilLog b n = 0 := by
  rw [ceilLog, if_neg h]

abbrev nClog (b n z : Nat) := nPair (nle b 1 → z = 0)
  (nPair (nle n 1 → z = 0) (nle 2 b → nle 2 n →
    nEx fun r => nEx fun t => nPair (r.succ = z)
      (nPair (nTrace (fun _ x => x * b) r t)
        (nPair (nle t.succ n) (nle n (t * b))))))

theorem nClogIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n))
    (b n z : Nat) : nClog b n z ↔ z = ceilLog b n := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro small rest
    by_cases hb : b ≤ 1
    · exact no ((small ((nleIff _ _).mpr hb)).trans
        (ceilSmall (fun h => Nat.not_lt_of_ge hb h.1)).symm)
    apply rest
    intro low big
    by_cases hn : n ≤ 1
    · exact no ((low ((nleIff _ _).mpr hn)).trans
        (ceilSmall (fun h => Nat.not_lt_of_ge hn h.2)).symm)
    have a := Nat.lt_of_not_ge hb
    have p := Nat.lt_of_not_ge hn
    apply big ((nltIff _ _).mpr a) ((nltIff _ _).mpr p)
    intro r hr
    apply hr
    intro t ht
    apply ht
    intro e data
    apply data
    intro trace size
    have eq := (nPowerIff total _ _ _).mp trace
    subst t
    apply size
    intro left right
    exact no (e.symm.trans (ceilOnly a p ((nltIff _ _).mp left) ((nleIff _ _).mp right)))
  · intro h
    subst z
    intro f
    apply f
    · intro hb
      exact ceilSmall (fun p => Nat.not_lt_of_ge ((nleIff _ _).mp hb) p.1)
    · intro g
      apply g
      · intro hn
        exact ceilSmall (fun p => Nat.not_lt_of_ge ((nleIff _ _).mp hn) p.2)
      · intro hb hn no
        obtain ⟨r,e,left,right⟩ := ceilBounds ((nltIff _ _).mp hb) ((nltIff _ _).mp hn)
        apply no r
        intro deny
        apply deny (b^r)
        intro k
        apply k e
        intro l
        apply l ((nPowerIff total _ _ _).mpr rfl)
        intro j
        exact j ((nltIff _ _).mpr left) ((nleIff _ _).mpr right)

instance splitNeg {P : Prop} [Splits P] : Splits (¬P) :=
  ⟨(Splits.split (P := P)).elim (fun p => .inr (fun h => h p)) Or.inl⟩

theorem npredIff (n k : Nat) :
    nPair (nle 1 n → 1 + k = n) (nle n 1 → k = 0) ↔ k = n.pred := by
  have e : n.pred = n - 1 := by cases n <;> rfl
  rw [e]
  exact nsubIff n 1 k

-- A Fibonacci table starts with 0 and 1, unlike the one-step
-- recurrences used by powers and factorials.
def iterNat {α : Sort u} (f : α → α) : Nat → α → α
  | 0, a => a
  | k+1, a => iterNat f k (f a)

def fibStep (p : Nat × Nat) : Nat × Nat := (p.2, p.1 + p.2)
def fibNat (n : Nat) := (iterNat fibStep n (0,1)).1

theorem iterateOnce (n : Nat) (p : Nat × Nat) :
    iterNat fibStep n.succ p = fibStep (iterNat fibStep n p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [iterNat, iterNat.eq_2 fibStep p n]
    exact ih _

theorem fibNext (n : Nat) : fibNat n.succ.succ = fibNat n + fibNat n.succ := by
  unfold fibNat
  rw [iterateOnce n.succ, iterateOnce n]
  rfl

abbrev nFib (n z : Nat) :=
  nEx fun a => nEx fun b => nPair (nCell a b 0 0) (nPair (nCell a b 1 1)
    (nPair (∀ i x y, nle i.succ.succ n → nCell a b i x → nCell a b i.succ y →
      nCell a b i.succ.succ (x+y)) (nCell a b n z)))

theorem fibRead {n z : Nat} (p : nFib n z) : z = fibNat n := by
  apply Decidable.byContradiction
  intro bad
  apply p
  intro a ha
  apply ha
  intro b hb
  apply hb
  intro zero more
  apply more
  intro one rest
  apply rest
  intro next last
  have paired (i : Nat) (hi : i ≤ n) :
      nCell a b i (fibNat i) ∧ (i.succ ≤ n → nCell a b i.succ (fibNat i.succ)) := by
    induction i with
    | zero => exact ⟨zero,fun _ => one⟩
    | succ i ih =>
      obtain ⟨l,r⟩ := ih (Nat.le_of_lt hi)
      refine ⟨r hi,fun h => ?_⟩
      rw [fibNext]
      exact next i _ _ ((nleIff _ _).mpr h) l (r hi)
  exact bad (singleCell last (paired n (Nat.le_refl _)).1)

theorem nFibIff (total : ∀ n, nEx (nFib n)) (n z : Nat) : nFib n z ↔ z = fibNat n :=
  ⟨fibRead, fun e bad => total n fun k h =>
    have eq : k = z := (fibRead h).trans e.symm
    (eq ▸ h : nFib n z) bad⟩

-- The stock recurrence has the same reduction equations as the
-- Peano natural-number binomial coefficient in the pinned source.
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => chooseNat n k + chooseNat n (k+1)

theorem chooseEmpty {n k : Nat} (h : n < k) : chooseNat n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k =>
      have a := Nat.lt_of_succ_lt_succ h
      rw [chooseNat, ih a, ih (Nat.lt_succ_of_lt a)]

theorem chooseSelf (n : Nat) : chooseNat n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chooseNat, ih, chooseEmpty (Nat.lt_succ_self _)]

theorem facPos (n : Nat) : 0 < facNat n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [facNat]
    exact Nat.mul_pos (Nat.succ_pos _) ih

theorem facStepProd {n k r : Nat} (sum : k.succ + r.succ = n.succ)
    (h : facNat k * facNat r.succ * chooseNat n k = facNat n)
    (j : facNat k.succ * facNat r * chooseNat n k.succ = facNat n) :
    facNat k.succ * facNat r.succ * chooseNat n.succ k.succ = facNat n.succ := by
  have a : facNat k.succ * facNat r.succ * chooseNat n k = k.succ * facNat n := by
    rw [facNat.eq_2 k, mulAssoc k.succ, mulAssoc k.succ, h]
  have b : facNat k.succ * facNat r.succ * chooseNat n k.succ = r.succ * facNat n := by
    rw [facNat.eq_2 r, mulSwap _ r.succ, mulAssoc r.succ, j]
  rw [chooseNat, Nat.mul_add, a, b, Nat.mul_comm k.succ, Nat.mul_comm r.succ, ← Nat.mul_add, sum,
    Nat.mul_comm, facNat.eq_2 n]

theorem facSplit (n k r : Nat) (sum : k + r = n) :
    facNat k * facNat r * chooseNat n k = facNat n := by
  induction n generalizing k r with
  | zero =>
    cases k with
    | zero =>
      rw [Nat.zero_add] at sum
      subst r
      rfl
    | succ k =>
      rw [Nat.succ_add] at sum
      exact nomatch sum
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.zero_add] at sum
      subst r
      rw [facNat.eq_1, Nat.one_mul, chooseNat, Nat.mul_one]
    | succ k =>
      cases r with
      | zero =>
        rw [Nat.add_zero] at sum
        rw [sum, facNat.eq_1, Nat.mul_one, chooseSelf, Nat.mul_one]
      | succ r =>
        have left : k + r.succ = n := Nat.succ.inj ((Nat.succ_add _ _).symm.trans sum)
        have right : k.succ + r = n := Nat.succ.inj ((Nat.add_succ _ _).symm.trans sum)
        exact facStepProd sum (ih _ _ left) (ih _ _ right)

abbrev nFac (n : Nat) := nTrace (fun i x => i.succ*x) n

abbrev nChoose (n k z : Nat) := nPair
  (nle n.succ k → z = 0)
  (nle k n → nEx fun r => nEx fun x => nEx fun y => nEx fun w =>
    nPair (k+r = n) (nPair (nFac n x) (nPair (nFac k y)
      (nPair (nFac r w) (y*w*z = x)))))

theorem nChooseIff (total : ∀ n, nEx (nFac n))
    (n k z : Nat) : nChoose n k z ↔ z = chooseNat n k := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro zero pos
    by_cases order : k ≤ n
    · apply pos ((nleIff _ _).mpr order)
      intro r er
      apply er
      intro x ex
      apply ex
      intro y ey
      apply ey
      intro w witnesses
      apply witnesses
      intro e more
      apply more
      intro h₁ rest
      apply rest
      intro h₂ last
      apply last
      intro h₃ value
      have a := (nFactorialIff total _ _).mp h₁
      have b := (nFactorialIff total _ _).mp h₂
      have c := (nFactorialIff total _ _).mp h₃
      rw [a,b,c] at value
      exact bad (mulCancel (Nat.mul_pos (facPos k) (facPos r))
        (value.trans (facSplit n k r e).symm))
    · have lt := Nat.lt_of_not_ge order
      exact bad ((zero ((nltIff _ _).mpr lt)).trans (chooseEmpty lt).symm)
  · intro h
    subst z
    intro f
    apply f
    · exact fun e => chooseEmpty ((nltIff _ _).mp e)
    · intro le no
      obtain ⟨r,e⟩ := Nat.le.dest ((nleIff _ _).mp le)
      apply no r
      intro nx
      apply nx (facNat n)
      intro ny
      apply ny (facNat k)
      intro nw
      apply nw (facNat r)
      intro p
      apply p e
      intro q
      apply q ((nFactorialIff total _ _).mpr rfl)
      intro s
      apply s ((nFactorialIff total _ _).mpr rfl)
      intro t
      exact t ((nFactorialIff total _ _).mpr rfl) (facSplit n k r e)

-- A constructive finite search is enough to recover bounded witnesses
-- from the negative interpretation. No choice of a global witness function.
theorem splitWindow (P : Nat → Prop) [∀ k, Splits (P k)] (n : Nat) :
    (∃ k, k < n ∧ P k) ∨ ¬ (∃ k, k < n ∧ P k) := by
  induction n with
  | zero => exact .inr (fun ⟨_,h,_⟩ => Nat.not_lt_zero _ h)
  | succ n ih =>
    cases ih with
    | inl f =>
      obtain ⟨k,h,p⟩ := f
      exact .inl ⟨k,Nat.lt_succ_of_lt h,p⟩
    | inr no =>
      cases Splits.split (P := P n) with
      | inl hn => exact .inl ⟨n,Nat.lt_succ_self n,hn⟩
      | inr hn =>
        exact .inr fun ⟨k,h,p⟩ =>
          (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim
            (fun e => no ⟨k,e,p⟩) (fun e => hn (e ▸ p))

instance boundedStable (P : Nat → Prop) [∀ k, Splits (P k)] (n : Nat) :
    Stable (∃ k, k < n ∧ P k) :=
  ⟨fun h => (splitWindow P n).elim id (fun no => False.elim (h no))⟩

theorem splitReduced (P : Nat → Prop) [∀ k, Splits (P k)] (n : Nat)
    (shrink : ∀ i, P i → ∃ j, j < n ∧ P j) : (∃ k, P k) ∨ ¬ (∃ k, P k) :=
  (splitWindow P n).elim (fun ⟨i,_,p⟩ => .inl ⟨i,p⟩)
    (fun no => .inr (fun ⟨i,p⟩ => no (shrink i p)))

theorem reduceFactor {x a c : Nat} (le : x * a ≤ c) :
    ∃ y, y < c.succ ∧ y * a = x * a := by
  cases a with
  | zero => exact ⟨0,Nat.succ_pos _,rfl⟩
  | succ a =>
    exact ⟨x,Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) le),rfl⟩

instance splitLinearTail (t b c : Nat) : Splits (∃ y : Nat, t + y*b = c) :=
  ⟨splitReduced (fun y => t + y*b = c) c.succ (fun y h => by
    obtain ⟨z,lt,e⟩ := reduceFactor (show y*b ≤ c from h ▸ Nat.le_add_left _ _)
    exact ⟨z,lt,(congrArg (t + ·) e).trans h⟩)⟩

instance linearTailStable (t b c : Nat) : Stable (∃ y : Nat, t + y*b = c) :=
  ⟨fun h => Splits.split.elim id (fun no => False.elim (h no))⟩

instance linearPairStable (a b c : Nat) : Stable (∃ x y : Nat, x*a + y*b = c) :=
  ⟨fun h => (splitReduced (fun x => ∃ y : Nat, x*a + y*b = c) c.succ (fun x ⟨y,w⟩ => by
    obtain ⟨z,lt,e⟩ := reduceFactor (show x*a ≤ c from Nat.le.intro w)
    exact ⟨z,lt,y,(congrArg (· + y*b) e).trans w⟩)).elim id (fun no => False.elim (h no))⟩

instance splitsOr {P Q : Prop} [Splits P] [Splits Q] : Splits (P ∨ Q) :=
  ⟨(Splits.split (P := P)).elim (fun p => .inl (.inl p))
    (fun f => (Splits.split (P := Q)).elim (fun q => .inl (.inr q))
      (fun g => .inr (fun h => h.elim f g)))⟩

instance stableDoubleChoice (a : Nat) : Stable (∃ k : Nat, a = 2*k ∨ a = 2*k+1) :=
  ⟨fun h => (splitReduced (fun k => a = 2*k ∨ a = 2*k+1) a.succ (fun k p => by
    have le : 2*k ≤ a := p.elim (fun e => Nat.le_of_eq e.symm) (fun e => Nat.le.intro e.symm)
    have sm : k ≤ 2*k := Nat.mul_comm k 2 ▸ (show k ≤ k*2 from Nat.le_add_left _ _)
    exact ⟨k,Nat.lt_succ_of_le (Nat.le_trans sm le),p⟩)).elim id (fun no => False.elim (h no))⟩

-- The arithmetic definitions here are independent of the algebraic
-- structures behind the Mathlib spelling. All logic is constructive.
abbrev oddNat (n : Nat) : Prop := ∃ a : Nat, n = 2*a + 1

instance splitOdd (n : Nat) : Splits (oddNat n) :=
  ⟨splitReduced (fun a => n = 2*a + 1) n.succ (fun a e => by
    have small : a ≤ 2*a := (double a).symm ▸ Nat.le_add_left a a
    exact ⟨a,Nat.lt_succ_of_le (Nat.le_trans small (Nat.le.intro e.symm)),e⟩)⟩

instance stableOdd (n : Nat) : Stable (oddNat n) :=
  ⟨fun f => Splits.split.elim id (fun no => False.elim (f no))⟩

theorem nOddIff (n : Nat) :
    ((∀ a : Nat, n = 2*a + 1 → False) → False) ↔ oddNat n :=
  ⟨fun h => Stable.take (fun no => h fun a e => no ⟨a,e⟩),
   fun ⟨a,e⟩ f => f a e⟩

def primeNat (n : Nat) : Prop := 1 < n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

theorem nPrimeIff (n : Nat) :
    ((nle 2 n → (∀ d : Nat, nDvd d n → (d = 1 → False) → d = n) → False) → False) ↔
      primeNat n :=
  nAndIff (nltIff 1 n) (forall_congr' fun d : Nat =>
    imp_congr (nDvdIff d n) (nOrIff Iff.rfl Iff.rfl))

instance splitNot {P : Prop} [Splits P] : Splits (¬P) :=
  ⟨Splits.split.elim (fun p => Or.inr fun f => f p) Or.inl⟩

instance splitCoprime (a b : Nat) : Splits (Nat.Coprime a b) :=
  splitEq (Nat.gcd a b) 1

instance splitPrime (n : Nat) : Splits (primeNat n) := by
  constructor
  by_cases h : 1 < n
  · have nz : n ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (Nat.succ_pos 0) h)
    cases splitWindow (fun d => d ∣ n ∧ ¬(d = 1 ∨ d = n)) n.succ with
    | inl bad =>
      obtain ⟨d,_,w,no⟩ := bad
      exact .inr fun p => no (p.2 d w)
    | inr good =>
      refine .inl ⟨h,fun d hd => ?_⟩
      exact Stable.take fun no => good ⟨d,Nat.lt_succ_of_le (dvdSmaller hd nz),hd,no⟩
  · exact .inr fun p => h p.1

instance stablePrime (n : Nat) : Stable (primeNat n) :=
  ⟨fun f => Splits.split.elim id (fun no => False.elim (f no))⟩

-- Recovering an existential needs a valid search bound, not just a
-- decision for each numeral. Include the unbounded divisors of zero.
theorem smallFactor (p : Nat) (lo : 1 < p) (hi : p ≤ 3) : primeNat p := by
  refine ⟨lo,fun d h => ?_⟩
  have nz : p ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (Nat.succ_pos 0) lo)
  have le := dvdSmaller h nz
  match d with
  | 0 =>
    obtain ⟨k,e⟩ := h
    exact False.elim (nz (e.trans (Nat.zero_mul _)))
  | 1 => exact .inl rfl
  | 2 =>
    cases Nat.lt_or_eq_of_le (show 2 ≤ p from lo) with
    | inr e => exact .inr e
    | inl hlt =>
      have e := Nat.le_antisymm hi (show 3 ≤ p from hlt)
      have f : 2 ∣ 3 := e ▸ h
      exact False.elim (Nat.noConfusion ((dvdMod 2 3).mp f))
  | Nat.succ (Nat.succ (Nat.succ k)) =>
    exact .inr (Nat.le_antisymm le (Nat.le_trans hi
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))))

theorem byBound {P : Nat → Prop} [∀ i, Splits (P i)] (n : Nat)
    (cut : ∀ i, P i → ∃ j, j < n ∧ P j) : Stable (∃ i, P i) :=
  ⟨fun h => (splitReduced P n cut).elim id (fun no => False.elim (h no))⟩

instance boundedFactors (n : Nat) : Stable (∃ p, primeNat p ∧ p ∣ n) := by
  cases n with
  | zero =>
    exact ⟨fun _ => ⟨2,smallFactor 2 (Nat.le_refl _) (Nat.le_succ _),dvdToZero 2⟩⟩
  | succ k =>
    exact byBound (P := fun p => primeNat p ∧ p ∣ k.succ) k.succ.succ fun p h =>
      ⟨p,Nat.lt_succ_of_le (dvdSmaller h.2 (Nat.ne_of_gt (Nat.succ_pos _))),h⟩

instance boundedOddFactors (n : Nat) : Stable (∃ p, primeNat p ∧ p ∣ n ∧ oddNat p) := by
  cases n with
  | zero =>
    exact ⟨fun _ => ⟨3,smallFactor 3 (Nat.le_succ _) (Nat.le_refl _),dvdToZero 3,1,rfl⟩⟩
  | succ k =>
    exact byBound (P := fun p => primeNat p ∧ p ∣ k.succ ∧ oddNat p) k.succ.succ fun p h =>
      ⟨p,Nat.lt_succ_of_le (dvdSmaller h.2.1 (Nat.ne_of_gt (Nat.succ_pos _))),h⟩

instance boundedCommon (a b : Nat) : Stable (∃ p, primeNat p ∧ p ∣ a ∧ p ∣ b) := by
  by_cases x : a = 0
  · by_cases y : b = 0
    · subst a; subst b
      exact ⟨fun _ => ⟨2,smallFactor 2 (Nat.le_refl _) (Nat.le_succ _),dvdToZero 2,dvdToZero 2⟩⟩
    · exact byBound (P := fun p => primeNat p ∧ p ∣ a ∧ p ∣ b) b.succ fun p h =>
        ⟨p,Nat.lt_succ_of_le (dvdSmaller h.2.2 y),h⟩
  · exact byBound (P := fun p => primeNat p ∧ p ∣ a ∧ p ∣ b) a.succ fun p h =>
      ⟨p,Nat.lt_succ_of_le (dvdSmaller h.2.1 x),h⟩

instance boundedProper (n : Nat) : Stable (∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n) := by
  by_cases x : n = 0
  · subst n
    exact ⟨fun _ => ⟨2,dvdToZero 2,fun h => Nat.noConfusion (Nat.succ.inj h),Nat.ne_of_gt (Nat.succ_pos _)⟩⟩
  · exact byBound (P := fun d => d ∣ n ∧ d ≠ 1 ∧ d ≠ n) n.succ fun d h =>
      ⟨d,Nat.lt_succ_of_le (dvdSmaller h.1 x),h⟩

instance boundedProperLt (n : Nat) : Stable (∃ d : Nat, d ∣ n ∧ 2 ≤ d ∧ d < n) :=
  byBound (P := fun d => d ∣ n ∧ 2 ≤ d ∧ d < n) n fun d h => ⟨d,h.2.2,h⟩

instance boundedInterval (a b : Nat) : Stable (∃ p : Nat, primeNat p ∧ a < p ∧ p ≤ b) :=
  byBound (P := fun p => primeNat p ∧ a < p ∧ p ≤ b) b.succ fun p h => ⟨p,Nat.lt_succ_of_le h.2.2,h⟩

instance splitFactorPair (n d : Nat) : Splits (∃ e, d < n ∧ e < n ∧ d*e = n) :=
  ⟨splitReduced (fun e => d < n ∧ e < n ∧ d*e = n) n fun e h => ⟨e,h.2.1,h⟩⟩

instance stablePairInner (n d : Nat) : Stable (∃ e, d < n ∧ e < n ∧ d*e = n) :=
  ⟨fun h => (splitFactorPair n d).split.elim id fun no => False.elim (h no)⟩

instance stableFactors (n : Nat) : Stable (∃ d e, d < n ∧ e < n ∧ d*e = n) :=
  byBound (P := fun d => ∃ e, d < n ∧ e < n ∧ d*e = n) n
    fun d h => ⟨d,h.elim (fun _ q => q.1),h⟩
-- From a witness, isolate a least one by finite search below that
-- witness. The later PA bound on this least element never presupposes
-- that a prime above the threshold exists.
theorem leastGiven (P : Nat → Prop) [∀ i, Splits (P i)] {m : Nat} (h : P m) :
    ∃ p, P p ∧ ∀ i, P i → p ≤ i := by
  suffices ∀ n : Nat, (∃ i, i < n ∧ P i) → ∃ p, P p ∧ ∀ i, P i → p ≤ i from
    this m.succ ⟨m,Nat.lt_succ_self m,h⟩
  intro n
  induction n with
  | zero => exact fun ⟨i,lt,_⟩ => False.elim (Nat.not_lt_zero i lt)
  | succ n ih =>
    intro e
    cases splitWindow P n with
    | inl f => exact ih f
    | inr small =>
      obtain ⟨i,lt,p⟩ := e
      exact ⟨i,p,fun k q => Nat.le_trans (Nat.le_of_lt_succ lt)
        (Nat.le_of_not_gt (fun hk => small ⟨k,hk,q⟩))⟩

abbrev nPrime (p : Nat) : Prop :=
  (nle 2 p → (∀ d : Nat, nDvd d p → (d = 1 → False) → d = p) → False) → False

theorem primeWindowIff
    (total : ∀ n, nEx (nTrace (fun i x => i.succ*x) n))
    (limit : ∀ n p x, nPrime p → nle n p →
      (∀ q, nPrime q → nle n q → nle p q) →
      nTrace (fun i x => i.succ*x) n x → nle p (x+1)) :
    (∀ n, nEx (fun p => nPair (nle n p) (nPrime p))) ↔
      ∀ n, ∃ p, n ≤ p ∧ primeNat p := by
  refine forall_congr' fun n => ?_
  let P := fun p => n ≤ p ∧ primeNat p
  have cut : ∀ i, P i → ∃ p, p < (facNat n + 1).succ ∧ P p := by
    intro i given
    obtain ⟨p,hp,least⟩ := leastGiven P given
    have bound := limit n p (facNat n) ((nPrimeIff _).mpr hp.2) ((nleIff _ _).mpr hp.1)
      (fun q hq ge => (nleIff _ _).mpr
        (least q ⟨(nleIff _ _).mp ge,(nPrimeIff _).mp hq⟩))
      ((nFactorialIff total n _).mpr rfl)
    exact ⟨p,Nat.lt_succ_of_le ((nleIff _ _).mp bound),hp⟩
  letI : Stable (∃ p, n ≤ p ∧ primeNat p) := byBound (P := P) _ cut
  exact nExistsIff fun p => nAndIff (nleIff n p) (nPrimeIff p)

-- Finset.card of a filtered range reduces to this list computation.
-- Work directly with it so theorems depend only on natural arithmetic.
def coprimeTest (n i : Nat) : Bool := decide (Nat.gcd n i = 1)
def phiNat (n : Nat) : Nat := ((List.range n).filter (coprimeTest n)).length

def tally (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => if p i then (tally p i).succ else tally p i

theorem filteredHead (p : Nat → Bool) (n : Nat) (xs : List Nat) :
    (n :: xs).filter p = if p n then n :: xs.filter p else xs.filter p := by
  have e : (n :: xs).filter p =
      (match p n with | true => n :: xs.filter p | false => xs.filter p) := rfl
  rw [e]
  cases p n <;> rfl

theorem tallyLength (p : Nat → Bool) (n : Nat) (xs : List Nat) :
    ((List.range.loop n xs).filter p).length = tally p n + (xs.filter p).length := by
  induction n generalizing xs with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    change ((List.range.loop n (n :: xs)).filter p).length = _
    rw [ih, filteredHead, tally]
    by_cases h : p n = true
    · rw [if_pos h,if_pos h,List.length_cons,Nat.succ_add,Nat.add_succ]
    · rw [if_neg h,if_neg h]

theorem phiValue (n : Nat) : phiNat n = tally (coprimeTest n) n :=
  tallyLength (coprimeTest n) n []

abbrev nCop (n i : Nat) := ∀ d : Nat, nDvd d n → nDvd d i → d = 1

abbrev nCount (n k z : Nat) :=
  nEx fun a => nEx fun b => nPair (nCell a b 0 0)
    (nPair (∀ i x, nle i.succ k → nCell a b i x →
      nPair (nCop n i → nCell a b i.succ x.succ)
        ((nCop n i → False) → nCell a b i.succ x))
      (nCell a b k z))

theorem readCount {n k z : Nat} (trace : nCount n k z) : z = tally (coprimeTest n) k := by
  apply Decidable.byContradiction
  intro bad
  apply trace
  intro a row
  apply row
  intro b cells
  apply cells
  intro first rest
  apply rest
  intro advance last
  have atIndex (i : Nat) (hi : i ≤ k) : nCell a b i (tally (coprimeTest n) i) := by
    induction i with
    | zero => exact first
    | succ i ih =>
      have step := advance i _ ((nltIff i k).mpr hi) (ih (Nat.le_of_lt hi))
      rw [tally]
      intro reject
      apply step
      intro yes no
      by_cases h : Nat.gcd n i = 1
      · rw [if_pos (show coprimeTest n i = true from decide_eq_true h)] at reject
        exact yes ((nCoprimeIff _ _).mpr h) reject
      · have miss : ¬ coprimeTest n i = true := fun e => h (of_decide_eq_true e)
        rw [if_neg miss] at reject
        exact no (fun c => h ((nCoprimeIff _ _).mp c)) reject
  exact bad (singleCell last (atIndex k (Nat.le_refl k)))

theorem nTotientIff (total : ∀ n, nEx (nCount n n)) (n z : Nat) :
    nCount n n z ↔ z = phiNat n :=
  ⟨fun h => (readCount h).trans (phiValue n).symm, fun e no => total n fun x h =>
    have eq : x = z := (readCount h).trans ((phiValue n).symm.trans e.symm)
    (eq ▸ h : nCount n n z) no⟩

-- The lexicographic recursion is made explicit so each equation uses
-- only WellFounded.fix_eq and the two elementary predecessor steps.
abbrev spot := (_ : Nat) ×' Nat
abbrev steps : WellFoundedRelation spot :=
  invImage (fun x => PSigma.casesOn x (fun a b => (a, b))) Prod.instWellFoundedRelation

def multiBody (x : spot) : ((y : spot) → steps.rel y x → Nat) → Nat :=
  PSigma.casesOn (motive := fun x => ((y : spot) → steps.rel y x → Nat) → Nat)
    x fun a b go =>
      (match (motive := (a b : Nat) → ((y : spot) → steps.rel y ⟨a,b⟩ → Nat) → Nat) a,b with
        | _, 0 => fun _ => 1
        | 0, _+1 => fun _ => 0
        | n+1, k+1 => fun f =>
          f ⟨n,k+1⟩ (Prod.Lex.left _ _ (Nat.lt_succ_self _)) +
          f ⟨n+1,k⟩ (Prod.Lex.right _ (Nat.lt_succ_self _))) go

def multiNat (m n : Nat) : Nat := steps.wf.fix (C := fun _ => Nat) multiBody ⟨m,n⟩

theorem multiZero (m : Nat) : multiNat m 0 = 1 := by
  unfold multiNat
  rw [WellFounded.fix_eq]
  rfl

theorem multiEmpty (n : Nat) : multiNat 0 (n+1) = 0 := by
  unfold multiNat
  rw [WellFounded.fix_eq]
  rfl

theorem multiAdd (m n : Nat) :
    multiNat (m+1) (n+1) = multiNat m (n+1) + multiNat (m+1) n := by
  unfold multiNat
  rw [WellFounded.fix_eq]
  rfl

theorem multiValue (m n : Nat) : multiNat m n = chooseNat (m+n-1) n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact multiZero 0
    | succ n =>
      rw [multiEmpty, Nat.zero_add]
      exact (chooseEmpty (Nat.lt_succ_self n)).symm
  | succ m ih =>
    induction n with
    | zero => rw [multiZero, chooseNat]
    | succ n inner =>
      rw [multiAdd, ih, inner]
      change chooseNat (m+n.succ-1) n.succ + chooseNat (m.succ+n-1) n =
        chooseNat (m.succ+n.succ-1) n.succ
      rw [Nat.succ_add m n, Nat.succ_add m n.succ, Nat.add_succ m n]
      change chooseNat (m+n) n.succ + chooseNat (m+n) n =
        chooseNat (m+n).succ n.succ
      rw [chooseNat, Nat.add_comm]

def ascend (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n+k) * ascend n k
def descend (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n-k) * descend n k

theorem ascendSplit (r k : Nat) :
    facNat r * ascend (r+1) k = facNat (r+k) := by
  induction k with
  | zero => rw [ascend, Nat.mul_one, Nat.add_zero]
  | succ k ih =>
    rw [ascend, Nat.succ_add, mulSwap, ih, Nat.add_succ, facNat]

theorem descendSplit (n k r : Nat) (gap : k+r = n) :
    facNat r * descend n k = facNat n := by
  induction k generalizing r with
  | zero =>
    rw [Nat.zero_add] at gap
    subst r
    rw [descend, Nat.mul_one]
  | succ k ih =>
    have step : k + r.succ = n := (Nat.add_succ _ _).trans ((Nat.succ_add _ _).symm.trans gap)
    have e : n - k = r.succ := (readSub step).symm
    rw [descend, e, ← mulAssoc, Nat.mul_comm _ r.succ, ← facNat.eq_2, ih r.succ step]

theorem descendEmpty {n k : Nat} (h : n < k) : descend n k = 0 := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e => subst n; rw [descend, Nat.sub_self, Nat.zero_mul]
    | inr lt => rw [descend, ih lt, Nat.mul_zero]

theorem descendValue (n k : Nat) : descend n k = facNat k * chooseNat n k := by
  by_cases h : k ≤ n
  · obtain ⟨r,e⟩ := Nat.le.dest h
    apply mulCancel (facPos r)
    rw [descendSplit _ _ _ e, ← mulAssoc, Nat.mul_comm (facNat r), facSplit _ _ _ e]
  · have lt := Nat.lt_of_not_ge h
    rw [descendEmpty lt, chooseEmpty lt, Nat.mul_zero]

theorem ascendValue (n k : Nat) : ascend n k = facNat k * multiNat n k := by
  cases n with
  | zero =>
    induction k with
    | zero => rw [ascend, multiZero, facNat.eq_1, Nat.mul_one]
    | succ k ih =>
      rw [ascend, ih, multiEmpty, Nat.mul_zero]
      cases k with
      | zero => rw [Nat.zero_add, Nat.zero_mul]
      | succ k => rw [multiEmpty, Nat.mul_zero, Nat.mul_zero]
  | succ n =>
    rw [multiValue, Nat.succ_add]
    change ascend n.succ k = facNat k * chooseNat (n+k) k
    apply mulCancel (facPos n)
    rw [ascendSplit, ← mulAssoc, Nat.mul_comm (facNat n), facSplit _ _ _ (Nat.add_comm k n)]

abbrev nMulti (n k z : Nat) := nEx fun row => nPair
  (nPair (nle 1 (n+k) → 1+row = n+k) (nle (n+k) 1 → row = 0))
  (nChoose row k z)

theorem nMultiIff (total : ∀ n, nEx (nFac n)) (n k z : Nat) :
    nMulti n k z ↔ z = multiNat n k := by
  rw [multiValue]
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro row pair
    apply pair
    intro sub chosen
    have e := (nsubIff (n+k) 1 row).mp sub
    subst row
    exact bad ((nChooseIff total _ _ _).mp chosen)
  · intro e reject
    exact reject (n+k-1) (fun f => f ((nsubIff _ _ _).mpr rfl) ((nChooseIff total _ _ _).mpr e))

def centralNat (n : Nat) := chooseNat (2*n) n

theorem nCentralIff (total : ∀ n, nEx (nFac n)) (n z : Nat) :
    nChoose (2*n) n z ↔ z = centralNat n :=
  nChooseIff total _ _ _

abbrev nOrdered (P : Nat → Prop) (k z : Nat) :=
  nEx fun f => nEx fun y => nPair (nFac k f) (nPair (P y) (z = f*y))

theorem nOrderedIff (total : ∀ n, nEx (nFac n)) {P : Nat → Prop}
    {x : Nat} (read : ∀ y, P y ↔ y = x) (k z : Nat) :
    nOrdered P k z ↔ z = facNat k * x := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro f next
    apply next
    intro y row
    apply row
    intro fac last
    apply last
    intro chosen e
    have hf := (nFactorialIff total _ _).mp fac
    have hy := (read _).mp chosen
    subst f
    subst y
    exact bad e
  · intro e reject
    exact reject (facNat k) fun more =>
      more x (fun f => f ((nFactorialIff total _ _).mpr rfl) fun g => g ((read _).mpr rfl) e)

theorem nAscIff (total : ∀ n, nEx (nFac n)) (n k z : Nat) :
    nOrdered (nMulti n k) k z ↔ z = ascend n k := by
  rw [ascendValue]
  exact nOrderedIff total (nMultiIff total _ _) _ _

theorem nDescIff (total : ∀ n, nEx (nFac n)) (n k z : Nat) :
    nOrdered (nChoose n k) k z ↔ z = descend n k := by
  rw [descendValue]
  exact nOrderedIff total (nChooseIff total _ _) _ _

end Peanlib.Compare

namespace Peanlib.ValuationView
open Peanlib.Compare

def maxPowDvdDiv (p n : Nat) : Nat × Nat :=
  if H : 1 < p ∧ n ≠ 0 then
    go p H
  else
    (0, n)
  where
  go (p : Nat) (hp : 1 < p ∧ n ≠ 0) :=
    if hmod : n % p = 0 then
      let (e, q) := go (p * p) ⟨Nat.lt_of_lt_of_le hp.1 (by
        have h := Nat.mul_le_mul_left p (Nat.le_of_lt hp.1)
        rw [Nat.mul_one] at h
        exact h), hp.2⟩
      if q % p = 0 then (2 * e + 1, q / p) else (2 * e, q)
    else
      (0, n)
  termination_by n / p
  decreasing_by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
    have he : p * (n / p) = n := by
      have h := splitNat hp0 n
      rw [hmod, Nat.add_zero] at h
      exact h
    have hmul : p * (p * (n / (p*p))) ≤ p * (n / p) := by
      rw [← mulAssoc, he]
      exact divLower n (p*p)
    have hprle : p * (n / (p*p)) ≤ n / p :=
      Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge hmul (Nat.mul_lt_mul_of_pos_left h hp0))
    have qpos : 0 < n / p := Nat.zero_lt_of_ne_zero (fun hq => hp.2 (by
      rw [hq, Nat.mul_zero] at he
      exact he.symm))
    by_cases hr : n / (p*p) = 0
    · rw [hr]; exact qpos
    · have hlt := Nat.mul_lt_mul_of_pos_right hp.1 (Nat.zero_lt_of_ne_zero hr)
      rw [Nat.one_mul] at hlt
      exact Nat.lt_of_lt_of_le hlt hprle

def padicValNat (p n : Nat) : Nat := (maxPowDvdDiv p n).1
def divMaxPow (n p : Nat) : Nat := (maxPowDvdDiv p n).2

end Peanlib.ValuationView





namespace Peanlib.ValuationView
open Peanlib.Compare

abbrev Args (n : Nat) := (p : Nat) ×' 1 < p ∧ n ≠ 0
abbrev measure (n : Nat) (x : Args n) := n / x.1

theorem bigSq {n p : Nat} (hp : 1 < p ∧ n ≠ 0) : 1 < p*p ∧ n ≠ 0 := ⟨Nat.lt_of_lt_of_le hp.1 (by
  have h := Nat.mul_le_mul_left p (Nat.le_of_lt hp.1)
  rw [Nat.mul_one] at h
  exact h), hp.2⟩

theorem decreasing {n p : Nat} (hp : 1 < p ∧ n ≠ 0) (hmod : n % p = 0) : n / (p*p) < n / p := by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
    have he : p * (n / p) = n := by
      have h := splitNat hp0 n
      rw [hmod, Nat.add_zero] at h
      exact h
    have hmul : p * (p * (n / (p*p))) ≤ p * (n / p) := by
      rw [← mulAssoc, he]
      exact divLower n (p*p)
    have hprle : p * (n / (p*p)) ≤ n / p :=
      Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge hmul (Nat.mul_lt_mul_of_pos_left h hp0))
    have qpos : 0 < n / p := Nat.zero_lt_of_ne_zero (fun hq => hp.2 (by
      rw [hq, Nat.mul_zero] at he
      exact he.symm))
    by_cases hr : n / (p*p) = 0
    · rw [hr]; exact qpos
    · have hlt := Nat.mul_lt_mul_of_pos_right hp.1 (Nat.zero_lt_of_ne_zero hr)
      rw [Nat.one_mul] at hlt
      exact Nat.lt_of_lt_of_le hlt hprle

def step (n : Nat) (x : Args n) (rec : (y : Args n) → InvImage (fun a b : Nat => a < b) (measure n) y x → Nat × Nat) : Nat × Nat :=
  match x with
  | ⟨p,hp⟩ => if hmod : n % p = 0 then
      let (e,q) := rec ⟨p*p,bigSq hp⟩ (decreasing hp hmod)
      if q % p = 0 then (2*e+1,q/p) else (2*e,q)
    else (0,n)

abbrev fuel (n f : Nat) (x : Args n) (h : measure n x < f) : Nat × Nat :=
  WellFounded.Nat.fix.go (measure n) (step n) f x h

def Spec (n p : Nat) (r : Nat × Nat) : Prop := p^r.1 * r.2 = n ∧ ¬ p ∣ r.2

theorem stepSpec {n : Nat} (x : Args n)
    (rec : (y : Args n) → InvImage (fun a b : Nat => a < b) (measure n) y x → Nat × Nat)
    (ih : ∀ y h, Spec n y.1 (rec y h)) : Spec n x.1 (step n x rec) := by
  cases x with
  | mk p hp =>
    change Spec n p (if hmod : n % p = 0 then
      match rec ⟨p*p,bigSq hp⟩ (decreasing hp hmod) with
      | (e,q) => if q % p = 0 then (2*e+1,q/p) else (2*e,q)
      else (0,n))
    by_cases hmod : n % p = 0
    · rw [dif_pos hmod]
      let z : Args n := ⟨p*p,bigSq hp⟩
      have ih' := ih z (decreasing hp hmod)
      cases hq : rec z (decreasing hp hmod) with
      | mk e q =>
        change Spec n (p*p) (rec z (decreasing hp hmod)) at ih'
        rw [hq] at ih'
        change (p*p)^e * q = n ∧ ¬ (p*p) ∣ q at ih'
        change Spec n p (if q % p = 0 then (2*e+1,q/p) else (2*e,q))
        by_cases hqp : q % p = 0
        · rw [if_pos hqp]
          have hsplit := splitNat (Nat.lt_trans Nat.zero_lt_one hp.1) q
          rw [hqp,Nat.add_zero] at hsplit
          constructor
          · change p^(2*e+1)*(q/p)=n
            rw [Nat.pow_succ,powDouble,mulAssoc,hsplit]
            exact ih'.1
          · intro h
            obtain ⟨t,ht⟩ := h
            apply ih'.2
            refine ⟨t, ?_⟩
            change q / p = p * t at ht
            rw [← hsplit,ht,← mulAssoc]
        · rw [if_neg hqp]
          constructor
          · change p^(2*e)*q = n
            rw [powDouble]
            exact ih'.1
          · exact fun h => hqp ((dvdMod p q).mp h)
    · rw [dif_neg hmod]
      exact ⟨Nat.one_mul _, fun h => hmod ((dvdMod p n).mp h)⟩

theorem fuelSpec (n f : Nat) (x : Args n) (h : measure n x < f) : Spec n x.1 (fuel n f x h) := by
  induction f generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    change Spec n x.1 (step n x (fun y hy => fuel n k y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ h))))
    exact stepSpec x _ (fun y hy => ih y _)

theorem goSpec (n p : Nat) (hp : 1 < p ∧ n ≠ 0) : Spec n p (maxPowDvdDiv.go n p hp) := by
  let x : Args n := ⟨p,hp⟩
  delta maxPowDvdDiv.go maxPowDvdDiv.go._unary
  change Spec n p (WellFounded.Nat.fix (measure n) (step n) x)
  change Spec n p (fuel n (WellFounded.Nat.eager (measure n x+1)) x _)
  exact fuelSpec n _ x _

end Peanlib.ValuationView






namespace Peanlib.ValuationView
open Peanlib.Compare

def PlainJoint (p n e q : Nat) : Prop := (p ≤ 1 → e = 0) ∧ (n = 0 → e = 0) ∧
  (p^e*q = n) ∧ (1 < p → n ≠ 0 → ¬p ∣ q)

theorem wholeSpec (p n : Nat) : PlainJoint p n (padicValNat p n) (divMaxPow n p) := by
  unfold padicValNat divMaxPow
  by_cases h : 1 < p ∧ n ≠ 0
  · rw [maxPowDvdDiv.eq_1, dif_pos h]
    have step := goSpec n p h
    exact ⟨fun small => False.elim (Nat.not_lt_of_ge small h.1),fun zero => False.elim (h.2 zero),step.1, fun _ _ => step.2⟩
  · rw [maxPowDvdDiv.eq_1, dif_neg h]
    exact ⟨fun _ => rfl,fun _ => rfl,Nat.one_mul n,fun big nonzero => False.elim (h ⟨big,nonzero⟩)⟩

theorem powAdd (p a b : Nat) : p^(a+b) = p^a*p^b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ k ih =>
    rw [Nat.add_succ,Nat.pow_succ,Nat.pow_succ,ih,mulAssoc]

theorem exponentLe {p n e q f r : Nat} (hp : 1 < p)
    (he : p^e*q = n) (hf : p^f*r = n) (hr : ¬p ∣ r) : e ≤ f := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨k,hk⟩ := Nat.le.dest h
  have hp0 := Nat.lt_trans Nat.zero_lt_one hp
  have hmul : p^f * (p*(p^k*q)) = p^f*r := calc
    _ = ((p^f*p)*p^k)*q := by rw [mulAssoc (p^f*p) (p^k) q, mulAssoc (p^f) p (p^k*q)]
    _ = p^e*q := by rw [← Nat.pow_succ, ← powAdd, hk]
    _ = n := he
    _ = p^f*r := hf.symm
  exact hr ⟨p^k*q,(mulCancel (Nat.pow_pos hp0) hmul).symm⟩

theorem sameJoint {p n e q f r : Nat} (h : PlainJoint p n e q) (g : PlainJoint p n f r) : e = f ∧ q = r := by
  by_cases small : p ≤ 1
  · have e0 := h.1 small
    have f0 := g.1 small
    subst e; subst f
    exact ⟨rfl, ((Nat.one_mul q).symm.trans (h.2.2.1.trans (g.2.2.1.symm.trans (Nat.one_mul r))))⟩
  · by_cases hn : n = 0
    · have e0 := h.2.1 hn
      have f0 := g.2.1 hn
      subst e; subst f
      exact ⟨rfl, ((Nat.one_mul q).symm.trans (h.2.2.1.trans (g.2.2.1.symm.trans (Nat.one_mul r))))⟩
    · have hp := Nat.lt_of_not_ge small
      have e0 := Nat.le_antisymm (exponentLe hp h.2.2.1 g.2.2.1 (g.2.2.2 hp hn))
        (exponentLe hp g.2.2.1 h.2.2.1 (h.2.2.2 hp hn))
      subst f
      exact ⟨rfl,mulCancel (Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one hp)) (h.2.2.1.trans g.2.2.1.symm)⟩

abbrev nProduct (p n e q : Nat) := nEx fun u => nPair (nTrace (fun _ x => x*p) e u) (u*q=n)
abbrev nJoint (p n e q : Nat) := nPair (nle p 1 → e=0) (nPair (n=0 → e=0)
  (nPair (nProduct p n e q) (nle 2 p → (n=0 → False) → nDvd p q → False)))
abbrev nVal (p n e : Nat) := nEx fun q => nJoint p n e q
abbrev nStrip (n p q : Nat) := nEx fun e => nJoint p n e q

theorem nProductIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (p n e q : Nat) : nProduct p n e q ↔ p^e*q=n := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro u hu
    apply hu
    intro htrace he
    have eq := (nPowerIff total _ _ _).mp htrace
    exact no (eq ▸ he)
  · intro he no
    apply no (p^e)
    intro k
    exact k ((nPowerIff total _ _ _).mpr rfl) he

theorem nJointIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (p n e q : Nat) : nJoint p n e q ↔ PlainJoint p n e q :=
  nAndIff (imp_congr (nleIff p 1) Iff.rfl) (nAndIff Iff.rfl
    (nAndIff (nProductIff total p n e q) (imp_congr (nltIff 1 p) (imp_congr Iff.rfl (imp_congr (nDvdIff p q) Iff.rfl)))))

theorem nValIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (p n e : Nat) : nVal p n e ↔ e = padicValNat p n := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro q hq
    exact no (sameJoint ((nJointIff total p n e q).mp hq) (wholeSpec p n)).1
  · intro eq no
    subst e
    exact no (divMaxPow n p) ((nJointIff total _ _ _ _).mpr (wholeSpec p n))

theorem nStripIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (n p q : Nat) : nStrip n p q ↔ q = divMaxPow n p := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro e he
    exact no (sameJoint ((nJointIff total p n e q).mp he) (wholeSpec p n)).2
  · intro eq no
    subst q
    exact no (padicValNat p n) ((nJointIff total _ _ _ _).mpr (wholeSpec p n))

end Peanlib.ValuationView






namespace Peanlib.ValuationView
open Peanlib.Compare

def PrimeBound (p : Nat) := 2 ≤ p ∧ ∀ m : Nat, 2 ≤ m → m < p → ¬ m ∣ p

theorem primeBoundIff (p : Nat) : primeNat p ↔ PrimeBound p := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro m hm ml md
    cases h.2 m md with
    | inl e =>
      rw [e] at hm
      exact Nat.not_lt_of_ge hm (show 1 < 2 from Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 0)))
    | inr e => exact Nat.not_lt_of_ge (Nat.le_of_eq e.symm) ml
  · intro h
    refine ⟨h.1, ?_⟩
    intro d hd
    by_cases h1 : d = 1
    · exact Or.inl h1
    · apply Or.inr
      apply Nat.le_antisymm (dvdSmaller hd (Nat.ne_of_gt (Nat.lt_of_succ_lt h.1)))
      apply Nat.le_of_not_gt
      intro dl
      have d0 : d ≠ 0 := fun e => by
        obtain ⟨k,hk⟩ := hd
        rw [e,Nat.zero_mul] at hk
        exact Nat.not_lt_of_ge (Nat.le_of_eq hk) (Nat.lt_of_succ_lt h.1)
      have d2 : 2 ≤ d := Nat.lt_of_le_of_ne (Nat.zero_lt_of_ne_zero d0) (fun h => h1 h.symm)
      exact h.2 d d2 dl hd

theorem loHiIff (lo hi : Nat) (P : Nat → Prop) :
    (∀ x, hi > x → lo ≤ x → P x) ↔ (∀ x, x < hi-lo → P (lo+x)) := by
  constructor
  · intro h x hx
    by_cases hl : lo ≤ hi
    · apply h (lo+x)
      · have t := Nat.add_lt_add_left hx lo
        rw [addSub hl] at t
        exact t
      · exact Nat.le_add_right _ _
    · have e := subZero (Nat.le_of_not_ge hl)
      rw [e] at hx
      exact False.elim (Nat.not_lt_zero _ hx)
  · intro h x hx hl
    have hlhi := Nat.le_trans hl (Nat.le_of_lt hx)
    have t : lo+(x-lo) < lo+(hi-lo) := by rw [addSub hl,addSub hlhi]; exact hx
    have u := h (x-lo) (Nat.lt_of_add_lt_add_left t)
    rw [addSub hl] at u
    exact u

theorem loHiIff' (lo hi : Nat) (P : Nat → Prop) :
    (∀ x, lo ≤ x → x < hi → P x) ↔ (∀ x, x < hi-lo → P (lo+x)) :=
  ⟨fun h => (loHiIff lo hi P).mp (fun x a b => h x b a),fun h x a b => (loHiIff lo hi P).mpr h x b a⟩

def cleanDvd (a n : Nat) : Decidable (a ∣ n) :=
  @decidable_of_decidable_of_iff (n%a=0) (a∣n) (instDecidableEqNat _ _) (dvdMod a n).symm

def cleanLoHi (lo hi : Nat) (P : Nat → Prop) [d : DecidablePred P] : Decidable (∀ x, lo ≤ x → x < hi → P x) :=
  @decidable_of_iff _ _ (loHiIff' lo hi P).symm (@Nat.decidableBallLT (hi-lo) (fun x _ => P (lo+x)) (fun n _ => d (lo+n)))

def boundDecision (p : Nat) : Decidable (PrimeBound p) :=
  @instDecidableAnd _ _ (Nat.decLe 2 p) (@cleanLoHi 2 p (fun m => ¬m ∣ p) (fun a => @instDecidableNot _ (cleanDvd a p)))

def primeDecision (p : Nat) : Decidable (primeNat p) := @decidable_of_iff' _ _ (primeBoundIff p) (boundDecision p)

def scalarFactor (n p : Nat) : Nat := @ite Nat (primeNat p) (primeDecision p) (padicValNat p n) 0

end Peanlib.ValuationView








namespace Peanlib.ValuationView
open Peanlib.Compare
abbrev nPr (p:Nat) := nPair (nle 2 p) (∀ d : Nat, nDvd d p → (d=1 → False) → d=p)
abbrev nScalarFactor (n p e : Nat) := nPair (nPr p → nVal p n e) ((nPr p → False) → e=0)

theorem nScalarFactorIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (n p e : Nat) :
    nScalarFactor n p e ↔ e = scalarFactor n p := by
  have interpretation : nScalarFactor n p e ↔ ((primeNat p → e = padicValNat p n) ∧ ((primeNat p → False) → e = 0)) := nAndIff (imp_congr (nPrimeIff p) (nValIff total p n e))
    (imp_congr (imp_congr (nPrimeIff p) Iff.rfl) Iff.rfl)
  constructor
  · intro h
    have h' := interpretation.mp h
    cases primeDecision p with
    | isTrue hp => unfold scalarFactor; rw [if_pos hp]; exact h'.1 hp
    | isFalse hp => unfold scalarFactor; rw [if_neg hp]; exact h'.2 hp
  · intro h
    apply interpretation.mpr
    constructor
    · intro hp; unfold scalarFactor at h; rw [if_pos hp] at h; exact h
    · intro hp; unfold scalarFactor at h; rw [if_neg hp] at h; exact h
end Peanlib.ValuationView


-- Assemble the very same natural multiplication, identity and powers.
-- Only the proof fields differ from Mathlib's instance. Proof irrelevance
-- is built into the kernel, which checks conversion below.
namespace Peanlib.MathlibView
open Peanlib.Compare

@[instance_reducible] def natMonoid : Monoid Nat where
  mul := Nat.mul
  mul_assoc := Peanlib.Compare.mulAssoc
  one := 1
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  npow := fun m n => Nat.pow n m
  npow_zero := Nat.pow_zero
  npow_succ := fun n x => Nat.pow_succ x n

abbrev unit (a : Nat) := @IsUnit Nat natMonoid a
abbrev prime (a : Nat) := @Irreducible Nat natMonoid a

theorem unitIff (n : Nat) : unit n ↔ n = 1 := by
  constructor
  · rintro ⟨u,rfl⟩
    exact dvdEqual (a := u.val) (b := 1) ⟨u.inv,u.val_inv.symm⟩ ⟨u.val,(Nat.one_mul _).symm⟩
  · intro e
    subst n
    exact ⟨⟨1,1,rfl,rfl⟩,rfl⟩

theorem lower (n : Nat) (h : prime n) : 1 < n := by
  cases n with
  | zero =>
    have f : ¬unit 0 := fun u => Nat.noConfusion ((unitIff 0).mp u)
    exact False.elim ((h.isUnit_or_isUnit (a := 0) (b := 0) rfl).elim f f)
  | succ n =>
    cases n with
    | zero => exact False.elim (h.not_isUnit ((unitIff _).mpr rfl))
    | succ n => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem primeIff (n : Nat) : primeNat n ↔ prime n := by
  constructor
  · intro h
    refine ⟨fun u => Nat.ne_of_gt h.1 ((unitIff n).mp u),?_⟩
    intro a b e
    have e' : n = a*b := e
    cases h.2 a ⟨b,e'⟩ with
    | inl one => exact .inl ((unitIff a).mpr one)
    | inr full =>
      have pos : 0 < n := Nat.lt_trans (Nat.succ_pos 0) h.1
      subst a
      exact .inr ((unitIff b).mpr (mulCancel pos (e'.symm.trans (Nat.mul_one n).symm)))
  · intro h
    refine ⟨lower n h,?_⟩
    rintro d ⟨k,e⟩
    cases h.isUnit_or_isUnit (a := d) (b := k) e with
    | inl u => exact .inl ((unitIff d).mp u)
    | inr u =>
      have one := (unitIff k).mp u
      exact .inr ((Nat.mul_one d).symm.trans ((congrArg (d * ·) one.symm).trans e.symm))

theorem mapIff {A B C D : Prop} (x : A ↔ C) (y : B ↔ D) : (A ↔ B) ↔ (C ↔ D) :=
  ⟨fun h => x.symm.trans (h.trans y), fun h => x.trans (h.trans y.symm)⟩

end Peanlib.MathlibView

namespace Peanlib.FactorizationView
open Peanlib.Compare Peanlib.ValuationView

def primeDecision (p : Nat) : Decidable (Peanlib.MathlibView.prime p) :=
  @decidable_of_iff' _ _ ((Peanlib.MathlibView.primeIff p).symm.trans (primeBoundIff p)) (boundDecision p)

def scalarFactor (n p : Nat) : Nat := @ite Nat (Peanlib.MathlibView.prime p) (primeDecision p) (Peanlib.ValuationView.padicValNat p n) 0

theorem scalarFactorEq (n p : Nat) : scalarFactor n p = Peanlib.ValuationView.scalarFactor n p := by
  cases Peanlib.ValuationView.primeDecision p with
  | isTrue h =>
    unfold scalarFactor Peanlib.ValuationView.scalarFactor
    rw [if_pos ((Peanlib.MathlibView.primeIff p).mp h), if_pos h]
  | isFalse h =>
    unfold scalarFactor Peanlib.ValuationView.scalarFactor
    rw [if_neg (fun hp => h ((Peanlib.MathlibView.primeIff p).mpr hp)), if_neg h]

def rawScalar (n p : Nat) : Nat := Nat.factorization n p

end Peanlib.FactorizationView

namespace Peanlib.ScopeListSum

abbrev primeCard (n : Nat) := (cleanPrimeFactorsList n).length

theorem factorCardTwoPositive (law : RecQuotLaw) (n : Nat) : 0<primeCard (n+2) := by
  have eq := congrArg List.length (factorRecStepFromPA law n)
  exact Eq.mpr (congrArg (Nat.lt 0) eq) (Nat.zero_lt_succ _)

theorem factorCardZeroIff (z : NLt 1 0→False) (o : NLt 1 1→False) (q : RecQuotLaw)
    (n : Nat) : primeCard n=0 ↔ n=0 ∨ n=1 := by
  constructor
  · intro h
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      cases n with
      | zero => exact Or.inr rfl
      | succ n => exact False.elim (Nat.ne_of_gt (factorCardTwoPositive q n) h)
  · intro h
    cases h with
    | inl e => subst n; exact congrArg List.length (factorBaseFromPA 0 z)
    | inr e => subst n; exact congrArg List.length (factorBaseFromPA 1 o)

theorem factorCardPosIff (z : NLt 1 0→False) (o : NLt 1 1→False) (q : RecQuotLaw)
    (n : Nat) : 0<primeCard n ↔ 1<n := by
  cases n with
  | zero =>
    refine ⟨fun h=>?_,fun h=>False.elim (Nat.not_lt_zero _ h)⟩
    exact False.elim (Nat.ne_of_gt h (congrArg List.length (factorBaseFromPA 0 z)))
  | succ n =>
    cases n with
    | zero =>
      refine ⟨fun h=>?_,fun h=>False.elim (Nat.lt_irrefl _ h)⟩
      exact False.elim (Nat.ne_of_gt h (congrArg List.length (factorBaseFromPA 1 o)))
    | succ n => exact ⟨fun _=>Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)),fun _=>factorCardTwoPositive q n⟩

theorem factorCardPrimeOne (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (p : Nat) (hp : factorPrime p) : primeCard p=1 := by
  have eq := (congrArg cleanPrimeFactorsList (Nat.one_mul p)).symm.trans
    (factorPowValue app product base evenLaw advance terminal leastPrime occurs cancel p hp 1)
  exact congrArg List.length eq

theorem factorPrimeOfCardOne (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (z : NLt 1 0→False) (n : Nat) (h : primeCard n=1) : factorPrime n := by
  have n0 : n≠0 := by
    intro e; subst n
    exact Nat.noConfusion ((congrArg List.length (factorBaseFromPA 0 z)).symm.trans h)
  cases eq : cleanPrimeFactorsList n with
  | nil => exact False.elim (Nat.noConfusion ((congrArg List.length eq).symm.trans h))
  | cons a l =>
    cases l with
    | nil =>
      have e := ((cleanFactorsProductValue app product n n0).symm.trans (congrArg prodNat eq)).trans (Nat.mul_one a)
      have mem := Eq.mpr (congrArg (fun r=>a∈r) eq) (List.Mem.head [])
      exact Eq.mpr (congrArg factorPrime e) (factorPrimeAtMember base evenLaw advance terminal leastPrime mem)
    | cons b l =>
      have bad := (congrArg List.length eq).symm.trans h
      exact False.elim (Nat.noConfusion (Nat.succ.inj bad))

theorem factorLengthAppend (l r : List Nat) : (l++r).length=l.length+r.length := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem factorCardMul (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (a b : Nat) (ha : a≠0) (hb : b≠0) :
    primeCard (a*b)=primeCard a+primeCard b :=
  (permLenValue (factorPermMulValue app product base evenLaw advance terminal leastPrime occurs cancel a b ha hb)).trans
    (factorLengthAppend (cleanPrimeFactorsList a) (cleanPrimeFactorsList b))

theorem factorCardPow (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (z : NLt 1 0→False) (o : NLt 1 1→False)
    (m k : Nat) : primeCard (Nat.pow m k)=k*primeCard m := by
  by_cases hm : m=0
  · subst m
    have z0 : primeCard 0=0 := congrArg List.length (factorBaseFromPA 0 z)
    have z1 : primeCard 1=0 := congrArg List.length (factorBaseFromPA 1 o)
    cases k with
    | zero => exact z1.trans (Nat.zero_mul _).symm
    | succ k =>
      change primeCard (Nat.pow 0 k*0)=(k+1)*primeCard 0
      exact ((congrArg primeCard (Nat.mul_zero _)).trans z0).trans (((congrArg ((k+1)*·) z0).trans (Nat.mul_zero _)).symm)
  · induction k with
    | zero => exact (congrArg List.length (factorBaseFromPA 1 o)).trans (Nat.zero_mul _).symm
    | succ k ih =>
      have pos : Nat.pow m k≠0 := Nat.ne_of_gt (Nat.pow_pos (Nat.zero_lt_of_ne_zero hm))
      exact (factorCardMul app product base evenLaw advance terminal leastPrime occurs cancel (Nat.pow m k) m pos hm).trans
        ((congrArg (·+primeCard m) ih).trans (Nat.succ_mul k (primeCard m)).symm)

end Peanlib.ScopeListSum


namespace Peanlib.ScopeListSum

abbrev MinNextOrderLaw := ∀ n q m p : Nat, LeastFactorPA n m → LeastFactorPA q p → QGraphPA n m q → NLe m p
abbrev LeastPrimeLaw := ∀ n p : Nat, LeastFactorPA n p → PrimePA p
abbrev FactorAdjStep (a b n : Nat) := ∀ i x y, NLt (i+1) n → Cell a b i x → Cell a b (i+1) y → NLe x y
abbrev FactorSortedLaw := ∀ a b n i j x y : Nat, NLt i j → NLt j n → Cell a b i x → Cell a b j y →
    FactorAdjStep a b n → NLe x y

theorem factorAdjacentValue (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (next : MinNextOrderLaw) (n a b : Nat)
    (tf : Table a b (cleanPrimeFactorsList n).length (readNat (cleanPrimeFactorsList n))) :
    FactorAdjStep a b (cleanPrimeFactorsList n).length := by
  intro i x y hi hx hy
  have il := (nLtIff _ _).mp hi
  have iprev := Nat.lt_trans (Nat.lt_succ_self i) il
  have ex := (cellUnique hx (tf i ((nLtIff _ _).mpr iprev))).trans (factorDigit n i iprev)
  have ey := (cellUnique hy (tf (i+1) hi)).trans (factorDigit n (i+1) il)
  have p := next (factorScan n i) (factorScan n (i+1)) _ _
    (minFacLeastValue base evenLaw advance terminal (factorScan n i) (factorScanLive n i iprev))
    (minFacLeastValue base evenLaw advance terminal (factorScan n (i+1)) (factorScanLive n (i+1) il))
    (quotGraphPA (factorScan n i) (cleanMinFac (factorScan n i)))
  exact Eq.mpr (congrArg₂ NLe ex ey) p

theorem factorReadOrder (app : AppendLaw) (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (next : MinNextOrderLaw) (sorted : FactorSortedLaw) (n i j : Nat)
    (hij : i<j) (hj : j<(cleanPrimeFactorsList n).length) :
    readNat (cleanPrimeFactorsList n) i≤readNat (cleanPrimeFactorsList n) j := by
  apply Decidable.byContradiction
  intro bad
  let l := cleanPrimeFactorsList n
  let f := readNat l
  apply tableExists app f l.length
  intro a no
  apply no
  intro b tf
  exact bad ((nLeIff _ _).mp (sorted a b l.length i j _ _ ((nLtIff _ _).mpr hij) ((nLtIff _ _).mpr hj)
    (tf i ((nLtIff _ _).mpr (Nat.lt_trans hij hj))) (tf j ((nLtIff _ _).mpr hj)) (factorAdjacentValue base evenLaw advance terminal next n a b tf)))

theorem chainFromRead (l : List Nat)
    (h : ∀ i, i+1<l.length → readNat l i≤readNat l (i+1)) : l.IsChain (·≤·) := by
  induction l with
  | nil => exact List.IsChain.nil
  | cons a l ih =>
    cases l with
    | nil => exact List.IsChain.singleton _
    | cons b l =>
      exact List.IsChain.cons_cons (h 0 (Nat.succ_lt_succ (Nat.zero_lt_succ _)))
        (ih (fun i hi=>h (i+1) (Nat.succ_lt_succ hi)))

theorem readNatGetClean (l : List Nat) (i : Fin l.length) : readNat l i.val=l.get i := by
  induction l with
  | nil => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih =>
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => rfl
    | succ i => exact ih ⟨i,Nat.lt_of_succ_lt_succ hi⟩

theorem factorChainValue (app : AppendLaw) (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (next : MinNextOrderLaw) (sorted : FactorSortedLaw) (n : Nat) :
    (cleanPrimeFactorsList n).IsChain (·≤·) :=
  chainFromRead _ (fun i hi=>factorReadOrder app base evenLaw advance terminal next sorted n i (i+1) (Nat.lt_succ_self _) hi)

theorem factorChainTwoValue (app : AppendLaw) (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (next : MinNextOrderLaw) (sorted : FactorSortedLaw) (n : Nat) :
    (2::cleanPrimeFactorsList n).IsChain (·≤·) := by
  apply chainFromRead
  intro i hi
  cases i with
  | zero =>
    have live : 0<(cleanPrimeFactorsList n).length := Nat.lt_of_succ_lt_succ hi
    exact Eq.mpr (congrArg (Nat.le 2) (factorDigit n 0 live)) (cleanMinFacLower _ (factorScanLive n 0 live))
  | succ i =>
    exact factorReadOrder app base evenLaw advance terminal next sorted n i (i+1) (Nat.lt_succ_self _) (Nat.lt_of_succ_lt_succ hi)

theorem factorChainConsValue (app : AppendLaw) (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (next : MinNextOrderLaw) (sorted : FactorSortedLaw) (leastPrime : LeastPrimeLaw)
    (n a : Nat) (h : ∀ p, factorPrime p → p∣n → a≤p) :
    (a::cleanPrimeFactorsList n).IsChain (·≤·) := by
  apply chainFromRead
  intro i hi
  cases i with
  | zero =>
    have live : 0<(cleanPrimeFactorsList n).length := Nat.lt_of_succ_lt_succ hi
    have least := minFacLeastValue base evenLaw advance terminal n (factorScanLive n 0 live)
    have pm := primePAValue _ (leastPrime n _ least)
    exact Eq.mpr (congrArg (Nat.le a) (factorDigit n 0 live)) (h (cleanMinFac n) pm (cleanMinFacDvd n))
  | succ i =>
    exact factorReadOrder app base evenLaw advance terminal next sorted n i (i+1) (Nat.lt_succ_self _) (Nat.lt_of_succ_lt_succ hi)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

def listOrdered : List Nat → Prop
  | [] => True
  | a::l => (∀ x∈l,a≤x) ∧ listOrdered l

theorem orderedFromRead (l : List Nat)
    (h : ∀ i j, i<j → j<l.length → readNat l i≤readNat l j) : listOrdered l := by
  induction l with
  | nil => exact True.intro
  | cons a l ih =>
    constructor
    · intro x hx
      obtain ⟨i,hi,e⟩ := indexOfMem hx
      exact Eq.mp (congrArg (Nat.le a) e) (h 0 (i+1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hi))
    · exact ih (fun i j hij hj=>h (i+1) (j+1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj))

theorem factorOrdered (app : AppendLaw) (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw)
    (terminal : MinTerminalLaw) (next : MinNextOrderLaw) (sorted : FactorSortedLaw) (n : Nat) :
    listOrdered (cleanPrimeFactorsList n) :=
  orderedFromRead _ (fun i j hij hj=>factorReadOrder app base evenLaw advance terminal next sorted n i j hij hj)

theorem orderedHead {a x : Nat} {l : List Nat} (h : listOrdered (a::l)) (hm : x∈a::l) : a≤x := by
  cases hm with
  | head => exact Nat.le_refl _
  | tail _ hm => exact h.1 x hm

theorem nilSublistValue (r : List Nat) : List.Sublist ([] : List Nat) r := by
  induction r with
  | nil => exact List.Sublist.slnil
  | cons x r ih => exact List.Sublist.cons x ih

def cleanSublistDec : (r l : List Nat) → Decidable (List.Sublist l r)
  | [],[] => isTrue List.Sublist.slnil
  | [],_::_ => isFalse (fun h=>nomatch h)
  | b::r,[] => isTrue (nilSublistValue (b::r))
  | b::r,a::l =>
    match cleanSublistDec r (a::l) with
    | isTrue h => isTrue (List.Sublist.cons b h)
    | isFalse nh =>
      match Nat.decEq a b with
      | isFalse ne => isFalse (fun h=>by
        cases h with
        | cons _ hs => exact nh hs
        | cons_cons _ hs => exact ne rfl)
      | isTrue e =>
        match cleanSublistDec r l with
        | isTrue h => isTrue (Eq.mpr (congrArg (fun t=>List.Sublist (t::l) (b::r)) e) (List.Sublist.cons_cons b h))
        | isFalse nh2 => isFalse (fun h=>by
          cases h with
          | cons _ hs => exact nh hs
          | cons_cons _ hs => exact nh2 hs)

theorem permCountAppend (x : Nat) (l r : List Nat) : permCount x (l++r)=permCount x l+permCount x r := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih =>
    change (if x=a then permCount x (l++r)+1 else permCount x (l++r))=
      (if x=a then permCount x l+1 else permCount x l)+permCount x r
    by_cases e : x=a
    · rw [if_pos e,if_pos e]
      exact (congrArg (·+1) ih).trans ((Nat.add_assoc _ _ _).trans ((congrArg (permCount x l+·) (Nat.add_comm _ _)).trans (Nat.add_assoc _ _ _).symm))
    · rw [if_neg e,if_neg e]; exact ih

theorem orderedSublistOfCounts (r l : List Nat) (hr : listOrdered r) (hl : listOrdered l)
    (le : ∀ p,permCount p l≤permCount p r) : List.Sublist l r := by
  induction r generalizing l with
  | nil =>
    cases l with
    | nil => exact List.Sublist.slnil
    | cons a l =>
      exact False.elim (Nat.not_lt_of_ge (le a) (permCountPos (List.Mem.head l)))
  | cons b r ih =>
    cases l with
    | nil => exact nilSublistValue _
    | cons a l =>
      by_cases e : a=b
      · subst b
        have tail : ∀ p,permCount p l≤permCount p r := by
          intro p
          have h := le p
          change (if p=a then permCount p l+1 else permCount p l)≤(if p=a then permCount p r+1 else permCount p r) at h
          by_cases ep : p=a
          · rw [if_pos ep,if_pos ep] at h
            exact Nat.le_of_succ_le_succ h
          · rw [if_neg ep,if_neg ep] at h; exact h
        exact List.Sublist.cons_cons a (ih l hr.2 hl.2 tail)
      · cases Nat.lt_or_gt_of_ne e with
        | inl ab =>
          have none : a∉b::r := fun h=>Nat.not_le_of_gt ab (orderedHead hr h)
          exact False.elim (Nat.not_lt_of_ge (Eq.mp (congrArg (Nat.le (permCount a (a::l))) (permCountZero a _ none)) (le a)) (permCountPos (List.Mem.head l)))
        | inr ba =>
          have none : b∉a::l := fun h=>Nat.not_le_of_gt ba (orderedHead hl h)
          have tail : ∀ p,permCount p (a::l)≤permCount p r := by
            intro p
            by_cases ep : p=b
            · subst p
              exact Eq.mpr (congrArg (fun z=>z≤permCount b r) (permCountZero b _ none)) (Nat.zero_le _)
            · have h := le p
              change permCount p (a::l)≤(if p=b then permCount p r+1 else permCount p r) at h
              rw [if_neg ep] at h; exact h
          exact List.Sublist.cons b (ih (a::l) hr.2 hl tail)

theorem factorSublistMul (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (next : MinNextOrderLaw) (sorted : FactorSortedLaw)
    (n k : Nat) (hk : k≠0) : List.Sublist (cleanPrimeFactorsList n) (cleanPrimeFactorsList (n*k)) := by
  by_cases hn : n=0
  · have nil : cleanPrimeFactorsList n=[] := Eq.mp (congrArg (fun t=>cleanPrimeFactorsList t=[]) hn.symm) cleanFactorsZero
    exact Eq.mpr (congrArg (fun l=>List.Sublist l (cleanPrimeFactorsList (n*k))) nil) (nilSublistValue _)
  · apply orderedSublistOfCounts
    · exact factorOrdered app base evenLaw advance terminal next sorted (n*k)
    · exact factorOrdered app base evenLaw advance terminal next sorted n
    · intro p
      have eq := (permCountPerm (factorPermMulValue app product base evenLaw advance terminal leastPrime occurs cancel n k hn hk) p).trans
        (permCountAppend p (cleanPrimeFactorsList n) (cleanPrimeFactorsList k))
      exact Eq.mpr (congrArg (Nat.le (permCount p (cleanPrimeFactorsList n))) eq) (Nat.le_add_right _ _)

end Peanlib.ScopeListSum


namespace Peanlib.ScopeListSum

theorem sublistProductDvd {l r : List Nat} (h : List.Sublist l r) : prodNat l ∣ prodNat r := by
  induction h with
  | slnil => exact ⟨1,rfl⟩
  | cons a h ih =>
    obtain ⟨q,e⟩ := ih
    exact ⟨a*q, (congrArg (a*·) e).trans ((mulAssoc a _ q).symm.trans
      ((congrArg (·*q) (Nat.mul_comm a _)).trans (mulAssoc _ a q)))⟩
  | cons_cons a h ih =>
    obtain ⟨q,e⟩ := ih
    exact ⟨q,(congrArg (a*·) e).trans (mulAssoc a _ q).symm⟩

theorem subpermProductDvd {l r : List Nat} (h : List.Subperm l r) : prodNat l ∣ prodNat r := by
  obtain ⟨s,hperm,hsub⟩ := h
  exact Eq.mp (congrArg (fun x=>x∣prodNat r) (prodPermValue hperm)) (sublistProductDvd hsub)

end Peanlib.ScopeListSum


namespace Peanlib.ScopeListSum

abbrev cleanSquarefree := @Squarefree Nat factorMonoid

theorem replicateCountSublist (p : Nat) (l : List Nat) (n : Nat) (h : n≤permCount p l) :
    List.Sublist (List.replicate n p) l := by
  induction l generalizing n with
  | nil =>
    have e := Nat.eq_zero_of_le_zero h
    cases e; exact List.Sublist.slnil
  | cons a l ih =>
    cases n with
    | zero => exact nilSublistValue _
    | succ n =>
      by_cases e : p=a
      · subst a
        change n+1≤(if p=p then permCount p l+1 else permCount p l) at h
        rw [if_pos rfl] at h
        exact List.Sublist.cons_cons p (ih n (Nat.le_of_succ_le_succ h))
      · change n+1≤(if p=a then permCount p l+1 else permCount p l) at h
        rw [if_neg e] at h
        exact List.Sublist.cons a (ih (n+1) h)

theorem sublistCountLe {l r : List Nat} (h : List.Sublist l r) (p : Nat) : permCount p l≤permCount p r := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a h ih =>
    change permCount p _≤(if p=a then permCount p _+1 else permCount p _)
    by_cases e : p=a
    · rw [if_pos e]; exact Nat.le_trans ih (Nat.le_succ _)
    · rw [if_neg e]; exact ih
  | cons_cons a h ih =>
    change (if p=a then permCount p _+1 else permCount p _)≤(if p=a then permCount p _+1 else permCount p _)
    by_cases e : p=a
    · rw [if_pos e,if_pos e]; exact Nat.succ_le_succ ih
    · rw [if_neg e,if_neg e]; exact ih

theorem replicateCountSelf (p n : Nat) : permCount p (List.replicate n p)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (if p=p then permCount p (List.replicate n p)+1 else permCount p (List.replicate n p))=n+1
    rw [if_pos rfl]
    exact congrArg Nat.succ ih

theorem cleanNodupCounts (l : List Nat) (h : l.Nodup) (p : Nat) : permCount p l≤1 := by
  induction h with
  | nil => exact Nat.zero_le _
  | @cons a l all rest ih =>
    change (if p=a then permCount p l+1 else permCount p l)≤1
    by_cases e : p=a
    · subst p
      rw [if_pos rfl,permCountZero a l (fun hm=>all a hm rfl)]
    · rw [if_neg e]; exact ih

theorem cleanNodupFromCounts (l : List Nat) (h : ∀ p,permCount p l≤1) : l.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    apply List.Pairwise.cons
    · intro x hm e
      subst x
      have hp := h a
      change (if a=a then permCount a l+1 else permCount a l)≤1 at hp
      rw [if_pos rfl] at hp
      exact Nat.not_le_of_gt (Nat.succ_lt_succ (permCountPos hm)) hp
    · apply ih
      intro p
      have hp := h p
      change (if p=a then permCount p l+1 else permCount p l)≤1 at hp
      by_cases e : p=a
      · rw [if_pos e] at hp; exact Nat.le_trans (Nat.le_succ _) hp
      · rw [if_neg e] at hp; exact hp

theorem squareOfDvd (p x n : Nat) (h : p∣x) (hx : x*x∣n) : p*p∣n := by
  obtain ⟨q,e⟩ := h
  obtain ⟨r,er⟩ := hx
  have reorder : (p*q)*(p*q)=(p*p)*(q*q) := by
    calc
      (p*q)*(p*q) = p*(q*(p*q)) := mulAssoc _ _ _
      _ = p*(p*(q*q)) := congrArg (p*·) ((mulAssoc _ _ _).symm.trans ((congrArg (·*q) (Nat.mul_comm q p)).trans (mulAssoc p q q)))
      _ = (p*p)*(q*q) := (mulAssoc _ _ _).symm
  exact ⟨q*q*r,er.trans ((congrArg (·*r) ((congrArg₂ Nat.mul e e).trans reorder)).trans (mulAssoc _ _ _))⟩

theorem factorSquarefreeCount (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (n p : Nat) (hn : n≠0) (h : cleanSquarefree n) : permCount p (cleanPrimeFactorsList n)≤1 := by
  apply Nat.le_of_not_gt
  intro cnt
  have sub := replicateCountSublist p (cleanPrimeFactorsList n) 2 cnt
  have hm : p∈cleanPrimeFactorsList n := by
    let : Decidable (p∈cleanPrimeFactorsList n) := factorsMemDec p _
    apply Decidable.byContradiction
    intro no
    exact Nat.not_lt_of_ge (Nat.le_of_eq (permCountZero p _ no)) (Nat.lt_trans (Nat.zero_lt_succ _) cnt)
  have pp := factorPrimeAtMember base evenLaw advance terminal leastPrime hm
  have d := sublistProductDvd sub
  have e : prodNat (List.replicate 2 p)=p*p := (prodReplicateClean 2 p).trans (congrArg (·*p) (Nat.one_mul p))
  have d' : p*p∣n := Eq.mp (congrArg₂ (fun x y : Nat=>x∣y) e (cleanFactorsProductValue app product n hn)) d
  exact pp.not_isUnit (h p d')

theorem cleanSquarefreeNonzero {n : Nat} (h : cleanSquarefree n) : n≠0 := by
  intro e; cases e
  have unit := h 0 ⟨0,rfl⟩
  exact Nat.noConfusion ((factorUnitOne 0).mp unit)

theorem factorSquarefreeFromNodupUnit (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (next : MinNextOrderLaw) (sorted : FactorSortedLaw)
    (n x : Nat) (hn : n≠0) (h : (cleanPrimeFactorsList n).Nodup) (dx : x*x∣n) : x=1 := by
  apply Decidable.byContradiction
  intro ne
  have x0 : x≠0 := by
    intro e
    cases e
    obtain ⟨q,hq⟩ := dx
    exact hn (hq.trans (Nat.zero_mul q))
  have xLive : 1<x := by
    cases x with
    | zero => exact False.elim (x0 rfl)
    | succ x =>
      cases x with
      | zero => exact False.elim (ne rfl)
      | succ x => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  let p := cleanMinFac x
  have pp : factorPrime p := primePAValue p (leastPrime x p (minFacLeastValue base evenLaw advance terminal x xLive))
  have pdiv : p*p∣n := squareOfDvd p x n (cleanMinFacDvd x) dx
  have dpow : Nat.pow p 2∣n := Eq.mpr (congrArg (fun t=>t∣n) (congrArg (·*p) (Nat.one_mul p))) pdiv
  obtain ⟨q,e⟩ := dpow
  have hq : q≠0 := by
    intro hq
    exact hn (e.trans ((congrArg (Nat.pow p 2*·) hq).trans (Nat.mul_zero _)))
  have sub := factorSublistMul app product base evenLaw advance terminal leastPrime occurs cancel next sorted (Nat.pow p 2) q hq
  have ep := factorPowValue app product base evenLaw advance terminal leastPrime occurs cancel p pp 2
  have hs := Eq.mp (congrArg (fun l=>List.Sublist l (cleanPrimeFactorsList n)) ep)
    (Eq.mpr (congrArg (fun v=>List.Sublist (cleanPrimeFactorsList (Nat.pow p 2)) (cleanPrimeFactorsList v)) e) sub)
  have low := Eq.mp (congrArg (fun t=>t≤permCount p (cleanPrimeFactorsList n)) (replicateCountSelf p 2)) (sublistCountLe hs p)
  exact Nat.not_le_of_gt (show 1<2 from Nat.le_refl _) (Nat.le_trans low (cleanNodupCounts _ h p))

end Peanlib.ScopeListSum


namespace Peanlib.ScopeListSum

theorem appendMemLeft {p : Nat} {l : List Nat} (r : List Nat) (h : p∈l) : p∈l++r := by
  induction h with
  | head l => exact List.Mem.head _
  | tail a h ih => exact List.Mem.tail a ih

theorem appendMemRight {p : Nat} {r : List Nat} (l : List Nat) (h : p∈r) : p∈l++r := by
  induction l with
  | nil => exact h
  | cons a l ih => exact List.Mem.tail a ih

theorem factorMemNonzero {p n : Nat} (h:p∈cleanPrimeFactorsList n) : n≠0 := by
  intro e
  cases e
  have hz : p∈([] : List Nat) := Eq.mp (congrArg (fun l=>p∈l) cleanFactorsZero) h
  cases hz

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev CoprimeGraphFactor (a b : Nat) := ∀ d, DvdGraphPA d a → DvdGraphPA d b → d=1
abbrev FactorCoprimeLaw := ∀ a b d : Nat, CoprimeGraphFactor a b → DvdGraphPA d a → DvdGraphPA d b → d=1

theorem factorCommonOne (law : FactorCoprimeLaw) (a b d : Nat) (h : Nat.Coprime a b) (ha : d∣a) (hb : d∣b) : d=1 :=
  law a b d ((Peanlib.Compare.nCoprimeIff a b).mpr h) (dvdGraphPA ha) (dvdGraphPA hb)

theorem factorPermCoprimeValue (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (law : FactorCoprimeLaw)
    (a b : Nat) (h : Nat.Coprime a b) : (cleanPrimeFactorsList (a*b)).Perm (cleanPrimeFactorsList a++cleanPrimeFactorsList b) := by
  by_cases ha : a=0
  · subst a
    have e : b=1 := factorCommonOne law 0 b b h ⟨0,(Nat.mul_zero _).symm⟩ ⟨1,(Nat.mul_one _).symm⟩
    subst b
    have left : cleanPrimeFactorsList (0*1)=[] := cleanFactorsZero
    have right : cleanPrimeFactorsList 0++cleanPrimeFactorsList 1=[] := congrArg₂ List.append cleanFactorsZero cleanFactorsOne
    exact Eq.mpr (congrArg₂ List.Perm left right) List.Perm.nil
  · by_cases hb : b=0
    · subst b
      have e : a=1 := factorCommonOne law a 0 a h ⟨1,(Nat.mul_one _).symm⟩ ⟨0,(Nat.mul_zero _).symm⟩
      subst a
      have left : cleanPrimeFactorsList (1*0)=[] := cleanFactorsZero
      have right : cleanPrimeFactorsList 1++cleanPrimeFactorsList 0=[] := congrArg₂ List.append cleanFactorsOne cleanFactorsZero
      exact Eq.mpr (congrArg₂ List.Perm left right) List.Perm.nil
    · exact factorPermMulValue app product base evenLaw advance terminal leastPrime occurs cancel a b ha hb

theorem factorDisjointValue (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw)
    (leastPrime : DvdLeastPrimeLaw) (law : FactorCoprimeLaw) (a b : Nat) (h : Nat.Coprime a b) :
    List.Disjoint (cleanPrimeFactorsList a) (cleanPrimeFactorsList b) := by
  intro p ha hb
  have pp := factorPrimeAtMember base evenLaw advance terminal leastPrime ha
  have e := factorCommonOne law a b p h (factorMemberDvdValue app product member ha) (factorMemberDvdValue app product member hb)
  exact pp.not_isUnit ((factorUnitOne p).mpr e)

theorem factorContainsTrue (p : Nat) (l : List Nat) : l.contains p=true ↔ p∈l := by
  induction l with
  | nil => exact ⟨fun e=>Bool.noConfusion e,fun h=>nomatch h⟩
  | cons a l ih =>
    change ((match p==a with | true=>true | false=>l.contains p)=true) ↔ p∈a::l
    by_cases e : p=a
    · rw [show (p==a)=true from decide_eq_true e]
      subst p
      exact ⟨fun _=>List.Mem.head _,fun _=>rfl⟩
    · rw [show (p==a)=false from decide_eq_false e]
      constructor
      · intro h; exact List.Mem.tail a (ih.mp h)
      · intro h
        cases h with
        | head => exact False.elim (e rfl)
        | tail _ h => exact ih.mpr h

theorem factorInsertMem (p a : Nat) (l : List Nat) : p∈l.insert a ↔ p=a ∨ p∈l := by
  unfold List.insert
  by_cases hl : l.contains a=true
  · rw [if_pos hl]
    constructor
    · intro h; exact Or.inr h
    · intro h
      cases h with
      | inl e => exact Eq.mpr (congrArg (fun x=>x∈l) e) ((factorContainsTrue a l).mp hl)
      | inr hm => exact hm
  · rw [if_neg hl]
    constructor
    · intro h
      cases h with
      | head => exact Or.inl rfl
      | tail _ hm => exact Or.inr hm
    · intro h
      cases h with
      | inl e => exact Eq.mpr (congrArg (fun x=>x∈a::l) e) (List.Mem.head _)
      | inr hm => exact List.Mem.tail a hm

theorem factorUnionMem (p : Nat) (l r : List Nat) : p∈List.union l r ↔ p∈l ∨ p∈r := by
  induction l with
  | nil =>
    exact ⟨fun h=>Or.inr h,fun h=>h.elim (fun hm=>nomatch hm) id⟩
  | cons a l ih =>
    change (p∈(List.union l r).insert a) ↔ p∈a::l ∨ p∈r
    constructor
    · intro h
      cases (factorInsertMem p a (List.union l r)).mp h with
      | inl e => exact Or.inl (Eq.mpr (congrArg (fun x=>x∈a::l) e) (List.Mem.head _))
      | inr h =>
        cases ih.mp h with
        | inl hm => exact Or.inl (List.Mem.tail a hm)
        | inr hm => exact Or.inr hm
    · intro h
      apply (factorInsertMem p a (List.union l r)).mpr
      cases h with
      | inl hm =>
        cases hm with
        | head => exact Or.inl rfl
        | tail _ hm => exact Or.inr (ih.mpr (Or.inl hm))
      | inr hm => exact Or.inr (ih.mpr (Or.inr hm))

end Peanlib.ScopeListSum


namespace Peanlib.ScopeListSum

abbrev primeDistinctCard (n : Nat) := (cleanPrimeFactorsList n).dedup.length

theorem factorDedupStep (a : Nat) (l : List Nat) :
    (a::l).dedup=(if ∀ y∈l.dedup,a≠y then a::l.dedup else l.dedup) := rfl

theorem factorDedupMem (p : Nat) (l : List Nat) : p∈l.dedup ↔ p∈l := by
  induction l with
  | nil => exact Iff.rfl
  | cons a l ih =>
    rw [factorDedupStep]
    by_cases h : ∀ y∈l.dedup,a≠y
    · rw [if_pos h]
      constructor
      · intro hm
        cases hm with
        | head => exact List.Mem.head _
        | tail _ ht => exact List.Mem.tail a (ih.mp ht)
      · intro hm
        cases hm with
        | head => exact List.Mem.head _
        | tail _ ht => exact List.Mem.tail a (ih.mpr ht)
    · rw [if_neg h]
      have ha : a∈l.dedup := by
        let : Decidable (a∈l.dedup) := factorsMemDec a _
        apply Decidable.byContradiction
        intro nh
        exact h (fun y hy e=>nh (Eq.mpr (congrArg (fun t=>t∈l.dedup) e) hy))
      constructor
      · intro hm; exact List.Mem.tail a (ih.mp hm)
      · intro hm
        cases hm with
        | head => exact ha
        | tail _ ht => exact ih.mpr ht

theorem factorDedupNodup (l : List Nat) : l.dedup.Nodup := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    rw [factorDedupStep]
    by_cases h : ∀ y∈l.dedup,a≠y
    · rw [if_pos h]; exact List.Pairwise.cons h ih
    · rw [if_neg h]; exact ih

theorem factorDedupSublist (l : List Nat) : List.Sublist l.dedup l := by
  induction l with
  | nil => exact List.Sublist.slnil
  | cons a l ih =>
    rw [factorDedupStep]
    by_cases h : ∀ y∈l.dedup,a≠y
    · rw [if_pos h]; exact List.Sublist.cons_cons a ih
    · rw [if_neg h]; exact List.Sublist.cons a ih

theorem factorDedupEqNodup {l : List Nat} (h : l.Nodup) : l.dedup=l := by
  induction h with
  | nil => rfl
  | @cons a l all h ih =>
    rw [factorDedupStep,ih]
    exact if_pos all

theorem factorSublistLengthLe {l r : List Nat} (h : List.Sublist l r) : l.length≤r.length := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons a h ih => exact Nat.le_trans ih (Nat.le_succ _)
  | cons_cons a h ih => exact Nat.succ_le_succ ih

theorem factorSublistEqLength {l r : List Nat} (h : List.Sublist l r) (e : l.length=r.length) : l=r := by
  induction h with
  | slnil => rfl
  | cons a h ih =>
    exact False.elim (Nat.not_le_of_gt (Eq.mpr (congrArg (fun t=>_ < t) e) (Nat.lt_succ_self _)) (factorSublistLengthLe h))
  | cons_cons a h ih => exact congrArg (List.cons a) (ih (Nat.succ.inj e))

theorem factorDedupLenNodup {l : List Nat} (h : l.dedup.length=l.length) : l.Nodup :=
  Eq.mp (congrArg List.Nodup (factorSublistEqLength (factorDedupSublist l) h)) (factorDedupNodup l)

theorem factorDedupLenZero (l : List Nat) : l.dedup.length=0 ↔ l.length=0 := by
  cases l with
  | nil => exact Iff.rfl
  | cons a l =>
    constructor
    · intro h
      obtain ⟨i,hi,e⟩ := indexOfMem ((factorDedupMem a (a::l)).mpr (List.Mem.head _))
      exact False.elim (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi) h)
    · intro h; exact False.elim (Nat.noConfusion h)

theorem factorDistinctZeroIff (z : NLt 1 0→False) (o : NLt 1 1→False) (q : RecQuotLaw)
    (n : Nat) : primeDistinctCard n=0 ↔ n≤1 := by
  constructor
  · intro h
    cases (factorCardZeroIff z o q n).mp ((factorDedupLenZero _).mp h) with
    | inl e => exact Eq.mpr (congrArg (fun t=>t≤1) e) (Nat.zero_le _)
    | inr e => exact Eq.mpr (congrArg (fun t=>t≤1) e) (Nat.le_refl _)
  · intro h
    apply (factorDedupLenZero _).mpr
    apply (factorCardZeroIff z o q n).mpr
    cases n with
    | zero => exact Or.inl rfl
    | succ n =>
      cases n with
      | zero => exact Or.inr rfl
      | succ n => exact False.elim (Nat.not_le_of_gt (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))) h)

theorem factorDistinctPosIff (z : NLt 1 0→False) (o : NLt 1 1→False) (q : RecQuotLaw)
    (n : Nat) : 0<primeDistinctCard n ↔ 1<n := by
  constructor
  · intro h
    apply Nat.lt_of_not_ge
    intro contra
    exact Nat.ne_of_gt h ((factorDistinctZeroIff z o q n).mpr contra)
  · intro h
    apply Nat.lt_of_not_ge
    intro contra
    exact Nat.not_le_of_gt h ((factorDistinctZeroIff z o q n).mp (Nat.eq_zero_of_le_zero contra))

theorem factorDedupReplicate (p k : Nat) (hk : k≠0) : (List.replicate k p).dedup=[p] := by
  induction k with
  | zero => exact False.elim (hk rfl)
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k =>
      change (p::List.replicate (k+1) p).dedup=[p]
      rw [factorDedupStep,ih (fun e=>Nat.noConfusion e)]
      exact if_neg (fun h=>h p (List.Mem.head []) rfl)

theorem factorDistinctPrimePow (app : AppendLaw) (product : FactorProductLaw) (base : MinBaseLaw)
    (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw) (p k : Nat) (hp : factorPrime p) (hk : k≠0) :
    primeDistinctCard (Nat.pow p k)=1 :=
  (congrArg (fun l : List Nat=>l.dedup.length) (factorPowValue app product base evenLaw advance terminal leastPrime occurs cancel p hp k)).trans
    (congrArg List.length (factorDedupReplicate p k hk))

theorem factorDedupCountOne (p : Nat) (l : List Nat) (hm : p∈l) : permCount p l.dedup=1 :=
  Nat.le_antisymm (cleanNodupCounts _ (factorDedupNodup l) p) (permCountPos ((factorDedupMem p l).mpr hm))

theorem factorDedupCountZero (p : Nat) (l : List Nat) (hm : p∉l) : permCount p l.dedup=0 :=
  permCountZero p _ (fun h=>hm ((factorDedupMem p l).mp h))

theorem factorDedupPermLen {l r : List Nat} (h : l.Perm r) : l.dedup.length=r.dedup.length := by
  apply permLenValue
  apply permCountComplete
  intro p
  let : Decidable (p∈l) := factorsMemDec p _
  by_cases hl : p∈l
  · exact (factorDedupCountOne p l hl).trans (factorDedupCountOne p r (permMemValue h hl)).symm
  · exact (factorDedupCountZero p l hl).trans (factorDedupCountZero p r (fun hr=>hl (permMemValue h.symm hr))).symm

theorem factorDedupAppendLenDisjoint (l r : List Nat) (h : List.Disjoint l r) :
    (l++r).dedup.length=l.dedup.length+r.dedup.length := by
  have perm : (l++r).dedup.Perm (l.dedup++r.dedup) := by
    apply permCountComplete
    intro p
    let : Decidable (p∈l) := factorsMemDec p _
    let : Decidable (p∈r) := factorsMemDec p _
    have ea := permCountAppend p l.dedup r.dedup
    by_cases hl : p∈l
    · have hr : p∉r := h hl
      exact (factorDedupCountOne p _ (appendMemLeft r hl)).trans
        ((ea.trans ((congrArg₂ Nat.add (factorDedupCountOne p l hl) (factorDedupCountZero p r hr)).trans rfl)).symm)
    · by_cases hr : p∈r
      · exact (factorDedupCountOne p _ (appendMemRight l hr)).trans
          ((ea.trans ((congrArg₂ Nat.add (factorDedupCountZero p l hl) (factorDedupCountOne p r hr)).trans rfl)).symm)
      · have hb : p∉l++r := fun hm=>(memAppendCases hm).elim hl hr
        exact (factorDedupCountZero p _ hb).trans
          ((ea.trans ((congrArg₂ Nat.add (factorDedupCountZero p l hl) (factorDedupCountZero p r hr)).trans rfl)).symm)
  exact (permLenValue perm).trans (factorLengthAppend _ _)

theorem factorDistinctMulCoprime (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw)
    (leastPrime : DvdLeastPrimeLaw) (occurs : PrimeDivisorOccurrenceLaw) (cancel : ProductCancelLaw)
    (law : FactorCoprimeLaw) (m n : Nat) (h : Nat.Coprime m n) :
    primeDistinctCard (m*n)=primeDistinctCard m+primeDistinctCard n :=
  (factorDedupPermLen (factorPermCoprimeValue app product base evenLaw advance terminal leastPrime occurs cancel law m n h)).trans
    (factorDedupAppendLenDisjoint _ _ (factorDisjointValue app product member base evenLaw advance terminal leastPrime law m n h))

end Peanlib.ScopeListSum


namespace Peanlib.ScopeListSum

abbrev CleanGenericPrime (p : Nat) := p≠0 ∧ ¬ factorUnit p ∧ ∀ a b : Nat, p∣a*b → p∣a ∨ p∣b
abbrev CleanPrimePow (n : Nat) := ∃ p k : Nat, CleanGenericPrime p ∧ 0<k ∧ Nat.pow p k=n

abbrev PrimeMulChoice (p a b : Nat) := (DvdGraphPA p a→False)→DvdGraphPA p b
abbrev PrimeMulPALaw := ∀ p a b : Nat, PrimePA p →
  NPair (DvdGraphPA p (a*b)→PrimeMulChoice p a b) (PrimeMulChoice p a b→DvdGraphPA p (a*b))

theorem factorToGenericPrime (law : PrimeMulPALaw) (p : Nat) (h : factorPrime p) : CleanGenericPrime p := by
  refine ⟨Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower p h)),h.not_isUnit,?_⟩
  intro a b hd
  let : Decidable (p∣a) := cleanDvdDec p a
  by_cases ha:p∣a
  · exact Or.inl ha
  · apply Or.inr
    let : Decidable (p∣b) := cleanDvdDec p b
    apply Decidable.byContradiction
    intro bad
    apply law p a b (primePAFromValue p h)
    intro f reverse
    exact bad ((Peanlib.Compare.nDvdIff p b).mp (f (dvdGraphPA hd) (fun r=>ha ((Peanlib.Compare.nDvdIff p a).mp r))))

theorem genericToFactorPrime (p : Nat) (h : CleanGenericPrime p) : factorPrime p := by
  refine ⟨h.2.1,?_⟩
  intro a b e
  have hp : 0<p := Nat.zero_lt_of_ne_zero h.1
  have dvd : p∣a*b := ⟨1,e.symm.trans (Nat.mul_one p).symm⟩
  cases h.2.2 a b dvd with
  | inl da =>
    obtain ⟨q,ea⟩ := da
    have eq : p*(q*b)=p := (mulAssoc p q b).symm.trans ((congrArg (·*b) ea.symm).trans e.symm)
    have qb : q*b=1 := Nat.eq_of_mul_eq_mul_left hp (eq.trans (Nat.mul_one p).symm)
    exact Or.inr ⟨⟨b,q,(Nat.mul_comm b q).trans qb,qb⟩,rfl⟩
  | inr db =>
    obtain ⟨q,eb⟩ := db
    have eq : p*(q*a)=p := (mulAssoc p q a).symm.trans ((congrArg (·*a) eb.symm).trans ((Nat.mul_comm b a).trans e.symm))
    have qa : q*a=1 := Nat.eq_of_mul_eq_mul_left hp (eq.trans (Nat.mul_one p).symm)
    exact Or.inl ⟨⟨a,q,(Nat.mul_comm a q).trans qa,qa⟩,rfl⟩

theorem factorDedupSingleton (l : List Nat) (h : l.dedup.length=1) : ∃ p : Nat,l.dedup=[p] := by
  cases e : l.dedup with
  | nil => exact False.elim (Nat.noConfusion ((congrArg List.length e).symm.trans h))
  | cons a l =>
    cases l with
    | nil => exact ⟨a,rfl⟩
    | cons b l =>
      have no := (congrArg List.length e).symm.trans h
      exact False.elim (Nat.noConfusion (Nat.succ.inj no))

theorem factorMembersSingleton {l : List Nat} {p : Nat} (e : l.dedup=[p]) :
    ∀ x∈l,x=p := by
  intro x h
  have hm := Eq.mp (congrArg (fun r=>x∈r) e) ((factorDedupMem x l).mpr h)
  cases hm with
  | head => rfl
  | tail _ h => cases h

end Peanlib.ScopeListSum


namespace Peanlib.ScopeListSum

theorem sqSearchDivLe (n k : Nat) : n/k≤n := by
  cases k with
  | zero =>
    change Nat.div n 0≤n
    unfold Nat.div
    rw [dif_neg (Nat.lt_irrefl 0)]
    exact Nat.zero_le _
  | succ k =>
    have lo := Nat.mul_le_mul_right (n/k.succ) (Nat.succ_le_succ (Nat.zero_le k))
    rw [Nat.one_mul] at lo
    exact Nat.le_trans lo (MinFacRoot.divLower n k.succ)

theorem sqSearchSqrtLe {a b : Nat} (h:a≤b) : a.sqrt≤b.sqrt := by
  apply Nat.le_of_not_gt
  intro lt
  have ar := MinFacRoot.rootCorrect a
  have br := MinFacRoot.rootCorrect b
  have mul := Nat.mul_le_mul lt lt
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_trans mul ar.1) h) br.2

theorem sqSearchMeasureDecrease (n k : Nat) (h:¬n<k*k) :
    (n/k).sqrt+2-(k+2)<n.sqrt+2-k := by
  have le := Nat.sub_le_sub_right (Nat.add_le_add_right (sqSearchSqrtLe (sqSearchDivLe n k)) 2) (k+2)
  exact Nat.lt_of_le_of_lt le (minFacMeasureDecrease n k h)

abbrev SqSearchKey := (_:Nat) ×' Nat
abbrev sqSearchMeasure (x : SqSearchKey) : Nat :=
  PSigma.casesOn x (fun n k=>n.sqrt+2-k)

def sqSearchBody (x : SqSearchKey)
    (rec : (y : SqSearchKey)→InvImage (fun a b : Nat=>a<b) sqSearchMeasure y x→Option Nat) : Option Nat :=
  PSigma.casesOn (motive:=fun x : SqSearchKey=>((y : SqSearchKey)→InvImage (fun a b : Nat=>a<b) sqSearchMeasure y x→Option Nat)→Option Nat)
    x
    (fun n k r=>
      if h:n<k*k then none else
        @dite (Option Nat) (k∣n) (cleanDvdDec k n)
          (fun _=>let t := n/k
            @dite (Option Nat) (k∣t) (cleanDvdDec k t)
              (fun _=>some k)
              (fun _=>r ⟨t,k+2⟩ (sqSearchMeasureDecrease n k h)))
          (fun _=>r ⟨n,k+2⟩ (minFacMeasureDecrease n k h)))
    rec

def cleanMinSqFacAux (n k : Nat) : Option Nat := WellFounded.Nat.fix sqSearchMeasure sqSearchBody ⟨n,k⟩

def cleanMinSqFac (n : Nat) : Option Nat :=
  @ite (Option Nat) (2∣n) (cleanDvdDec 2 n)
    (let t := n/2
     @ite (Option Nat) (2∣t) (cleanDvdDec 2 t) (some 2) (cleanMinSqFacAux t 3))
    (cleanMinSqFacAux n 3)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev SqPrimeGraph (p : Nat) := NPair (NLt 1 p) (∀ d : Nat,DvdGraphPA d p→d≠1→d=p)
abbrev SqQuotLaw := ∀ d n q : Nat,DvdGraphPA d n→QGraphPA n d q→d*q=n

theorem sqDvdValue {d n : Nat} (h : DvdGraphPA d n) : d∣n := by
  let : Decidable (d∣n) := cleanDvdDec d n
  apply Decidable.byContradiction
  intro bad
  apply h
  intro q e
  exact bad ⟨q,e.symm⟩

abbrev SqSmall (n k : Nat) := ∀ d : Nat,NLt 1 d→NLt d k→DvdGraphPA d n→False
abbrev SqPSF (n : Nat) := ∀ p : Nat,SqPrimeGraph p→DvdGraphPA (p*p) n→False
abbrev SqOdd (k : Nat) := NEx (fun t=>k=2*t+1)
abbrev SqCandidateLaw := ∀ n k : Nat,NLt 1 k→DvdGraphPA k n→SqSmall n k→SqPrimeGraph k
abbrev SqStartLaw := ∀ n : Nat,(DvdGraphPA 2 n→False)→SqSmall n 3
abbrev SqTransferLaw := ∀ k n q : Nat,DvdGraphPA q n→SqSmall n k→SqSmall q k
abbrev SqPromoteLaw := ∀ n k : Nat,NLt 2 k→SqOdd k→SqSmall n k→(DvdGraphPA k n→False)→SqSmall n (k+2)
abbrev SqStripLaw := ∀ n k q p : Nat,SqPrimeGraph k→SqPrimeGraph p→k*q=n→(DvdGraphPA k q→False)→
    DvdGraphPA (p*p) n→DvdGraphPA (p*p) q
abbrev SqStopLaw := ∀ n k : Nat,n≠0→NLt n (k*k)→SqSmall n k→SqPSF n
abbrev SqNonunitLaw := ∀ n x : Nat,x≠1→DvdGraphPA (x*x) n→NEx (fun p=>NPair (SqPrimeGraph p) (DvdGraphPA (p*p) n))
abbrev SqPrimeDvdLaw := ∀ p q : Nat,SqPrimeGraph p→SqPrimeGraph q→NPair (DvdGraphPA p q→p=q) (p=q→DvdGraphPA p q)

structure SqLaws where
  candidate : SqCandidateLaw
  start : SqStartLaw
  transfer : SqTransferLaw
  promote : SqPromoteLaw
  strip : SqStripLaw
  stop : SqStopLaw
  nonunit : SqNonunitLaw
  quot : SqQuotLaw
  two : SqPrimeGraph 2
  primeDvd : SqPrimeDvdLaw

theorem sqOddNext {k : Nat} (h:SqOdd k) : SqOdd (k+2) := by
  intro no
  apply h
  intro t e
  exact no (t+1) ((congrArg (·+2) e).trans ((Nat.add_right_comm (2*t) 1 2).trans (congrArg (·+1) (Nat.mul_succ 2 t).symm)))

theorem sqOddThree : SqOdd 3 := fun no=>no 1 rfl

theorem sqDvdTrans {a b c : Nat} (h:a∣b) (k:b∣c) : a∣c := by
  obtain ⟨x,e⟩ := h
  obtain ⟨y,f⟩ := k
  exact ⟨x*y,(f.trans (congrArg (·*y) e)).trans (mulAssoc _ _ _)⟩

theorem sqRepeatFalse (n k q : Nat) (prime : SqPrimeGraph k) (eq:k*q=n) (h:k∣q) :
    SqPSF n→False := by
  intro sf
  obtain ⟨x,e⟩ := h
  have d : k*k∣n := ⟨x,eq.symm.trans ((congrArg (k*·) e).trans (mulAssoc _ _ _).symm)⟩
  exact sf k prime (dvdGraphPA d)

theorem sqZeroFalse (laws : SqLaws) : SqPSF 0→False := fun sf=>
  sf 2 laws.two (dvdGraphPA ⟨0,(Nat.mul_zero 4).symm⟩)

theorem sqStripIff (laws : SqLaws) (n k q : Nat) (prime : SqPrimeGraph k) (e:k*q=n)
    (h:¬ k∣q) : SqPSF n ↔ SqPSF q := by
  constructor
  · intro sf p pp hd
    exact sf p pp (dvdGraphPA (sqDvdTrans (sqDvdValue hd) ⟨k,e.symm.trans (Nat.mul_comm _ _)⟩))
  · intro sf p pp hd
    exact sf p pp (laws.strip n k q p prime pp e (fun x=>h (sqDvdValue x)) hd)

theorem sqPSFIff (laws : SqLaws) (n : Nat) : SqPSF n ↔ cleanSquarefree n := by
  constructor
  · intro sf x dx
    apply (factorUnitOne x).mpr
    apply Decidable.byContradiction
    intro bad
    apply laws.nonunit n x bad (dvdGraphPA dx)
    intro p pair
    apply pair
    exact fun pp d=>sf p pp d
  · intro sf p pp dp
    have one := (factorUnitOne p).mp (sf p (sqDvdValue dp))
    apply pp
    intro bound _
    exact Nat.ne_of_lt ((nLtIff _ _).mp bound) one.symm

theorem sqSearchGoCorrect (laws : SqLaws) (fuel n k : Nat)
    (h : sqSearchMeasure ⟨n,k⟩<fuel) (hn:n≠0) (hk:2<k) (odd:SqOdd k) (small:SqSmall n k) :
    WellFounded.Nat.fix.go sqSearchMeasure sqSearchBody fuel ⟨n,k⟩ h=none ↔ SqPSF n := by
  induction fuel generalizing n k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    change ((if h0:n<k*k then none else
      @dite (Option Nat) (k∣n) (cleanDvdDec k n)
        (fun _=>let t:=n/k
          @dite (Option Nat) (k∣t) (cleanDvdDec k t) (fun _=>some k)
            (fun _=>WellFounded.Nat.fix.go sqSearchMeasure sqSearchBody fuel ⟨t,k+2⟩
              (Nat.lt_of_lt_of_le (sqSearchMeasureDecrease n k h0) (Nat.le_of_lt_succ h))))
        (fun _=>WellFounded.Nat.fix.go sqSearchMeasure sqSearchBody fuel ⟨n,k+2⟩
          (Nat.lt_of_lt_of_le (minFacMeasureDecrease n k h0) (Nat.le_of_lt_succ h))))=none)↔SqPSF n
    by_cases smallN:n<k*k
    · rw [dif_pos smallN]
      exact ⟨fun _=>laws.stop n k hn ((nLtIff _ _).mpr smallN) small,fun _=>rfl⟩
    · rw [dif_neg smallN]
      let : Decidable (k∣n) := cleanDvdDec k n
      have hk2 : 2<k+2 := Nat.lt_of_lt_of_le hk (Nat.le_add_right k 2)
      by_cases kn:k∣n
      · rw [dif_pos kn]
        let q := n/k
        have e : k*q=n := laws.quot k n q (dvdGraphPA kn) (quotGraphPA n k)
        have prime := laws.candidate n k ((nLtIff _ _).mpr (Nat.lt_trans (Nat.lt_succ_self 1) hk)) (dvdGraphPA kn) small
        have qnz : q≠0 := fun hq=>hn (e.symm.trans ((congrArg (k*·) hq).trans (Nat.mul_zero k)))
        let : Decidable (k∣q) := cleanDvdDec k q
        by_cases kq:k∣q
        · rw [dif_pos kq]
          exact ⟨fun h=>False.elim (by cases h),fun sf=>False.elim (sqRepeatFalse n k q prime e kq sf)⟩
        · rw [dif_neg kq]
          have qDvd : q∣n := ⟨k,e.symm.trans (Nat.mul_comm _ _)⟩
          have nextSmall := laws.promote q k ((nLtIff _ _).mpr hk) odd
            (laws.transfer k n q (dvdGraphPA qDvd) small) (fun h=>kq (sqDvdValue h))
          exact (ih q (k+2) _ qnz hk2 (sqOddNext odd) nextSmall).trans (sqStripIff laws n k q prime e kq).symm
      · rw [dif_neg kn]
        exact ih n (k+2) _ hn hk2 (sqOddNext odd) (laws.promote n k ((nLtIff _ _).mpr hk) odd small (fun h=>kn (sqDvdValue h)))

theorem sqSearchAuxCorrect (laws : SqLaws) (n k : Nat) (hn:n≠0) (hk:2<k) (odd:SqOdd k) (small:SqSmall n k) :
    cleanMinSqFacAux n k=none ↔ SqPSF n := by
  unfold cleanMinSqFacAux WellFounded.Nat.fix
  exact sqSearchGoCorrect laws _ n k _ hn hk odd small

theorem sqSearchCorrect (laws : SqLaws) (n : Nat) : cleanMinSqFac n=none ↔ SqPSF n := by
  by_cases hn:n=0
  · subst n
    exact ⟨fun h=>False.elim (by cases h),fun sf=>False.elim (sqZeroFalse laws sf)⟩
  · unfold cleanMinSqFac
    let : Decidable (2∣n) := cleanDvdDec 2 n
    by_cases h:2∣n
    · rw [if_pos h]
      let q := n/2
      have e : 2*q=n := laws.quot 2 n q (dvdGraphPA h) (quotGraphPA n 2)
      have qnz : q≠0 := fun nz=>hn (e.symm.trans ((congrArg (2*·) nz).trans (Nat.mul_zero 2)))
      let : Decidable (2∣q) := cleanDvdDec 2 q
      by_cases hq:2∣q
      · rw [if_pos hq]
        exact ⟨fun h=>False.elim (by cases h),fun sf=>False.elim (sqRepeatFalse n 2 q laws.two e hq sf)⟩
      · rw [if_neg hq]
        exact (sqSearchAuxCorrect laws q 3 qnz (Nat.lt_succ_self 2) sqOddThree (laws.start q (fun h=>hq (sqDvdValue h)))).trans
          (sqStripIff laws n 2 q laws.two e hq).symm
    · rw [if_neg h]
      exact sqSearchAuxCorrect laws n 3 hn (Nat.lt_succ_self 2) sqOddThree (laws.start n (fun e=>h (sqDvdValue e)))

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem sqCorrectFromLaws (laws : SqLaws) (n : Nat) : cleanMinSqFac n=none ↔ cleanSquarefree n :=
  (sqSearchCorrect laws n).trans (sqPSFIff laws n)

theorem cleanSqCorrectActual (n : Nat) : cleanMinSqFac n=none ↔ cleanSquarefree n := by
  constructor
  · intro h x hx
    apply (factorUnitOne x).mpr
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro base extras
    apply base
    intro candidate rest
    apply rest
    intro start rest
    apply rest
    intro transfer rest
    apply rest
    intro promote rest
    apply rest
    intro strip rest
    apply rest
    intro stop rest
    apply rest
    intro nonunit rest
    apply rest
    intro quot rest
    apply rest
    intro two primeDvd
    let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
    exact bad ((factorUnitOne x).mp (((sqCorrectFromLaws laws n).mp h) x hx))
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro base extras
    apply base
    intro candidate rest
    apply rest
    intro start rest
    apply rest
    intro transfer rest
    apply rest
    intro promote rest
    apply rest
    intro strip rest
    apply rest
    intro stop rest
    apply rest
    intro nonunit rest
    apply rest
    intro quot rest
    apply rest
    intro two primeDvd
    exact bad ((sqCorrectFromLaws ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩ n).mpr h)

def cleanSquarefreeDec (n : Nat) : Decidable (cleanSquarefree n) :=
  decidable_of_iff' (cleanMinSqFac n=none) (cleanSqCorrectActual n).symm

def cleanMoebius (n : Nat) : Int :=
  @ite Int (cleanSquarefree n) (cleanSquarefreeDec n) (Int.pow (-1) (primeCard n)) 0

def cleanIntAbs (x : Int) : Int := @Max.max Int Int.instMax x (-x)

theorem moebiusSignPow (i : Nat) : Int.pow (-1) i=(if i%2=0 then (1:Int) else -1) := by
  change (if i%2=0 then Int.ofNat (Nat.pow 1 i) else -Int.ofNat (Nat.pow 1 i))=_
  have hp : Nat.pow 1 i=1 := Nat.one_pow i
  rw [hp]
  by_cases h:i%2=0
  · rw [if_pos h,if_pos h]; rfl
  · rw [if_neg h,if_neg h]; rfl

theorem moebiusSignEqOr (i : Nat) : Int.pow (-1) i=1 ∨ Int.pow (-1) i=-1 := by
  by_cases h:i%2=0
  · exact Or.inl ((moebiusSignPow i).trans (if_pos h))
  · exact Or.inr ((moebiusSignPow i).trans (if_neg h))

theorem moebiusEval (laws : SqLaws) (n : Nat) :
    cleanMoebius n=(if cleanMinSqFac n=none then Int.pow (-1) (primeCard n) else 0) := by
  unfold cleanMoebius
  let : Decidable (cleanSquarefree n) := cleanSquarefreeDec n
  by_cases h:cleanMinSqFac n=none
  · rw [if_pos ((sqCorrectFromLaws laws n).mp h),if_pos h]
  · rw [if_neg (fun sf=>h ((sqCorrectFromLaws laws n).mpr sf)),if_neg h]

theorem moebiusOfSquarefree (laws : SqLaws) (n : Nat) (h:cleanSquarefree n) :
    cleanMoebius n=Int.pow (-1) (primeCard n) :=
  (moebiusEval laws n).trans (if_pos ((sqCorrectFromLaws laws n).mpr h))

theorem moebiusZeroOfNot (laws : SqLaws) (n : Nat) (h:¬cleanSquarefree n) : cleanMoebius n=0 :=
  (moebiusEval laws n).trans (if_neg (fun e=>h ((sqCorrectFromLaws laws n).mp e)))

theorem moebiusApplyOne (laws : SqLaws) : cleanMoebius 1=1 := by
  exact (moebiusEval laws 1).trans (if_pos (by rfl))

theorem moebiusNeZeroSquarefree (laws : SqLaws) (n : Nat) : cleanMoebius n≠0 ↔ cleanSquarefree n := by
  constructor
  · intro nz
    let : Decidable (cleanSquarefree n) := cleanSquarefreeDec n
    apply Decidable.byContradiction
    intro h
    exact nz (moebiusZeroOfNot laws n h)
  · intro sf h
    have e := moebiusOfSquarefree laws n sf
    cases moebiusSignEqOr (primeCard n) with
    | inl hu =>
      have no : (1:Int)=0 := hu.symm.trans (e.symm.trans h)
      cases no
    | inr hu =>
      have no : (-1:Int)=0 := hu.symm.trans (e.symm.trans h)
      cases no

theorem moebiusEqOr (laws : SqLaws) (n : Nat) : cleanMoebius n=0 ∨ cleanMoebius n=1 ∨ cleanMoebius n=-1 := by
  let : Decidable (cleanSquarefree n) := cleanSquarefreeDec n
  by_cases h:cleanSquarefree n
  · apply Or.inr
    have e := moebiusOfSquarefree laws n h
    cases moebiusSignEqOr (primeCard n) with
    | inl he => exact Or.inl (e.trans he)
    | inr he => exact Or.inr (e.trans he)
  · exact Or.inl (moebiusZeroOfNot laws n h)

theorem moebiusNeZeroEqOr (laws : SqLaws) (n : Nat) : cleanMoebius n≠0 ↔ cleanMoebius n=1 ∨ cleanMoebius n=-1 := by
  constructor
  · intro h
    cases moebiusEqOr laws n with
    | inl e => exact False.elim (h e)
    | inr e => exact e
  · intro h z
    cases h with
    | inl e => have no : (1:Int)=0 := e.symm.trans z; cases no
    | inr e => have no : (-1:Int)=0 := e.symm.trans z; cases no

theorem moebiusSqOfSquarefree (laws : SqLaws) (n : Nat) (h:cleanSquarefree n) :
    Int.pow (cleanMoebius n) 2=1 := by
  cases (moebiusNeZeroEqOr laws n).mp ((moebiusNeZeroSquarefree laws n).mpr h) with
  | inl e => rw [e]; rfl
  | inr e => rw [e]; rfl

theorem absMoebiusOfSquarefree (laws : SqLaws) (n : Nat) (h:cleanSquarefree n) :
    cleanIntAbs (cleanMoebius n)=1 := by
  cases (moebiusNeZeroEqOr laws n).mp ((moebiusNeZeroSquarefree laws n).mpr h) with
  | inl e => rw [e]; rfl
  | inr e => rw [e]; rfl

theorem moebiusSq (laws : SqLaws) (n : Nat) : Int.pow (cleanMoebius n) 2=
    @ite Int (cleanSquarefree n) (cleanSquarefreeDec n) 1 0 := by
  let : Decidable (cleanSquarefree n) := cleanSquarefreeDec n
  by_cases h:cleanSquarefree n
  · rw [if_pos h]
    exact moebiusSqOfSquarefree laws n h
  · rw [if_neg h,moebiusZeroOfNot laws n h]; rfl

theorem absMoebius (laws : SqLaws) (n : Nat) : cleanIntAbs (cleanMoebius n)=
    @ite Int (cleanSquarefree n) (cleanSquarefreeDec n) 1 0 := by
  let : Decidable (cleanSquarefree n) := cleanSquarefreeDec n
  by_cases h:cleanSquarefree n
  · rw [if_pos h]
    exact absMoebiusOfSquarefree laws n h
  · rw [if_neg h,moebiusZeroOfNot laws n h]; rfl

theorem absMoebiusLeOne (laws : SqLaws) (n : Nat) : cleanIntAbs (cleanMoebius n)≤1 := by
  rw [absMoebius laws n]
  let : Decidable (cleanSquarefree n) := cleanSquarefreeDec n
  by_cases h:cleanSquarefree n
  · exact Eq.mpr (congrArg (fun t : Int=>t≤1) (if_pos h)) (show (1:Int)≤1 from Int.NonNeg.mk 0)
  · exact Eq.mpr (congrArg (fun t : Int=>t≤1) (if_neg h)) (show (0:Int)≤1 from Int.NonNeg.mk 1)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev CleanNatPrime := Peanlib.MathlibView.prime
abbrev SqPowerGraph (n k z : Nat) := Peanlib.Compare.nTrace (fun _ x=>x*n) k z
abbrev SqPowerTotal := ∀ n k : Nat,NEx (SqPowerGraph n k)
abbrev SqPrimeLaw := ∀ p : Nat,SqPrimeGraph p→SqPSF p
abbrev SqProductLaw := ∀ a b : Nat,NPair (SqPSF (a*b)→NPair (Peanlib.Compare.nCop a b) (NPair (SqPSF a) (SqPSF b)))
  (NPair (Peanlib.Compare.nCop a b) (NPair (SqPSF a) (SqPSF b))→SqPSF (a*b))
abbrev SqPowerLaw := ∀ n k z : Nat,n≠1→k≠0→SqPowerGraph n k z→
  NPair (SqPSF z→NPair (SqPSF n) (k=1)) (NPair (SqPSF n) (k=1)→SqPSF z)
abbrev SqBoundedNonunitLaw := ∀ n m : Nat,NLt 1 m→DvdGraphPA (m*m) n→
  NEx (fun p=>NPair (SqPrimeGraph p) (NPair (DvdGraphPA (p*p) n) (NLe p m)))

theorem sqPrimeGraphValue (p : Nat) (h:CleanNatPrime p) : SqPrimeGraph p :=
  (Peanlib.Compare.nPrimeIff p).mpr ((Peanlib.MathlibView.primeIff p).mpr h)

theorem sqPrimeGraphRead (p : Nat) (h:SqPrimeGraph p) : CleanNatPrime p :=
  (Peanlib.MathlibView.primeIff p).mp ((Peanlib.Compare.nPrimeIff p).mp h)

theorem sqPrimeLower (p : Nat) (h:SqPrimeGraph p) : 1<p :=
  ((Peanlib.Compare.nPrimeIff p).mp h).1

theorem sqPrimeSquarefree (laws : SqLaws) (primeLaw : SqPrimeLaw) (p : Nat) (hp:CleanNatPrime p) :
    cleanSquarefree p := (sqPSFIff laws p).mp (primeLaw p (sqPrimeGraphValue p hp))

theorem sqSquarefreePrimeSquares (laws : SqLaws) (n : Nat) :
    cleanSquarefree n ↔ ∀ p : Nat,CleanNatPrime p→¬ p*p∣n := by
  constructor
  · intro h p hp hd
    exact ((sqPSFIff laws n).mpr h) p (sqPrimeGraphValue p hp) (dvdGraphPA hd)
  · intro h
    apply (sqPSFIff laws n).mp
    intro p pp hd
    exact h p (sqPrimeGraphRead p pp) (sqDvdValue hd)

theorem sqProductValue (laws : SqLaws) (product : SqProductLaw) (a b : Nat) :
    cleanSquarefree (a*b) ↔ Nat.Coprime a b ∧ cleanSquarefree a ∧ cleanSquarefree b := by
  constructor
  · intro h
    let : Decidable (cleanSquarefree a) := cleanSquarefreeDec a
    let : Decidable (cleanSquarefree b) := cleanSquarefreeDec b
    apply Decidable.byContradiction
    intro bad
    apply product a b
    intro forward reverse
    apply forward ((sqPSFIff laws (a*b)).mpr h)
    intro cop both
    apply both
    intro sa sb
    exact bad ⟨(Peanlib.Compare.nCoprimeIff a b).mp cop,(sqPSFIff laws a).mp sa,(sqPSFIff laws b).mp sb⟩
  · intro ⟨cop,sa,sb⟩
    let : Decidable (cleanSquarefree (a*b)) := cleanSquarefreeDec _
    apply Decidable.byContradiction
    intro bad
    apply product a b
    intro forward reverse
    exact bad ((sqPSFIff laws (a*b)).mp (reverse (fun reject=>reject ((Peanlib.Compare.nCoprimeIff a b).mpr cop)
      (fun reject'=>reject' ((sqPSFIff laws a).mpr sa) ((sqPSFIff laws b).mpr sb)))))

theorem sqPowerValue (laws : SqLaws) (total : SqPowerTotal) (power : SqPowerLaw)
    (n k : Nat) (hn:n≠1) (hk:k≠0) :
    cleanSquarefree (Nat.pow n k) ↔ cleanSquarefree n ∧ k=1 := by
  have relation := power n k (Nat.pow n k) hn hk ((Peanlib.Compare.nPowerIff total _ _ _).mpr rfl)
  constructor
  · intro h
    let : Decidable (cleanSquarefree n) := cleanSquarefreeDec n
    apply Decidable.byContradiction
    intro bad
    apply relation
    intro forward reverse
    apply forward ((sqPSFIff laws _).mpr h)
    intro sf e
    exact bad ⟨(sqPSFIff laws n).mp sf,e⟩
  · intro ⟨sf,e⟩
    let : Decidable (cleanSquarefree (Nat.pow n k)) := cleanSquarefreeDec _
    apply Decidable.byContradiction
    intro bad
    apply relation
    intro forward reverse
    exact bad ((sqPSFIff laws _).mp (reverse (fun reject=>reject ((sqPSFIff laws n).mpr sf) e)))

theorem sqPowOne (p : Nat) : Nat.pow p 1=p := Nat.one_mul p

theorem sqPrimePowPrime (laws : SqLaws) (primeLaw : SqPrimeLaw) (powerTotal : SqPowerTotal)
    (powerLaw : SqPowerLaw) (mulLaw : PrimeMulPALaw) (n : Nat) :
    cleanSquarefree n ∧ CleanPrimePow n ↔ CleanNatPrime n := by
  constructor
  · intro ⟨sf,p,k,hp,hk,e⟩
    have prime : CleanNatPrime p := genericToFactorPrime p hp
    have pGraph := sqPrimeGraphValue p prime
    have pNe : p≠1 := Nat.ne_of_gt (sqPrimeLower p pGraph)
    have k1 : k=1 := ((sqPowerValue laws powerTotal powerLaw p k pNe (Nat.ne_of_gt hk)).mp
      (Eq.mpr (congrArg cleanSquarefree e) sf)).2
    have en : p=n := (sqPowOne p).symm.trans ((congrArg (Nat.pow p) k1).symm.trans e)
    exact Eq.mp (congrArg CleanNatPrime en) prime
  · intro hp
    have fprime : factorPrime n := hp
    exact ⟨sqPrimeSquarefree laws primeLaw n hp,n,1,factorToGenericPrime mulLaw n fprime,Nat.zero_lt_succ _,sqPowOne n⟩

theorem cleanMinFacPrimeGo (p k fuel : Nat) (h:minFacMeasure p k<fuel) (hp:SqPrimeGraph p) (hk:1<k) :
    WellFounded.Nat.fix.go (minFacMeasure p) (cleanMinFacStep p) fuel k h=p := by
  induction fuel generalizing k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    change (if h0:p<k*k then p else
      @dite Nat (k∣p) (cleanDvdDec k p) (fun _=>k)
        (fun _=>WellFounded.Nat.fix.go (minFacMeasure p) (cleanMinFacStep p) fuel (k+2)
          (Nat.lt_of_lt_of_le (minFacMeasureDecrease p k h0) (Nat.le_of_lt_succ h))))=p
    by_cases small:p<k*k
    · rw [dif_pos small]
    · rw [dif_neg small]
      let : Decidable (k∣p) := cleanDvdDec k p
      by_cases hd:k∣p
      · rw [dif_pos hd]
        apply Decidable.byContradiction
        intro bad
        apply hp
        intro lb rest
        exact bad (rest k (dvdGraphPA hd) (Nat.ne_of_gt hk))
      · rw [dif_neg hd]
        exact ih (k+2) _ (Nat.lt_of_lt_of_le hk (Nat.le_add_right k 2))

theorem cleanMinFacPrimeValue (p : Nat) (hp:SqPrimeGraph p) : cleanMinFac p=p := by
  unfold cleanMinFac
  let : Decidable (2∣p) := cleanDvdDec 2 p
  by_cases h:2∣p
  · rw [if_pos h]
    apply Decidable.byContradiction
    intro bad
    apply hp
    intro lb rest
    exact bad (rest 2 (dvdGraphPA h) (Nat.ne_of_gt (Nat.lt_succ_self 1)))
  · rw [if_neg h]
    unfold cleanMinFacAux WellFounded.Nat.fix
    exact cleanMinFacPrimeGo p 3 _ _ hp (Nat.succ_lt_succ (Nat.zero_lt_succ 1))

theorem primeCardFromPrime (laws : SqLaws) (p : Nat) (hp:CleanNatPrime p) : primeCard p=1 := by
  have graph := sqPrimeGraphValue p hp
  have min := cleanMinFacPrimeValue p graph
  have nonzero : 0<p := Nat.lt_trans (Nat.zero_lt_succ _) (sqPrimeLower p graph)
  have selfDvd : p∣p := ⟨1,(Nat.mul_one _).symm⟩
  have eq := laws.quot p p (p/p) (dvdGraphPA selfDvd) (quotGraphPA p p)
  have div : p/p=1 := Nat.eq_of_mul_eq_mul_left nonzero (eq.trans (Nat.mul_one p).symm)
  have hBig := sqPrimeLower p graph
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hBig)
  | succ p =>
    cases p with
    | zero => exact False.elim (Nat.lt_irrefl _ hBig)
    | succ p =>
      unfold primeCard
      rw [cleanFactorsTwoStep p,min,div,cleanFactorsOne]
      rfl

theorem moebiusPrimeValue (laws : SqLaws) (primeLaw : SqPrimeLaw) (p : Nat) (hp:CleanNatPrime p) :
    cleanMoebius p=-1 :=
  (moebiusOfSquarefree laws p (sqPrimeSquarefree laws primeLaw p hp)).trans
    ((congrArg (Int.pow (-1)) (primeCardFromPrime laws p hp)).trans rfl)

theorem moebiusPrimePowValue (laws : SqLaws) (primeLaw : SqPrimeLaw) (total : SqPowerTotal)
    (power : SqPowerLaw) (p k : Nat) (hp:CleanNatPrime p) (hk:k≠0) :
    cleanMoebius (Nat.pow p k)=(if k=1 then -1 else 0) := by
  by_cases h:k=1
  · subst k
    rw [if_pos rfl]
    exact (congrArg cleanMoebius (sqPowOne p)).trans (moebiusPrimeValue laws primeLaw p hp)
  · rw [if_neg h]
    have pn := Nat.ne_of_gt (sqPrimeLower p (sqPrimeGraphValue p hp))
    exact moebiusZeroOfNot laws _ (fun sf=>h ((sqPowerValue laws total power p k pn hk).mp sf).2)

theorem moebiusPrimePowNotPrime (laws : SqLaws) (primeLaw : SqPrimeLaw) (total : SqPowerTotal)
    (power : SqPowerLaw) (n : Nat) (hn:CleanPrimePow n) (notPrime:¬CleanNatPrime n) :
    cleanMoebius n=0 := by
  obtain ⟨p,k,hp,hk,e⟩ := hn
  have prime : CleanNatPrime p := genericToFactorPrime p hp
  have ne : k≠1 := fun h=>notPrime (Eq.mp (congrArg CleanNatPrime ((sqPowOne p).symm.trans ((congrArg (Nat.pow p) h).symm.trans e))) prime)
  exact (congrArg cleanMoebius e).symm.trans ((moebiusPrimePowValue laws primeLaw total power p k prime (Nat.ne_of_gt hk)).trans (if_neg ne))

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev PrimeSmallLaw := ∀ n k : Nat,
  (∀ p : Nat,SqPrimeGraph p→DvdGraphPA p n→NLe k p)→SqSmall n k

def SqMinGraph (n : Nat) : Option Nat→Prop
  | none => SqPSF n
  | some d => SqPrimeGraph d ∧ DvdGraphPA (d*d) n ∧
      ∀ p : Nat,SqPrimeGraph p→DvdGraphPA (p*p) n→NLe d p

def CleanMinSqProp (n : Nat) : Option Nat→Prop
  | none => cleanSquarefree n
  | some d => CleanNatPrime d ∧ d*d∣n ∧ ∀ p : Nat,CleanNatPrime p→p*p∣n→d≤p

theorem sqMinPropIff (laws : SqLaws) (n : Nat) (o : Option Nat) : SqMinGraph n o ↔ CleanMinSqProp n o := by
  cases o with
  | none => exact sqPSFIff laws n
  | some d =>
    constructor
    · intro ⟨prime,dvd,least⟩
      exact ⟨sqPrimeGraphRead d prime,sqDvdValue dvd,fun p hp hd=>(nLeIff _ _).mp (least p (sqPrimeGraphValue p hp) (dvdGraphPA hd))⟩
    · intro ⟨prime,dvd,least⟩
      exact ⟨sqPrimeGraphValue d prime,dvdGraphPA dvd,fun p hp hd=>(nLeIff _ _).mpr (least p (sqPrimeGraphRead p hp) (sqDvdValue hd))⟩

theorem sqMinStrip (laws : SqLaws) (n k q : Nat) (prime : SqPrimeGraph k) (eq:k*q=n) (h:¬ k∣q)
    (o : Option Nat) (prop : SqMinGraph q o) : SqMinGraph n o := by
  cases o with
  | none => exact (sqStripIff laws n k q prime eq h).mpr prop
  | some d =>
    obtain ⟨pp,dp,least⟩ := prop
    refine ⟨pp,dvdGraphPA (sqDvdTrans (sqDvdValue dp) ⟨k,eq.symm.trans (Nat.mul_comm _ _)⟩),?_⟩
    intro p hp hd
    exact least p hp (laws.strip n k q p prime hp eq (fun e=>h (sqDvdValue e)) hd)

theorem sqMinRepeat (n k q : Nat) (prime : SqPrimeGraph k) (eq:k*q=n) (h:k∣q)
    (small:SqSmall n k) : SqMinGraph n (some k) := by
  obtain ⟨x,e⟩ := h
  have d : k*k∣n := ⟨x,eq.symm.trans ((congrArg (k*·) e).trans (mulAssoc _ _ _).symm)⟩
  refine ⟨prime,dvdGraphPA d,?_⟩
  intro p pp pd
  apply (nLeIff _ _).mpr
  apply Nat.le_of_not_gt
  intro bound
  have pdvd : p∣n := sqDvdTrans ⟨p,rfl⟩ (sqDvdValue pd)
  exact small p ((nLtIff _ _).mpr (sqPrimeLower p pp)) ((nLtIff _ _).mpr bound) (dvdGraphPA pdvd)

theorem sqSmallTwo (n : Nat) : SqSmall n 2 := by
  intro d h1 h2 dvd
  exact Nat.not_lt_of_ge ((nLtIff _ _).mp h1) ((nLtIff _ _).mp h2)

theorem sqMinGoCorrect (laws : SqLaws) (fuel n k : Nat)
    (h : sqSearchMeasure ⟨n,k⟩<fuel) (hn:n≠0) (hk:2<k) (odd:SqOdd k) (small:SqSmall n k) :
    SqMinGraph n (WellFounded.Nat.fix.go sqSearchMeasure sqSearchBody fuel ⟨n,k⟩ h) := by
  induction fuel generalizing n k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    change SqMinGraph n (if h0:n<k*k then none else
      @dite (Option Nat) (k∣n) (cleanDvdDec k n)
        (fun _=>let t:=n/k
          @dite (Option Nat) (k∣t) (cleanDvdDec k t) (fun _=>some k)
            (fun _=>WellFounded.Nat.fix.go sqSearchMeasure sqSearchBody fuel ⟨t,k+2⟩
              (Nat.lt_of_lt_of_le (sqSearchMeasureDecrease n k h0) (Nat.le_of_lt_succ h))))
        (fun _=>WellFounded.Nat.fix.go sqSearchMeasure sqSearchBody fuel ⟨n,k+2⟩
          (Nat.lt_of_lt_of_le (minFacMeasureDecrease n k h0) (Nat.le_of_lt_succ h))))
    by_cases smallN:n<k*k
    · rw [dif_pos smallN]
      exact laws.stop n k hn ((nLtIff _ _).mpr smallN) small
    · rw [dif_neg smallN]
      let : Decidable (k∣n) := cleanDvdDec k n
      have hk2 : 2<k+2 := Nat.lt_of_lt_of_le hk (Nat.le_add_right k 2)
      by_cases kn:k∣n
      · rw [dif_pos kn]
        let q := n/k
        have e : k*q=n := laws.quot k n q (dvdGraphPA kn) (quotGraphPA n k)
        have prime := laws.candidate n k ((nLtIff _ _).mpr (Nat.lt_trans (Nat.lt_succ_self 1) hk)) (dvdGraphPA kn) small
        have qnz : q≠0 := fun hq=>hn (e.symm.trans ((congrArg (k*·) hq).trans (Nat.mul_zero k)))
        let : Decidable (k∣q) := cleanDvdDec k q
        by_cases kq:k∣q
        · rw [dif_pos kq]
          exact sqMinRepeat n k q prime e kq small
        · rw [dif_neg kq]
          have qDvd : q∣n := ⟨k,e.symm.trans (Nat.mul_comm _ _)⟩
          have nextSmall := laws.promote q k ((nLtIff _ _).mpr hk) odd
            (laws.transfer k n q (dvdGraphPA qDvd) small) (fun h=>kq (sqDvdValue h))
          exact sqMinStrip laws n k q prime e kq _
            (ih q (k+2) _ qnz hk2 (sqOddNext odd) nextSmall)
      · rw [dif_neg kn]
        exact ih n (k+2) _ hn hk2 (sqOddNext odd) (laws.promote n k ((nLtIff _ _).mpr hk) odd small (fun h=>kn (sqDvdValue h)))

theorem sqMinAuxCorrect (laws : SqLaws) (n k : Nat) (hn:n≠0) (hk:2<k) (odd:SqOdd k) (small:SqSmall n k) :
    SqMinGraph n (cleanMinSqFacAux n k) := by
  unfold cleanMinSqFacAux WellFounded.Nat.fix
  exact sqMinGoCorrect laws _ n k _ hn hk odd small

theorem sqMinCorrect (laws : SqLaws) (n : Nat) : SqMinGraph n (cleanMinSqFac n) := by
  by_cases hn:n=0
  · subst n
    change SqMinGraph 0 (some 2)
    exact ⟨laws.two,dvdGraphPA ⟨0,rfl⟩,fun p pp _=>(nLeIff _ _).mpr (sqPrimeLower p pp)⟩
  · unfold cleanMinSqFac
    let : Decidable (2∣n) := cleanDvdDec 2 n
    by_cases h:2∣n
    · rw [if_pos h]
      let q := n/2
      have e : 2*q=n := laws.quot 2 n q (dvdGraphPA h) (quotGraphPA n 2)
      have qnz : q≠0 := fun nz=>hn (e.symm.trans ((congrArg (2*·) nz).trans (Nat.mul_zero 2)))
      let : Decidable (2∣q) := cleanDvdDec 2 q
      by_cases hq:2∣q
      · rw [if_pos hq]
        exact sqMinRepeat n 2 q laws.two e hq (sqSmallTwo n)
      · rw [if_neg hq]
        exact sqMinStrip laws n 2 q laws.two e hq _
          (sqMinAuxCorrect laws q 3 qnz (Nat.lt_succ_self 2) sqOddThree (laws.start q (fun h=>hq (sqDvdValue h))))
    · rw [if_neg h]
      exact sqMinAuxCorrect laws n 3 hn (Nat.lt_succ_self 2) sqOddThree (laws.start n (fun e=>h (sqDvdValue e)))

theorem minSqPropValue (laws : SqLaws) (n : Nat) : CleanMinSqProp n (cleanMinSqFac n) :=
  (sqMinPropIff laws n _).mp (sqMinCorrect laws n)

theorem minSqPrimeValue (laws : SqLaws) (n d : Nat) (h:cleanMinSqFac n=some d) : CleanNatPrime d :=
  (Eq.mp (congrArg (CleanMinSqProp n) h) (minSqPropValue laws n)).1

theorem minSqDvdValue (laws : SqLaws) (n d : Nat) (h:cleanMinSqFac n=some d) : d*d∣n :=
  (Eq.mp (congrArg (CleanMinSqProp n) h) (minSqPropValue laws n)).2.1

theorem minSqLeValue (laws : SqLaws) (bounded : SqBoundedNonunitLaw) (n d m : Nat) (h:cleanMinSqFac n=some d)
    (hm:2≤m) (hd:m*m∣n) : d≤m := by
  apply Decidable.byContradiction
  intro bad
  apply bounded n m ((nLtIff _ _).mpr hm) (dvdGraphPA hd)
  intro p pair
  apply pair
  intro pp rest
  apply rest
  intro pd le
  have minimal := (Eq.mp (congrArg (CleanMinSqProp n) h) (minSqPropValue laws n)).2.2
  exact bad (Nat.le_trans (minimal p (sqPrimeGraphRead p pp) (sqDvdValue pd)) ((nLeIff _ _).mp le))

theorem minSqPropDivValue (laws : SqLaws) (n k : Nat) (pk:CleanNatPrime k) (dk:k∣n) (dkk:¬k*k∣n)
    (o : Option Nat) (prop:CleanMinSqProp (n/k) o) : CleanMinSqProp n o := by
  have e := laws.quot k n (n/k) (dvdGraphPA dk) (quotGraphPA n k)
  have no : ¬ k∣n/k := by
    intro h
    obtain ⟨x,ex⟩ := h
    exact dkk ⟨x,e.symm.trans ((congrArg (k*·) ex).trans (mulAssoc _ _ _).symm)⟩
  exact (sqMinPropIff laws n o).mp (sqMinStrip laws n k (n/k) (sqPrimeGraphValue k pk) e no o
    ((sqMinPropIff laws (n/k) o).mpr prop))

theorem minSqAuxPropValue (laws : SqLaws) (primeSmall : PrimeSmallLaw) (n k : Nat)
    (hn:0<n) (i : Nat) (eq:k=2*i+3) (h:∀ p : Nat,CleanNatPrime p→p∣n→k≤p) :
    CleanMinSqProp n (cleanMinSqFacAux n k) := by
  have lower : 2<k := Eq.mpr (congrArg (Nat.lt 2) eq) (Nat.le_add_left 3 (2*i))
  have odd : SqOdd k := fun no=>no (i+1) (eq.trans (congrArg (·+1) (Nat.mul_succ 2 i).symm))
  have small := primeSmall n k (fun p pp pd=>(nLeIff _ _).mpr (h p (sqPrimeGraphRead p pp) (sqDvdValue pd)))
  exact (sqMinPropIff laws n _).mp (sqMinAuxCorrect laws n k (Nat.ne_of_gt hn) lower odd small)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem digits_exact_prop : ∀ n : Nat, Peanlib.ScopeListSum.CleanMinSqProp n (Peanlib.ScopeListSum.cleanMinSqFac n) := by
  intro n
  cases e:cleanMinSqFac n with
    | none =>
      change cleanSquarefree n
      let : Decidable (cleanSquarefree n) := cleanSquarefreeDec _
      apply Decidable.byContradiction
      intro bad
      apply Replay.exportedNegative
      intro base extras
      apply base
      intro candidate rest
      apply rest
      intro start rest
      apply rest
      intro transfer rest
      apply rest
      intro promote rest
      apply rest
      intro strip rest
      apply rest
      intro stop rest
      apply rest
      intro nonunit rest
      apply rest
      intro quot rest
      apply rest
      intro two primeDvd
      let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
      apply extras
      intro primeLaw rest
      apply rest
      intro productLaw rest
      apply rest
      intro powerLaw rest
      apply rest
      intro bounded rest
      apply rest
      intro powerTotal rest
      apply rest
      intro primeSmall primeMul
      exact bad (Eq.mp (congrArg (CleanMinSqProp n) e) (minSqPropValue laws n))
    | some d =>
      constructor
      ·
        let : Decidable (CleanNatPrime d) := Peanlib.FactorizationView.primeDecision d
        apply Decidable.byContradiction
        intro bad
        apply Replay.exportedNegative
        intro base extras
        apply base
        intro candidate rest
        apply rest
        intro start rest
        apply rest
        intro transfer rest
        apply rest
        intro promote rest
        apply rest
        intro strip rest
        apply rest
        intro stop rest
        apply rest
        intro nonunit rest
        apply rest
        intro quot rest
        apply rest
        intro two primeDvd
        let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
        apply extras
        intro primeLaw rest
        apply rest
        intro productLaw rest
        apply rest
        intro powerLaw rest
        apply rest
        intro bounded rest
        apply rest
        intro powerTotal rest
        apply rest
        intro primeSmall primeMul
        exact bad ((Eq.mp (congrArg (CleanMinSqProp n) e) (minSqPropValue laws n)).1)
      · constructor
        ·
          let : Decidable (d*d∣n) := cleanDvdDec _ _
          apply Decidable.byContradiction
          intro bad
          apply Replay.exportedNegative
          intro base extras
          apply base
          intro candidate rest
          apply rest
          intro start rest
          apply rest
          intro transfer rest
          apply rest
          intro promote rest
          apply rest
          intro strip rest
          apply rest
          intro stop rest
          apply rest
          intro nonunit rest
          apply rest
          intro quot rest
          apply rest
          intro two primeDvd
          let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
          apply extras
          intro primeLaw rest
          apply rest
          intro productLaw rest
          apply rest
          intro powerLaw rest
          apply rest
          intro bounded rest
          apply rest
          intro powerTotal rest
          apply rest
          intro primeSmall primeMul
          exact bad ((Eq.mp (congrArg (CleanMinSqProp n) e) (minSqPropValue laws n)).2.1)
        · intro p hp hd
          apply Decidable.byContradiction
          intro bad
          apply Replay.exportedNegative
          intro base extras
          apply base
          intro candidate rest
          apply rest
          intro start rest
          apply rest
          intro transfer rest
          apply rest
          intro promote rest
          apply rest
          intro strip rest
          apply rest
          intro stop rest
          apply rest
          intro nonunit rest
          apply rest
          intro quot rest
          apply rest
          intro two primeDvd
          let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
          apply extras
          intro primeLaw rest
          apply rest
          intro productLaw rest
          apply rest
          intro powerLaw rest
          apply rest
          intro bounded rest
          apply rest
          intro powerTotal rest
          apply rest
          intro primeSmall primeMul
          exact bad ((Eq.mp (congrArg (CleanMinSqProp n) e) (minSqPropValue laws n)).2.2 p hp hd)

theorem digits_exact_aux : ∀ {n : Nat} (k : Nat), 0<n→∀ i : Nat, k=2*i+3→(∀ p : Nat,Peanlib.ScopeListSum.CleanNatPrime p→p∣n→k≤p)→Peanlib.ScopeListSum.CleanMinSqProp n (Peanlib.ScopeListSum.cleanMinSqFacAux n k) := by
  intro n k hn i eq h
  cases e:cleanMinSqFacAux n k with
    | none =>
      change cleanSquarefree n
      let : Decidable (cleanSquarefree n) := cleanSquarefreeDec _
      apply Decidable.byContradiction
      intro bad
      apply Replay.exportedNegative
      intro base extras
      apply base
      intro candidate rest
      apply rest
      intro start rest
      apply rest
      intro transfer rest
      apply rest
      intro promote rest
      apply rest
      intro strip rest
      apply rest
      intro stop rest
      apply rest
      intro nonunit rest
      apply rest
      intro quot rest
      apply rest
      intro two primeDvd
      let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
      apply extras
      intro primeLaw rest
      apply rest
      intro productLaw rest
      apply rest
      intro powerLaw rest
      apply rest
      intro bounded rest
      apply rest
      intro powerTotal rest
      apply rest
      intro primeSmall primeMul
      exact bad (Eq.mp (congrArg (CleanMinSqProp n) e) (minSqAuxPropValue laws primeSmall n k hn i eq h))
    | some d =>
      constructor
      ·
        let : Decidable (CleanNatPrime d) := Peanlib.FactorizationView.primeDecision d
        apply Decidable.byContradiction
        intro bad
        apply Replay.exportedNegative
        intro base extras
        apply base
        intro candidate rest
        apply rest
        intro start rest
        apply rest
        intro transfer rest
        apply rest
        intro promote rest
        apply rest
        intro strip rest
        apply rest
        intro stop rest
        apply rest
        intro nonunit rest
        apply rest
        intro quot rest
        apply rest
        intro two primeDvd
        let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
        apply extras
        intro primeLaw rest
        apply rest
        intro productLaw rest
        apply rest
        intro powerLaw rest
        apply rest
        intro bounded rest
        apply rest
        intro powerTotal rest
        apply rest
        intro primeSmall primeMul
        exact bad ((Eq.mp (congrArg (CleanMinSqProp n) e) (minSqAuxPropValue laws primeSmall n k hn i eq h)).1)
      · constructor
        ·
          let : Decidable (d*d∣n) := cleanDvdDec _ _
          apply Decidable.byContradiction
          intro bad
          apply Replay.exportedNegative
          intro base extras
          apply base
          intro candidate rest
          apply rest
          intro start rest
          apply rest
          intro transfer rest
          apply rest
          intro promote rest
          apply rest
          intro strip rest
          apply rest
          intro stop rest
          apply rest
          intro nonunit rest
          apply rest
          intro quot rest
          apply rest
          intro two primeDvd
          let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
          apply extras
          intro primeLaw rest
          apply rest
          intro productLaw rest
          apply rest
          intro powerLaw rest
          apply rest
          intro bounded rest
          apply rest
          intro powerTotal rest
          apply rest
          intro primeSmall primeMul
          exact bad ((Eq.mp (congrArg (CleanMinSqProp n) e) (minSqAuxPropValue laws primeSmall n k hn i eq h)).2.1)
        · intro p hp hd
          apply Decidable.byContradiction
          intro bad
          apply Replay.exportedNegative
          intro base extras
          apply base
          intro candidate rest
          apply rest
          intro start rest
          apply rest
          intro transfer rest
          apply rest
          intro promote rest
          apply rest
          intro strip rest
          apply rest
          intro stop rest
          apply rest
          intro nonunit rest
          apply rest
          intro quot rest
          apply rest
          intro two primeDvd
          let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
          apply extras
          intro primeLaw rest
          apply rest
          intro productLaw rest
          apply rest
          intro powerLaw rest
          apply rest
          intro bounded rest
          apply rest
          intro powerTotal rest
          apply rest
          intro primeSmall primeMul
          exact bad ((Eq.mp (congrArg (CleanMinSqProp n) e) (minSqAuxPropValue laws primeSmall n k hn i eq h)).2.2 p hp hd)

theorem digits_exact_strip : ∀ (n : Nat) {k : Nat}, Peanlib.ScopeListSum.CleanNatPrime k→k∣n→(¬ k*k∣n)→∀ {o : Option Nat}, Peanlib.ScopeListSum.CleanMinSqProp (n/k) o→Peanlib.ScopeListSum.CleanMinSqProp n o := by
  intro n k pk dk no o H
  cases o with
    | none =>
      change cleanSquarefree n
      let : Decidable (cleanSquarefree n) := cleanSquarefreeDec _
      apply Decidable.byContradiction
      intro bad
      apply Replay.exportedNegative
      intro base extras
      apply base
      intro candidate rest
      apply rest
      intro start rest
      apply rest
      intro transfer rest
      apply rest
      intro promote rest
      apply rest
      intro strip rest
      apply rest
      intro stop rest
      apply rest
      intro nonunit rest
      apply rest
      intro quot rest
      apply rest
      intro two primeDvd
      let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
      apply extras
      intro primeLaw rest
      apply rest
      intro productLaw rest
      apply rest
      intro powerLaw rest
      apply rest
      intro bounded rest
      apply rest
      intro powerTotal rest
      apply rest
      intro primeSmall primeMul
      exact bad (minSqPropDivValue laws n k pk dk no none H)
    | some d =>
      constructor
      ·
        let : Decidable (CleanNatPrime d) := Peanlib.FactorizationView.primeDecision d
        apply Decidable.byContradiction
        intro bad
        apply Replay.exportedNegative
        intro base extras
        apply base
        intro candidate rest
        apply rest
        intro start rest
        apply rest
        intro transfer rest
        apply rest
        intro promote rest
        apply rest
        intro strip rest
        apply rest
        intro stop rest
        apply rest
        intro nonunit rest
        apply rest
        intro quot rest
        apply rest
        intro two primeDvd
        let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
        apply extras
        intro primeLaw rest
        apply rest
        intro productLaw rest
        apply rest
        intro powerLaw rest
        apply rest
        intro bounded rest
        apply rest
        intro powerTotal rest
        apply rest
        intro primeSmall primeMul
        exact bad ((minSqPropDivValue laws n k pk dk no (some d) H).1)
      · constructor
        ·
          let : Decidable (d*d∣n) := cleanDvdDec _ _
          apply Decidable.byContradiction
          intro bad
          apply Replay.exportedNegative
          intro base extras
          apply base
          intro candidate rest
          apply rest
          intro start rest
          apply rest
          intro transfer rest
          apply rest
          intro promote rest
          apply rest
          intro strip rest
          apply rest
          intro stop rest
          apply rest
          intro nonunit rest
          apply rest
          intro quot rest
          apply rest
          intro two primeDvd
          let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
          apply extras
          intro primeLaw rest
          apply rest
          intro productLaw rest
          apply rest
          intro powerLaw rest
          apply rest
          intro bounded rest
          apply rest
          intro powerTotal rest
          apply rest
          intro primeSmall primeMul
          exact bad ((minSqPropDivValue laws n k pk dk no (some d) H).2.1)
        · intro p hp hd
          apply Decidable.byContradiction
          intro bad
          apply Replay.exportedNegative
          intro base extras
          apply base
          intro candidate rest
          apply rest
          intro start rest
          apply rest
          intro transfer rest
          apply rest
          intro promote rest
          apply rest
          intro strip rest
          apply rest
          intro stop rest
          apply rest
          intro nonunit rest
          apply rest
          intro quot rest
          apply rest
          intro two primeDvd
          let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
          apply extras
          intro primeLaw rest
          apply rest
          intro productLaw rest
          apply rest
          intro powerLaw rest
          apply rest
          intro bounded rest
          apply rest
          intro powerTotal rest
          apply rest
          intro primeSmall primeMul
          exact bad ((minSqPropDivValue laws n k pk dk no (some d) H).2.2 p hp hd)

theorem digits_exact_prime : ∀ {n d : Nat}, Peanlib.ScopeListSum.cleanMinSqFac n=some d→Peanlib.ScopeListSum.CleanNatPrime d := by
  intro n d h
  let : Decidable (CleanNatPrime d) := Peanlib.FactorizationView.primeDecision d
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro base extras
  apply base
  intro candidate rest
  apply rest
  intro start rest
  apply rest
  intro transfer rest
  apply rest
  intro promote rest
  apply rest
  intro strip rest
  apply rest
  intro stop rest
  apply rest
  intro nonunit rest
  apply rest
  intro quot rest
  apply rest
  intro two primeDvd
  let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
  apply extras
  intro primeLaw rest
  apply rest
  intro productLaw rest
  apply rest
  intro powerLaw rest
  apply rest
  intro bounded rest
  apply rest
  intro powerTotal rest
  apply rest
  intro primeSmall primeMul
  exact bad (minSqPrimeValue laws n d h)

theorem digits_exact_dvd : ∀ {n d : Nat}, Peanlib.ScopeListSum.cleanMinSqFac n=some d→d*d∣n := by
  intro n d h
  let : Decidable (d*d∣n) := cleanDvdDec _ _
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro base extras
  apply base
  intro candidate rest
  apply rest
  intro start rest
  apply rest
  intro transfer rest
  apply rest
  intro promote rest
  apply rest
  intro strip rest
  apply rest
  intro stop rest
  apply rest
  intro nonunit rest
  apply rest
  intro quot rest
  apply rest
  intro two primeDvd
  let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
  apply extras
  intro primeLaw rest
  apply rest
  intro productLaw rest
  apply rest
  intro powerLaw rest
  apply rest
  intro bounded rest
  apply rest
  intro powerTotal rest
  apply rest
  intro primeSmall primeMul
  exact bad (minSqDvdValue laws n d h)

theorem digits_exact_le : ∀ {n d : Nat}, Peanlib.ScopeListSum.cleanMinSqFac n=some d→∀ {m : Nat},2≤m→m*m∣n→d≤m := by
  intro n d h m hm hd
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro base extras
  apply base
  intro candidate rest
  apply rest
  intro start rest
  apply rest
  intro transfer rest
  apply rest
  intro promote rest
  apply rest
  intro strip rest
  apply rest
  intro stop rest
  apply rest
  intro nonunit rest
  apply rest
  intro quot rest
  apply rest
  intro two primeDvd
  let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
  apply extras
  intro primeLaw rest
  apply rest
  intro productLaw rest
  apply rest
  intro powerLaw rest
  apply rest
  intro bounded rest
  apply rest
  intro powerTotal rest
  apply rest
  intro primeSmall primeMul
  exact bad (minSqLeValue laws bounded n d m h hm hd)

theorem digits_exact_primepow : ∀ {n : Nat}, Peanlib.ScopeListSum.cleanSquarefree n ∧ Peanlib.ScopeListSum.CleanPrimePow n ↔ Peanlib.ScopeListSum.CleanNatPrime n := by
  intro n
  constructor
  · intro h
    let : Decidable (CleanNatPrime n) := Peanlib.FactorizationView.primeDecision n
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro base extras
    apply base
    intro candidate rest
    apply rest
    intro start rest
    apply rest
    intro transfer rest
    apply rest
    intro promote rest
    apply rest
    intro strip rest
    apply rest
    intro stop rest
    apply rest
    intro nonunit rest
    apply rest
    intro quot rest
    apply rest
    intro two primeDvd
    let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
    apply extras
    intro primeLaw rest
    apply rest
    intro productLaw rest
    apply rest
    intro powerLaw rest
    apply rest
    intro bounded rest
    apply rest
    intro powerTotal rest
    apply rest
    intro primeSmall primeMul
    exact bad ((sqPrimePowPrime laws primeLaw powerTotal powerLaw primeMul n).mp h)
  · intro hp
    constructor
    ·
      let : Decidable (cleanSquarefree n) := cleanSquarefreeDec n
      apply Decidable.byContradiction
      intro bad
      apply Replay.exportedNegative
      intro base extras
      apply base
      intro candidate rest
      apply rest
      intro start rest
      apply rest
      intro transfer rest
      apply rest
      intro promote rest
      apply rest
      intro strip rest
      apply rest
      intro stop rest
      apply rest
      intro nonunit rest
      apply rest
      intro quot rest
      apply rest
      intro two primeDvd
      let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
      apply extras
      intro primeLaw rest
      apply rest
      intro productLaw rest
      apply rest
      intro powerLaw rest
      apply rest
      intro bounded rest
      apply rest
      intro powerTotal rest
      apply rest
      intro primeSmall primeMul
      exact bad (((sqPrimePowPrime laws primeLaw powerTotal powerLaw primeMul n).mpr hp).1)
    · have pGraph := sqPrimeGraphValue n hp
      have pval := (Peanlib.Compare.nPrimeIff n).mp pGraph
      refine ⟨n,1,⟨Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ _) pval.1),hp.not_isUnit,?_⟩,Nat.zero_lt_succ _,sqPowOne n⟩
      intro a b hd
      let : Decidable (n∣a) := cleanDvdDec n a
      let : Decidable (n∣b) := cleanDvdDec n b
      apply Decidable.byContradiction
      intro bad
      apply Replay.exportedNegative
      intro base extras
      apply base
      intro candidate rest
      apply rest
      intro start rest
      apply rest
      intro transfer rest
      apply rest
      intro promote rest
      apply rest
      intro strip rest
      apply rest
      intro stop rest
      apply rest
      intro nonunit rest
      apply rest
      intro quot rest
      apply rest
      intro two primeDvd
      let laws : SqLaws := ⟨candidate,start,transfer,promote,strip,stop,nonunit,quot,two,primeDvd⟩
      apply extras
      intro primeLaw rest
      apply rest
      intro productLaw rest
      apply rest
      intro powerLaw rest
      apply rest
      intro bounded rest
      apply rest
      intro powerTotal rest
      apply rest
      intro primeSmall primeMul
      exact bad ((factorToGenericPrime primeMul n hp).2.2 a b hd)

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.digits_exact_prop
#print axioms Peanlib.ScopeListSum.digits_exact_aux
#print axioms Peanlib.ScopeListSum.digits_exact_strip
#print axioms Peanlib.ScopeListSum.digits_exact_prime
#print axioms Peanlib.ScopeListSum.digits_exact_dvd
#print axioms Peanlib.ScopeListSum.digits_exact_le
#print axioms Peanlib.ScopeListSum.digits_exact_primepow
