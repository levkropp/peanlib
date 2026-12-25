import GraphBridge
import Mathlib.Data.Nat.Digits.Lemmas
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
open Peanlib.Compare

theorem residueSelfClean (b : Nat) : b%b=0 := by
  cases b with
  | zero => rfl
  | succ b =>
    have bp := Nat.succ_pos b
    have H : (b+1)*1+0=b+1 := (Nat.add_zero _).trans (Nat.mul_one _)
    exact (Peanlib.Compare.splitUnique (Nat.mod_lt _ bp) bp ((Peanlib.Compare.splitNat bp (b+1)).trans H.symm)).2

theorem hornerZeroHead (l : List Nat) : hornerNat 0 l=l.head! := by
  cases l with
  | nil => rfl
  | cons d l =>
    change d+0*hornerNat 0 l=d
    exact (congrArg (Nat.add d) (Nat.zero_mul _)).trans (Nat.add_zero d)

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

theorem hornerOneSum (l : List Nat) : hornerNat 1 l=sumNat l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    change d+1*hornerNat 1 l=d+sumNat l
    exact congrArg (Nat.add d) ((Nat.one_mul _).trans ih)

-- This is the native representation interpretation, not the new modular theorem.
-- Nat.ofDigits_digits is independently PA-certified in the existing repository.
theorem digitsInverseNative (b n : Nat) : hornerNat b (cleanDigits b n)=n := by
  cases b with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact Nat.add_zero _
  | succ b =>
    cases b with
    | zero =>
      induction n with
      | zero => rfl
      | succ n ih =>
        change 1+1*hornerNat 1 (cleanDigits 1 n)=n+1
        exact (congrArg (Nat.add 1) ((Nat.one_mul _).trans ih)).trans (Nat.add_comm 1 n)
    | succ b =>
      induction n using Nat.strongRecOn with
      | ind n ih =>
        cases n with
        | zero => rw [cleanDigitsZero]; rfl
        | succ n =>
          rw [cleanDigitsStepEq (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b))) (Nat.succ_pos n)]
          change (n+1)%(b+2)+(b+2)*hornerNat (b+2) (cleanDigits (b+2) ((n+1)/(b+2)))=n+1
          have H := ih _ (digitDecrease (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b))) (Nat.succ_pos n))
          rw [H,Nat.add_comm]
          exact splitNat (Nat.succ_pos (b+1)) (n+1)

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

abbrev HornerBoundLaw := ∀ a c d e l p x y : Nat,
  Cell a c 0 0 → Cell d e 0 1 → Cell a c l x → Cell d e l y →
  Joint2Bound (hStep p) (fun x _=>x*p) a c d e l p → NLt x y

theorem hornerBoundValue (app : AppendLaw) (bound : HornerBoundLaw)
  (p : Nat) (l : List Nat) (hl : ∀ x ∈ l, x<p) :
    hornerNat p l < Nat.pow p l.length := by
  apply Decidable.byContradiction
  intro bad
  let f := hornerScan p l 0
  let g := fun i=>Nat.pow p i
  let δ := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a c d e tf tg
  have step := joint2BoundLaw (F:=hStep p) (G:=fun x _=>x*p) (m:=p) (δ:=δ) tf tg
    (fun _ _=>rfl) (fun _ _=>rfl) (fun i hi=>hl _ (readReverseMem l i hi))
  have result := (nLtIff _ _).mp (bound a c d e l.length p (f l.length) (g l.length)
    (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step)
  exact bad (Eq.mp (congrArg (fun x=>x<Nat.pow p l.length) (hornerScanEnd p l)) result)

end Peanlib.ScopeListSum
namespace Peanlib.ScopeListSum

abbrev PowerGraphPA (p n x : Nat) := NEx fun a => NEx fun c =>
  NPair (Cell a c 0 1)
    (NPair (∀ i y, NLt i n → Cell a c i y → Cell a c (i+1) (y*p)) (Cell a c n x))

abbrev PowerMonoLaw := ∀ p n m x y : Nat, NLt 0 p → NLe n m →
  PowerGraphPA p n x → PowerGraphPA p m y → NLe x y

theorem powGraphPA (app : AppendLaw) (p n : Nat) : PowerGraphPA p n (Nat.pow p n) := by
  intro no
  apply tableExists app (fun i=>Nat.pow p i) (n+1)
  intro a na
  apply na
  intro c tf
  apply no a
  intro nc
  apply nc c
  intro reject
  apply reject (firstCell tf)
  intro reject'
  have step : ∀ i x, NLt i n → Cell a c i x → Cell a c (i+1) (x*p) := by
    intro i x hi hx
    have il := (nLtIff _ _).mp hi
    have old := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
    have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
    exact Eq.mpr (congrArg (fun z=>Cell a c (i+1) (z*p)) (cellUnique hx (tf i old))) (tf (i+1) fresh)
  exact reject' step (lastCell tf)

theorem takeDropList (i : Nat) (l : List Nat) : l.take i ++ l.drop i=l := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons x l => exact congrArg (List.cons x) (ih l)

theorem takeLe (i : Nat) (l : List Nat) : (l.take i).length≤i := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    cases l with
    | nil => exact Nat.zero_le _
    | cons x l => exact Nat.succ_le_succ (ih l)

theorem takeExact (i : Nat) (l : List Nat) (h : i≤l.length) : (l.take i).length=i := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    cases l with
    | nil => exact False.elim (Nat.not_succ_le_zero _ h)
    | cons x l => exact congrArg Nat.succ (ih l (Nat.le_of_succ_le_succ h))

theorem dropNilLe (i : Nat) (l : List Nat) (h : l.length≤i) : l.drop i=[] := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons x l => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons x l => exact ih l (Nat.le_of_succ_le_succ h)

theorem takeMem (i : Nat) (l : List Nat) {x : Nat} (h : x∈l.take i) : x∈l := by
  induction i generalizing l with
  | zero => cases h
  | succ i ih =>
    cases l with
    | nil => cases h
    | cons a l =>
      cases h with
      | head => exact List.Mem.head _
      | tail _ h => exact List.Mem.tail a (ih l h)

theorem appendNilClean (l : List Nat) : l++[]=l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (List.cons x) ih

abbrev DigitSplitLaw := ∀ pow pref suff n q r : Nat, NLt pref pow →
    pref+pow*suff=n → QGraphPA n pow q → RGraphPA n pow r →
    NPair (q=suff) (r=pref)

theorem digitSplitValue (app : AppendLaw) (aff : AffineLaw) (bound : HornerBoundLaw)
    (mono : PowerMonoLaw) (split : DigitSplitLaw) (p i : Nat) (l : List Nat)
    (hp : 0<p) (hl : ∀ x∈l, x<p) :
    hornerNat p l / Nat.pow p i = hornerNat p (l.drop i) ∧
    hornerNat p l % Nat.pow p i = hornerNat p (l.take i) := by
  let pref := l.take i
  let suff := l.drop i
  let pow := Nat.pow p i
  have per : hornerNat p pref < Nat.pow p pref.length :=
    hornerBoundValue app bound p pref (fun _ h=>hl _ (takeMem i l h))
  have ple : Nat.pow p pref.length≤pow := (nLeIff _ _).mp
    (mono p pref.length i _ _ ((nLtIff _ _).mpr hp) ((nLeIff _ _).mpr (takeLe i l)) (powGraphPA app _ _) (powGraphPA app _ _))
  have lim : hornerNat p pref < pow := Nat.lt_of_lt_of_le per ple
  have a := affineValue app aff p pref suff
  have decom : hornerNat p pref+pow*hornerNat p suff=hornerNat p l := by
    cases Nat.le_total i l.length with
    | inl h =>
      have e : pref.length=i := takeExact i l h
      exact (Eq.mp (congrArg (fun t=>hornerNat p (pref++suff)=hornerNat p pref+Nat.pow p t*hornerNat p suff) e) a).symm.trans (congrArg (hornerNat p) (takeDropList i l))
    | inr h =>
      have e : suff=[] := dropNilLe i l h
      have eqs : pref++suff=pref := Eq.mpr (congrArg (fun r=>pref++r=pref) e) (appendNilClean pref)
      have eqn : pref=l := eqs.symm.trans (takeDropList i l)
      have e0 : hornerNat p suff=0 := congrArg (hornerNat p) e
      exact (Eq.mpr (congrArg (fun t=>hornerNat p pref+pow*t=hornerNat p pref) e0) ((congrArg (fun t=>hornerNat p pref+t) (Nat.mul_zero pow)).trans (Nat.add_zero _))).trans (congrArg (hornerNat p) eqn)
  apply Decidable.byContradiction
  intro bad
  apply split pow (hornerNat p pref) (hornerNat p suff) (hornerNat p l) (hornerNat p l/pow) (hornerNat p l%pow) ((nLtIff _ _).mpr lim) decom (quotGraphPA _ _) (remGraphPA _ _)
  intro a b
  exact bad ⟨a,b⟩

end Peanlib.ScopeListSum



namespace Peanlib.ScopeListSum

theorem hornerInjectValue (app : AppendLaw) (aff : AffineLaw) (bound : HornerBoundLaw)
    (mono : PowerMonoLaw) (split : DigitSplitLaw) (b : Nat) (hb : 1<b)
    (l r : List Nat) (hlen : l.length=r.length)
    (hl : ∀ x∈l, x<b) (hr : ∀ x∈r, x<b) (h : hornerNat b l=hornerNat b r) : l=r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons y r => exact False.elim (Nat.noConfusion hlen)
  | cons x l ih =>
    cases r with
    | nil => exact False.elim (Nat.noConfusion hlen)
    | cons y r =>
      have bp : 0<b := Nat.lt_trans (Nat.zero_lt_succ _) hb
      have a := digitSplitValue app aff bound mono split b 1 (x::l) bp hl
      have c := digitSplitValue app aff bound mono split b 1 (y::r) bp hr
      have ex := (hornerSingleton b x).symm.trans (a.2.symm.trans ((congrArg (fun t=>t%Nat.pow b 1) h).trans
        (c.2.trans (hornerSingleton b y))))
      have et := a.1.symm.trans ((congrArg (fun t=>t/Nat.pow b 1) h).trans c.1)
      exact congrArg₂ List.cons ex (ih r (Nat.succ.inj hlen) (fun t ht=>hl t (List.Mem.tail x ht))
        (fun t ht=>hr t (List.Mem.tail y ht)) et)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
open Peanlib.Compare
theorem divDivPositive (n a b : Nat) (ha : 0<a) (hb : 0<b) :
    (n/a)/b = n/(a*b) := by
  let q := n/a/b
  let r := a*((n/a)%b)+n%a
  have rb : r < a*b := by
    unfold r
    have h := Nat.add_lt_add_left (Nat.mod_lt n ha) (a*((n/a)%b))
    have h' : a*((n/a)%b)+a ≤ a*b := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left a (Nat.mod_lt (n/a) hb)
    exact Nat.lt_of_lt_of_le h h'
  have E : (a*b)*q+r=n := calc
    (a*b)*q+r = a*(b*q+(n/a)%b)+n%a := by
      unfold q r
      rw [Nat.mul_add,mulAssoc,Nat.add_assoc]
    _ = a*(n/a)+n%a := congrArg (fun t=>a*t+n%a) (splitNat hb (n/a))
    _ = n := splitNat ha n
  have hpos : 0<a*b := Nat.mul_pos ha hb
  exact (splitUnique rb (Nat.mod_lt n hpos) (E.trans (splitNat hpos n).symm)).1

theorem divOneClean (n : Nat) : n/1=n := by
  have h := splitNat (Nat.succ_pos 0) n
  have mr : n%1=0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos 0)))
  rw [Nat.one_mul,mr,Nat.add_zero] at h
  exact h

theorem quotientPow (b n i : Nat) (hb : 0<b) :
    quotientScan b n i = n/(Nat.pow b i) := by
  induction i with
  | zero => exact (divOneClean n).symm
  | succ i ih =>
    change quotientScan b n i / b = n/(Nat.pow b i*b)
    rw [ih]
    exact divDivPositive n _ _ (Nat.pow_pos hb) hb

theorem quotientLive (b n i : Nat) (hb : 2≤b) (hi : i<(cleanDigits b n).length) :
    0<quotientScan b n i := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    cases n with
    | zero => rw [cleanDigitsZero] at hi; exact False.elim (Nat.not_lt_zero _ hi)
    | succ n =>
      cases i with
      | zero => exact Nat.succ_pos _
      | succ i =>
        rw [cleanDigitsStepEq hb (Nat.succ_pos n)] at hi
        rw [quotientShift]
        exact ih _ (digitDecrease hb (Nat.succ_pos n)) _ (Nat.lt_of_succ_lt_succ hi)

abbrev DigitLengthPA (b n l : Nat) :=
  nPair (b=0 → nPair (n=0 → l=0) (n≠0 → l=1))
  (nPair (b=1 → l=n)
    (nle 2 b → nPair (n=0 → l=0)
    (nPair (∀ p, nTrace (fun _ x=>x*b) l p → nle (n+1) p)
      (n≠0 → nPair (nle 1 l) (∀ k p, k+1=l → nTrace (fun _ x=>x*b) k p → nle p n)))))

theorem unaryDigitsLength (n : Nat) : (cleanDigits 1 n).length=n := by
  change (List.replicate n 1).length=n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem digitLengthGraph (total : ∀ a n, nEx (nTrace (fun _ x=>x*a) n))
    (b n : Nat) : DigitLengthPA b n (cleanDigits b n).length := by
  intro deny
  apply deny
  · intro e
    cases e
    intro deny'
    apply deny'
    · intro h; cases h; rfl
    · intro h
      cases n with
      | zero => exact False.elim (h rfl)
      | succ n => rfl
  · intro deny'
    apply deny'
    · intro e; cases e; exact unaryDigitsLength n
    · intro hr deny''
      have hb : 2≤b := (nleIff _ _).mp hr
      have bp : 0<b := Nat.lt_trans (Nat.zero_lt_succ _) (Nat.lt_of_succ_le hb)
      apply deny''
      · intro e; cases e; rw [cleanDigitsZero]; rfl
      · intro deny'''
        apply deny'''
        · intro p hp
          have e := (nPowerIff total b (cleanDigits b n).length p).mp hp
          change p = Nat.pow b (cleanDigits b n).length at e
          have ep : 0<p := e.symm ▸ Nat.pow_pos bp
          have h := quotientEnd b n hb
          rw [quotientPow b n _ bp, ← e] at h
          have u := divUpper n ep
          rw [h,Nat.zero_add,Nat.mul_one] at u
          exact (nltIff _ _).mpr u
        · intro nz deny''''
          have hn := Nat.pos_of_ne_zero nz
          apply deny''''
          · apply (nltIff _ _).mpr
            rw [cleanDigitsStepEq hb hn]
            exact Nat.succ_pos _
          · intro k p ek hp
            have e := (nPowerIff total b k p).mp hp
            change p = Nat.pow b k at e
            have h := quotientLive b n k hb (ek ▸ Nat.lt_succ_self k)
            rw [quotientPow b n k bp, ← e] at h
            apply (nleIff _ _).mpr
            have v := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
            rw [Nat.mul_one] at v
            exact Nat.le_trans v (divLower n p)


end Peanlib.ScopeListSum
namespace Peanlib.ScopeListSum
open Peanlib.Compare
theorem combinedBound : ∀ {b : Nat} {l : List Nat}, 1 < b → (∀ x ∈ l, x < b) → Peanlib.ScopeListSum.hornerNat b l < Nat.pow b l.length := by
  intro b l _hb hl
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro unused0 rem0
  apply rem0
  intro cert rest
  apply cert
  intro app claim
  let f := hornerScan b l 0
  let g := fun i=>Nat.pow b i
  let δ := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a c d e tf tg
  have step := joint2BoundLaw (F:=hStep b) (G:=fun x _=>x*b) (m:=b) (δ:=δ) tf tg (fun _ _=>rfl) (fun _ _=>rfl) (fun i hi=>hl _ (readReverseMem l i hi))
  have result := (nLtIff _ _).mp (claim a c d e l.length b (f l.length) (g l.length) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step)
  exact bad (hornerScanEnd b l ▸ result)

theorem combinedInject : ∀ {b : Nat}, 1<b → ∀ {l r : List Nat}, l.length=r.length → (∀ x∈l,x<b) → (∀ x∈r,x<b) → Peanlib.ScopeListSum.hornerNat b l=Peanlib.ScopeListSum.hornerNat b r → l=r := by
  intro b hb l r hlen hl hr h
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro unused0 rem0
  apply rem0
  intro unused1 rem1
  apply rem1
  intro cert rest
  apply cert
  intro app laws
  apply laws
  intro aff rest
  apply rest
  intro bound rest
  apply rest
  intro mono split
  exact bad (hornerInjectValue app aff bound mono split b hb l r hlen hl hr h)

theorem combinedInverse : ∀ (b n : Nat), Peanlib.ScopeListSum.hornerNat b (Peanlib.ScopeListSum.cleanDigits b n)=n := by
  intro b n
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro unused0 rem0
  apply rem0
  intro unused1 rem1
  apply rem1
  intro unused2 rem2
  apply rem2
  intro cert rest
  apply cert
  intro app laws
  apply laws
  intro trace rest
  apply rest
  intro unary zeroCase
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

theorem combinedDigitBound : ∀ {b m d : Nat}, 1<b → d∈Peanlib.ScopeListSum.cleanDigits b m → d<b := by
  intro b m d hb hd
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro unused0 rem0
  apply rem0
  intro unused1 rem1
  apply rem1
  intro unused2 rem2
  apply rem2
  intro unused3 rem3
  apply rem3
  intro cert rest
  apply cert
  intro app claim
  exact bad (digitBoundValue app claim hb hd)

theorem combinedAppendZero : ∀ {b k : Nat} (l : List Nat), Peanlib.ScopeListSum.hornerNat b (l++List.replicate k 0) = Peanlib.ScopeListSum.hornerNat b l := by
  intro b k l
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro unused0 rem0
  apply rem0
  intro unused1 rem1
  apply rem1
  intro unused2 rem2
  apply rem2
  intro unused3 rem3
  apply rem3
  intro unused4 rem4
  apply rem4
  intro cert rest
  apply cert
  intro app both
  apply both
  intro zero offset
  exact bad (zeroOffsetValue app offset b l (List.replicate k 0) (replicateZeroValue app zero b k))

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
open Peanlib.Compare

theorem combinedLengthLe {b k : Nat} (hb : 1<b) (n : Nat) (H : n<Nat.pow b k) : (cleanDigits b n).length≤k := by
  apply (nleIff _ _).mp
  intro deny
  apply Replay.exportedNegative
  intro power rest0
  apply rest0
  intro bound rest1; apply rest1
  intro inject rest2; apply rest2
  intro inverse rest3; apply rest3
  intro digitsBound rest4; apply rest4
  intro appendZero len
  exact len b n (cleanDigits b n).length k (Nat.pow b k) ((nleIff _ _).mpr hb)
    (digitLengthGraph power b n) ((nPowerIff power b k (Nat.pow b k)).mpr rfl)
    (fun fwd rev=>rev ((nltIff _ _).mpr H) deny)

def paddedDigits (b l n : Nat) : List Nat := cleanDigits b n ++ List.replicate (l-(cleanDigits b n).length) 0
abbrev DigitRange (b l : Nat) (xs : List Nat) := xs.length=l ∧ ∀ x∈xs, x<b
abbrev NumberRange (b l n : Nat) := n<Nat.pow b l

theorem appendLengthClean (xs ys : List Nat) : (xs++ys).length=xs.length+ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem replicateLengthClean (k x : Nat) : (List.replicate k x).length=k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem memAppendCases (x : Nat) (xs ys : List Nat) (H : x∈xs++ys) : x∈xs ∨ x∈ys := by
  induction xs with
  | nil => exact Or.inr H
  | cons a l ih =>
    cases H with
    | head _ => exact Or.inl (.head l)
    | tail _ ht =>
      cases ih ht with
      | inl h => exact Or.inl (.tail _ h)
      | inr h => exact Or.inr h

theorem zeroMember (x k : Nat) (H : x∈List.replicate k 0) : x=0 := by
  induction k with
  | zero => cases H
  | succ k ih =>
    cases H with
    | head _ => rfl
    | tail _ h => exact ih h

theorem paddedBound {b n : Nat} (hb : 1<b) (l x : Nat) (H : x∈paddedDigits b l n) : x<b := by
  cases memAppendCases x (cleanDigits b n) (List.replicate (l-(cleanDigits b n).length) 0) H with
  | inl hd => exact combinedDigitBound hb hd
  | inr hz => exact (zeroMember x _ hz).symm ▸ Nat.lt_trans (Nat.zero_lt_succ _) hb

theorem paddedLength {b l n : Nat} (hb : 1<b) (H : NumberRange b l n) : (paddedDigits b l n).length=l := by
  have Q := combinedLengthLe hb n H
  unfold paddedDigits
  exact (appendLengthClean _ _).trans ((congrArg (Nat.add _) (replicateLengthClean _ _)).trans (Peanlib.Compare.addSub Q))

theorem sumZeroPad (xs : List Nat) (k : Nat) : sumNat (xs++List.replicate k 0)=sumNat xs := by
  have hz : sumNat (List.replicate k 0)=0 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (Nat.zero_add _).trans ih
  induction xs with
  | nil => exact hz
  | cons x xs ih => exact congrArg (Nat.add x) ih

end Peanlib.ScopeListSum



namespace Peanlib.DigitSetExact
open Peanlib.ScopeListSum Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem exactMapsOf : ∀ {b : Nat}, 1<b → ∀ l : Nat, ∀ {L : List Nat}, DigitRange b l L → NumberRange b l (hornerNat b L) := by
  intro b hb l L H
  exact H.1 ▸ combinedBound hb H.2

theorem exactAppendBound : ∀ {n b : Nat}, 1<b → ∀ l i : Nat, i∈paddedDigits b l n → i<b := by
  intro n b hb l i H
  cases memAppendCases i (cleanDigits b n) (List.replicate (l-(cleanDigits b n).length) 0) H with
  | inl hd => exact combinedDigitBound hb hd
  | inr hz => exact (zeroMember i _ hz).symm ▸ Nat.lt_trans (Nat.zero_lt_succ _) hb

theorem exactMapsDigits : ∀ {b : Nat}, 1<b → ∀ l : Nat, ∀ {n : Nat}, NumberRange b l n → DigitRange b l (paddedDigits b l n) := by
  intro b hb l n H
  have Q := combinedLengthLe hb n H
  refine ⟨?_,fun x hx=>paddedBound hb l x hx⟩
  unfold paddedDigits
  exact (appendLengthClean _ _).trans ((congrArg (Nat.add _) (replicateLengthClean _ _)).trans (Peanlib.Compare.addSub Q))

theorem exactInjOf : ∀ {b : Nat}, 1<b → ∀ l : Nat, ∀ {x : List Nat}, DigitRange b l x → ∀ {y : List Nat}, DigitRange b l y → hornerNat b x=hornerNat b y → x=y := by
  intro b hb l x hx y hy H
  exact combinedInject hb (hx.1.trans hy.1.symm) hx.2 hy.2 H

theorem exactInv : ∀ {b : Nat}, 1<b → ∀ l : Nat, (∀ {L : List Nat}, DigitRange b l L → paddedDigits b l (hornerNat b L)=L) ∧ (∀ {n : Nat}, NumberRange b l n → hornerNat b (paddedDigits b l n)=n) := by
  intro b hb l
  constructor
  · intro L HL
    have T := exactMapsDigits hb l (exactMapsOf hb l HL)
    apply combinedInject hb (T.1.trans HL.1.symm) T.2 HL.2
    exact (combinedAppendZero (cleanDigits b (hornerNat b L))).trans (combinedInverse b (hornerNat b L))
  · intro n H
    exact (combinedAppendZero (cleanDigits b n)).trans (combinedInverse b n)

theorem exactBijOf : ∀ {b : Nat}, 1<b → ∀ l : Nat, (∀ {L : List Nat}, DigitRange b l L → NumberRange b l (hornerNat b L)) ∧ (∀ {x : List Nat}, DigitRange b l x → ∀ {y : List Nat}, DigitRange b l y → hornerNat b x=hornerNat b y → x=y) ∧ (∀ {n : Nat}, NumberRange b l n → ∃ L : List Nat, DigitRange b l L ∧ hornerNat b L=n) := by
  intro b hb l
  refine ⟨exactMapsOf hb l,exactInjOf hb l,?_⟩
  intro n h
  exact ⟨paddedDigits b l n,exactMapsDigits hb l h,(combinedAppendZero (cleanDigits b n)).trans (combinedInverse b n)⟩

theorem exactBijDigits : ∀ {b : Nat}, 1<b → ∀ l : Nat, (∀ {n : Nat}, NumberRange b l n → DigitRange b l (paddedDigits b l n)) ∧ (∀ {x : Nat}, NumberRange b l x → ∀ {y : Nat}, NumberRange b l y → paddedDigits b l x=paddedDigits b l y → x=y) ∧ (∀ {L : List Nat}, DigitRange b l L → ∃ n : Nat, NumberRange b l n ∧ paddedDigits b l n=L) := by
  intro b hb l
  refine ⟨exactMapsDigits hb l,?_,?_⟩
  · intro x hx y hy H
    have X : hornerNat b (paddedDigits b l x)=x := (combinedAppendZero (cleanDigits b x)).trans (combinedInverse b x)
    have Y : hornerNat b (paddedDigits b l y)=y := (combinedAppendZero (cleanDigits b y)).trans (combinedInverse b y)
    exact X.symm.trans ((congrArg (hornerNat b) H).trans Y)
  · intro L HL
    exact ⟨hornerNat b L,exactMapsOf hb l HL,(exactInv hb l).1 HL⟩

theorem exactSum : ∀ {b : Nat}, 1<b → ∀ {l : Nat} {L : List Nat}, DigitRange b l L → sumNat (cleanDigits b (hornerNat b L))=sumNat L := by
  intro b hb l L HL
  have T := exactMapsDigits hb l (exactMapsOf hb l HL)
  have E : paddedDigits b l (hornerNat b L)=L := by
    apply combinedInject hb (T.1.trans HL.1.symm) T.2 HL.2
    exact (combinedAppendZero (cleanDigits b (hornerNat b L))).trans (combinedInverse b (hornerNat b L))
  exact (sumZeroPad (cleanDigits b (hornerNat b L)) (l-(cleanDigits b (hornerNat b L)).length)).symm.trans (congrArg sumNat E)
end Peanlib.DigitSetExact
#print axioms Peanlib.DigitSetExact.exactMapsOf
#print axioms Peanlib.DigitSetExact.exactAppendBound
#print axioms Peanlib.DigitSetExact.exactMapsDigits
#print axioms Peanlib.DigitSetExact.exactInjOf
#print axioms Peanlib.DigitSetExact.exactInv
#print axioms Peanlib.DigitSetExact.exactBijOf
#print axioms Peanlib.DigitSetExact.exactBijDigits
#print axioms Peanlib.DigitSetExact.exactSum
