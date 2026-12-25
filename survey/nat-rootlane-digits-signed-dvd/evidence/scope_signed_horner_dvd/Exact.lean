import GraphBridge
import Mathlib.Data.Nat.Digits.Div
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

/- Axiom-free algebra for the difference of two naturals. The endpoint is
   Lean's Int with its usual addition, multiplication, order and natAbs. -/
namespace Peanis.Analysis.Difference
set_option backward.match.sparseCases false

abbrev value := Int.subNatNat

theorem pos (a : Nat) : value a 0 = Int.ofNat a :=
  Int.subNatNat_of_sub_eq_zero (Nat.zero_sub a)

theorem neg (a : Nat) : value 0 (a+1) = Int.negSucc a :=
  Int.subNatNat_of_sub_eq_succ rfl

theorem negative (a : Nat) : value 0 a = Int.negOfNat a := by
  cases a with
  | zero => rfl
  | succ n => exact neg n

theorem as_sub (a b : Nat) : value a b = (a : Int) - (b : Int) := by
  cases b with
  | zero => exact pos a
  | succ _ => rfl

theorem cancel (a b : Nat) : value (a+1) (b+1) = value a b := by
  unfold value Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem cancel_right (a b c : Nat) : value (a+c) (b+c) = value a b := by
  induction c with
  | zero => rfl
  | succ c ih => exact (cancel (a+c) (b+c)).trans ih

private theorem balance {P : Nat → Nat → Prop}
    (positive : ∀ a, P a 0) (negative : ∀ b, P 0 (b+1))
    (step : ∀ a b, P a b → P (a+1) (b+1)) : ∀ a b, P a b := by
  intro a
  induction a with
  | zero => intro b; cases b with
    | zero => exact positive 0
    | succ b => exact negative b
  | succ a ih => intro b; cases b with
    | zero => exact positive _
    | succ b => exact step _ _ (ih b)

theorem flip : ∀ a b, value b a = -value a b := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,negative]
    rfl
  · intro b
    rw [pos,neg]
    rfl
  · intro a b h
    rw [cancel,cancel,h]

private theorem addNat (c : Nat) : ∀ a b,
    value (a+c) b = value a b + Int.ofNat c := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,pos]
    rfl
  · intro b
    rw [neg,Nat.zero_add]
    rfl
  · intro a b h
    rw [Nat.succ_add,cancel,cancel,h]

private theorem subSucc (d : Nat) : ∀ a b,
    value a (b+(d+1)) = value a b + Int.negSucc d := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,Nat.zero_add]
    rfl
  · intro b
    rw [neg,Nat.succ_add,neg]
    rfl
  · intro a b h
    rw [Nat.succ_add,cancel,cancel,h]

theorem add (a b : Nat) : ∀ c d,
    value (a+c) (b+d) = value a b + value c d := by
  refine balance ?_ ?_ ?_
  · intro c
    rw [pos]
    exact addNat c a b
  · intro d
    rw [neg]
    exact subSucc d a b
  · intro c d h
    rw [Nat.add_succ,Nat.add_succ,cancel,cancel,h]

theorem scale (k : Nat) : ∀ a b,
    value (a*k) (b*k) = value a b * Int.ofNat k := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [Nat.zero_mul,pos,pos]
    rfl
  · intro b
    rw [Nat.zero_mul,neg,negative]
    rfl
  · intro a b h
    rw [Nat.succ_mul,Nat.succ_mul,cancel_right,cancel,h]

private theorem mulNeg (d : Nat) : ∀ a b,
    value (b*(d+1)) (a*(d+1)) = value a b * Int.negSucc d := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [Nat.zero_mul,pos,negative]
    rfl
  · intro b
    rw [Nat.zero_mul,neg,pos]
    rfl
  · intro a b h
    rw [Nat.succ_mul,Nat.succ_mul,cancel_right,cancel,h]

theorem mul (a b : Nat) : ∀ c d,
    value (a*c + b*d) (b*c + a*d) = value a b * value c d := by
  refine balance ?_ ?_ ?_
  · intro c
    rw [pos,Nat.mul_zero,Nat.mul_zero]
    exact scale c a b
  · intro d
    rw [neg,Nat.mul_zero,Nat.mul_zero,Nat.zero_add,Nat.zero_add]
    exact mulNeg d a b
  · intro c d h
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,
      Nat.add_add_add_comm (a*c) a, Nat.add_add_add_comm (b*c) b,
      Nat.add_comm b a,cancel_right,cancel,h]

theorem nonneg : ∀ a b, (value a b).NonNeg ↔ b ≤ a := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos]
    exact ⟨fun _ => Nat.zero_le _,fun _ => Int.NonNeg.mk a⟩
  · intro b
    rw [neg]
    exact ⟨(fun h => nomatch h),fun h => False.elim (Nat.not_succ_le_zero _ h)⟩
  · intro a b h
    rw [cancel]
    exact h.trans Nat.succ_le_succ_iff.symm

theorem le (a b c d : Nat) : value a b ≤ value c d ↔ a+d ≤ b+c := by
  change (value c d + -value a b).NonNeg ↔ _
  rw [← flip,← add,Nat.add_comm d a,Nat.add_comm c b]
  exact nonneg _ _

theorem eq (a b c d : Nat) : value a b = value c d ↔ a+d = b+c := by
  constructor
  · intro h
    have h₀ : value a b ≤ value a b := (le a b a b).mpr (Nat.le_of_eq (Nat.add_comm _ _))
    have hl : value a b ≤ value c d := h ▸ h₀
    have hr : value c d ≤ value a b := h ▸ h₀
    apply Nat.le_antisymm ((le _ _ _ _).mp hl)
    rw [Nat.add_comm b c,Nat.add_comm a d]
    exact (le _ _ _ _).mp hr
  · intro h
    have e := congrArg (fun u => value u (b+d)) h
    change value (a+d) (b+d) = value (b+c) (b+d) at e
    rw [cancel_right, Nat.add_comm b c, Nat.add_comm b d, cancel_right] at e
    exact e

theorem abs_le (r : Nat) : ∀ a b,
    (value a b).natAbs ≤ r ↔ a ≤ b+r ∧ b ≤ a+r := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,Nat.zero_add]
    exact ⟨fun h => ⟨h,Nat.zero_le _⟩,fun h => h.1⟩
  · intro b
    rw [neg,Nat.zero_add]
    exact ⟨fun h => ⟨Nat.zero_le _,h⟩,fun h => h.2⟩
  · intro a b h
    rw [cancel,Nat.succ_add,Nat.succ_add]
    exact h.trans (and_congr Nat.succ_le_succ_iff.symm Nat.succ_le_succ_iff.symm)

theorem abs_scale (x : Int) (t : Nat) : (x * (t : Int)).natAbs = x.natAbs * t := by
  cases x with
  | ofNat a => rfl
  | negSucc a =>
    change (-Int.ofNat ((a+1)*t)).natAbs = (a+1)*t
    exact Int.natAbs_neg _

end Peanis.Analysis.Difference


/-! Signed arithmetic for Peanlib. No new checker rules. Raw coordinates
represent p−n; the natural equation p*n=0 makes the pair canonical.
All graph predicates below are first-order arithmetic abbreviations.
The theorems in this file are Lean interpretation theorems, not PA certificates. -/
namespace Peanlib.SignedEncoding
open Peanis.Analysis
set_option genInjectivity false

structure Code where
  pos : Nat
  neg : Nat

def Normal (x : Code) : Prop := x.pos * x.neg = 0
def decode (x : Code) : Int := Difference.value x.pos x.neg
def encode : Int → Code
  | .ofNat n => ⟨n,0⟩
  | .negSucc n => ⟨0,n+1⟩

/-- Raw signed difference equality: no integer operation appears. -/
def Eqv (x y : Code) : Prop := x.pos + y.neg = x.neg + y.pos
def Le (x y : Code) : Prop := x.pos + y.neg ≤ x.neg + y.pos
def normalizeGraph (x y : Code) : Prop := Normal y ∧ Eqv x y
def rawNeg (x : Code) : Code := ⟨x.neg,x.pos⟩
def rawAdd (x y : Code) : Code := ⟨x.pos+y.pos,x.neg+y.neg⟩
def rawMul (x y : Code) : Code :=
  ⟨x.pos*y.pos+x.neg*y.neg,x.neg*y.pos+x.pos*y.neg⟩

def negGraph (x y : Code) : Prop := normalizeGraph (rawNeg x) y
def addGraph (x y z : Code) : Prop := normalizeGraph (rawAdd x y) z
def mulGraph (x y z : Code) : Prop := normalizeGraph (rawMul x y) z
def natAbsGraph (x : Code) (a : Nat) : Prop := Normal x ∧ x.pos+x.neg=a

theorem normal_split (p n : Nat) (h : p*n=0) : p=0 ∨ n=0 := by
  cases p with
  | zero => exact Or.inl rfl
  | succ p =>
    cases n with
    | zero => exact Or.inr rfl
    | succ n =>
      have hp : 0 < p.succ * n.succ := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      exact False.elim (Nat.not_lt_zero _ (h ▸ hp))

theorem encode_normal (z : Int) : Normal (encode z) := by
  cases z with
  | ofNat n => exact Nat.mul_zero n
  | negSucc n => exact Nat.zero_mul (n+1)

theorem decode_encode (z : Int) : decode (encode z) = z := by
  cases z with
  | ofNat n => exact Difference.pos n
  | negSucc n => exact Difference.neg n

theorem encode_decode (x : Code) (h : Normal x) : encode (decode x) = x := by
  rcases x with ⟨p,n⟩
  change p*n=0 at h
  rcases normal_split p n h with hp | hn
  · subst p
    cases n with
    | zero => rfl
    | succ n =>
      change encode (Difference.value 0 (n+1)) = _
      rw [Difference.neg]
      rfl
  · subst n
    change encode (Difference.value p 0) = _
    rw [Difference.pos]
    rfl

theorem eqv_iff (x y : Code) : Eqv x y ↔ decode x = decode y :=
  (Difference.eq _ _ _ _).symm

theorem le_iff (x y : Code) : Le x y ↔ decode x ≤ decode y :=
  (Difference.le _ _ _ _).symm

theorem rawNeg_correct (x : Code) : decode (rawNeg x) = -decode x :=
  Difference.flip _ _

theorem rawAdd_correct (x y : Code) : decode (rawAdd x y) = decode x + decode y :=
  Difference.add _ _ _ _

theorem rawMul_correct (x y : Code) : decode (rawMul x y) = decode x * decode y :=
  Difference.mul _ _ _ _

theorem normalizeGraph_iff (x y : Code) :
    normalizeGraph x y ↔ Normal y ∧ decode y = decode x := by
  constructor
  · intro h
    exact ⟨h.1, ((eqv_iff _ _).mp h.2).symm⟩
  · intro h
    exact ⟨h.1, (eqv_iff _ _).mpr h.2.symm⟩

theorem normal_unique {x y : Code} (hx : Normal x) (hy : Normal y) (he : Eqv x y) :
    x = y := by
  calc
    x = encode (decode x) := (encode_decode x hx).symm
    _ = encode (decode y) := congrArg encode ((eqv_iff _ _).mp he)
    _ = y := encode_decode y hy

theorem normalize_total (x : Code) : ∃ y : Code, normalizeGraph x y := by
  exact ⟨encode (decode x), (normalizeGraph_iff _ _).mpr
    ⟨encode_normal _, decode_encode _⟩⟩

theorem normalize_unique {x y z : Code} (hy : normalizeGraph x y) (hz : normalizeGraph x z) :
    y = z := by
  apply normal_unique hy.1 hz.1
  exact (eqv_iff _ _).mpr (((eqv_iff _ _).mp hy.2).symm.trans ((eqv_iff _ _).mp hz.2))

theorem negGraph_iff (x y : Code) :
    negGraph x y ↔ Normal y ∧ decode y = -decode x := by
  unfold negGraph
  refine (normalizeGraph_iff _ _).trans ?_
  exact ⟨fun h => ⟨h.1,h.2.trans (rawNeg_correct x)⟩,
    fun h => ⟨h.1,h.2.trans (rawNeg_correct x).symm⟩⟩

theorem addGraph_iff (x y z : Code) :
    addGraph x y z ↔ Normal z ∧ decode z = decode x + decode y := by
  unfold addGraph
  refine (normalizeGraph_iff _ _).trans ?_
  exact ⟨fun h => ⟨h.1,h.2.trans (rawAdd_correct x y)⟩,
    fun h => ⟨h.1,h.2.trans (rawAdd_correct x y).symm⟩⟩

theorem mulGraph_iff (x y z : Code) :
    mulGraph x y z ↔ Normal z ∧ decode z = decode x * decode y := by
  unfold mulGraph
  refine (normalizeGraph_iff _ _).trans ?_
  exact ⟨fun h => ⟨h.1,h.2.trans (rawMul_correct x y)⟩,
    fun h => ⟨h.1,h.2.trans (rawMul_correct x y).symm⟩⟩

theorem natAbs_correct (x : Code) (h : Normal x) :
    (decode x).natAbs = x.pos+x.neg := by
  rcases x with ⟨p,n⟩
  change p*n=0 at h
  rcases normal_split p n h with hp | hn
  · subst p
    cases n with
    | zero => rfl
    | succ n =>
      change (Difference.value 0 (n+1)).natAbs = 0+(n+1)
      rw [Difference.neg,Nat.zero_add]
      rfl
  · subst n
    change (Difference.value p 0).natAbs = p+0
    rw [Difference.pos,Nat.add_zero]
    rfl

theorem natAbsGraph_iff (x : Code) (a : Nat) :
    natAbsGraph x a ↔ Normal x ∧ (decode x).natAbs = a := by
  constructor
  · intro h
    exact ⟨h.1,(natAbs_correct x h.1).trans h.2⟩
  · intro h
    exact ⟨h.1,(natAbs_correct x h.1).symm.trans h.2⟩

/-- Exact (core Mathlib source type) ordinary interpretation of the
    signed_natabs_surjective PA task. No reference to Int.natAbs_surjective. -/
theorem natAbs_surjective_iff :
    (∀ a : Nat, ∃ p n : Nat, p*n=0 ∧ p+n=a) ↔
      Function.Surjective Int.natAbs := by
  constructor
  · intro h a
    obtain ⟨p,n,hn,he⟩ := h a
    exact ⟨decode ⟨p,n⟩, (natAbs_correct ⟨p,n⟩ hn).trans he⟩
  · intro h a
    obtain ⟨z,hz⟩ := h a
    let c := encode z
    have hc : Normal c := encode_normal z
    exact ⟨c.pos,c.neg,hc,(natAbs_correct c hc).symm.trans
      ((congrArg Int.natAbs (decode_encode z)).trans hz)⟩

/- Rational numerator representation reuses the checker’s existing [p,n,d]
   convention (denominator d+1), without gcd canonicalization or quotient
   assumptions. Equality is an explicit setoid relation by cross products. -/
structure QCode where
  num : Code
  denOffset : Nat
def QCode.den (q : QCode) : Nat := q.denOffset+1
def scaleRaw (x : Code) (d : Nat) : Code := ⟨x.pos*d,x.neg*d⟩
def qEq (x y : QCode) : Prop := Eqv (scaleRaw x.num y.den) (scaleRaw y.num x.den)
def qLe (x y : QCode) : Prop := Le (scaleRaw x.num y.den) (scaleRaw y.num x.den)
theorem scaleRaw_correct (x : Code) (d : Nat) : decode (scaleRaw x d) = decode x * (d : Int) :=
  Difference.scale _ _ _

theorem qEq_iff (x y : QCode) :
    qEq x y ↔ decode x.num * (y.den : Int) = decode y.num * (x.den : Int) := by
  unfold qEq
  refine (eqv_iff _ _).trans ?_
  exact ⟨fun h => (scaleRaw_correct x.num y.den).symm.trans
      (h.trans (scaleRaw_correct y.num x.den)),
    fun h => (scaleRaw_correct x.num y.den).trans
      (h.trans (scaleRaw_correct y.num x.den).symm)⟩

theorem qLe_iff (x y : QCode) :
    qLe x y ↔ decode x.num * (y.den : Int) ≤ decode y.num * (x.den : Int) := by
  unfold qLe
  refine (le_iff _ _).trans ?_
  constructor
  · intro h
    rw [scaleRaw_correct,scaleRaw_correct] at h
    exact h
  · intro h
    rw [scaleRaw_correct,scaleRaw_correct]
    exact h

end Peanlib.SignedEncoding



namespace Peanlib.SignedEncoding
def natCode (n : Nat) : Code := ⟨n,0⟩
theorem natCode_correct (n : Nat) : decode (natCode n) = (n : Int) :=
  Peanis.Analysis.Difference.pos n
theorem neg_correct (x : Code) {a : Int} (h : decode x = a) : decode (rawNeg x) = -a :=
  (rawNeg_correct x).trans (congrArg (fun z : Int => -z) h)
theorem add_correct (x y : Code) {a b : Int} (h : decode x = a) (k : decode y = b) :
    decode (rawAdd x y) = a + b :=
  (rawAdd_correct x y).trans ((congrArg (fun z : Int => z + decode y) h).trans (congrArg (fun z : Int => a+z) k))
theorem mul_correct (x y : Code) {a b : Int} (h : decode x = a) (k : decode y = b) :
    decode (rawMul x y) = a * b :=
  (rawMul_correct x y).trans ((congrArg (fun z : Int => z * decode y) h).trans (congrArg (fun z : Int => a*z) k))
theorem eqBridge (x y : Code) {a b : Int} (h : decode x = a) (k : decode y = b) :
    Eqv x y ↔ a=b :=
  (eqv_iff x y).trans ⟨fun e => h.symm.trans (e.trans k),fun e => h.trans (e.trans k.symm)⟩
theorem negLeIff (a b : Nat) : (¬∀ w : Nat, a+w=b → False) ↔ a≤b := by
  constructor
  · intro H
    apply Decidable.byContradiction
    intro no
    exact H (fun w e => no (Nat.le.intro e))
  · intro H no
    obtain ⟨w,e⟩ := Nat.le.dest H
    exact no w e
theorem rawLtIff (x y : Code) : x.pos+y.neg < x.neg+y.pos ↔ decode x < decode y := by
  let u := rawAdd x (natCode 1)
  have h : (x.pos+y.neg < x.neg+y.pos) ↔ Le u y := by
    change (x.pos+y.neg).succ ≤ x.neg+y.pos ↔ (x.pos+1)+y.neg ≤ (x.neg+0)+y.pos
    rw [Nat.add_right_comm x.pos 1 y.neg, Nat.add_zero]
    exact Iff.rfl
  have hx : decode u = decode x+1 := add_correct x (natCode 1) rfl (natCode_correct 1)
  refine h.trans ((le_iff u y).trans ?_)
  constructor
  · intro H; apply Int.lt_iff_add_one_le.mpr; rw [← hx]; exact H
  · intro H; rw [hx]; exact Int.lt_iff_add_one_le.mp H
theorem ltBridge (x y : Code) {a b : Int} (h : decode x = a) (k : decode y = b) :
    (¬∀ w : Nat, (x.pos+y.neg).succ+w=x.neg+y.pos → False) ↔ a<b := by
  refine (negLeIff _ _).trans ((rawLtIff x y).trans ?_)
  constructor
  · intro H; rw [← h, ← k]; exact H
  · intro H; rw [h,k]; exact H
theorem add_sub_cancel_left_cf (a b : Nat) : (a+b)-a=b := by
  induction a with
  | zero => exact Nat.zero_add b
  | succ a ih => rw [Nat.succ_add, Nat.succ_sub_succ, ih]
theorem natAbs_cast_nonneg_cf {a : Int} (h : 0 ≤ a) : (a.natAbs : Int) = a := by
  cases a with
  | ofNat a => rfl
  | negSucc a =>
    change (Int.negSucc a).NonNeg at h
    cases h

theorem natAbs_cast_nonpos_cf {a : Int} (h : a ≤ 0) : (a.natAbs : Int) = -a := by
  cases a with
  | negSucc a => rfl
  | ofNat a =>
    cases a with
    | zero => rfl
    | succ a =>
      change (Int.negSucc a).NonNeg at h
      cases h
end Peanlib.SignedEncoding




namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding
open Peanlib.Compare

def rawCongr (m a b : Code) : Prop :=
  ∃ u v : Nat, Eqv a (rawAdd b (rawMul m ⟨u,v⟩))

theorem rawCongrDecode (m a b : Code) : rawCongr m a b ↔ ∃ t : Int, decode a = decode b+decode m*t := by
  constructor
  · intro H
    obtain ⟨u,v,e⟩ := H
    exact ⟨decode ⟨u,v⟩,((eqv_iff _ _).mp e).trans (add_correct _ _ rfl (rawMul_correct _ _))⟩
  · intro H
    obtain ⟨t,e⟩ := H
    exact ⟨(encode t).pos,(encode t).neg,(eqv_iff _ _).mpr (e.trans (add_correct _ _ rfl (mul_correct _ _ rfl (decode_encode t))).symm)⟩

theorem zeroAddCF (a:Int) : 0+a=a := by
  cases a with
  | ofNat a => exact congrArg Int.ofNat (Nat.zero_add a)
  | negSucc a => exact Peanis.Analysis.Difference.neg a

theorem rawDvd (m a : Code) : rawCongr m a (natCode 0) ↔ decode m ∣ decode a := by
  refine (rawCongrDecode _ _ _).trans ?_
  constructor
  · intro H; obtain ⟨t,e⟩ := H
    exact ⟨t,e.trans (zeroAddCF _)⟩
  · intro H; obtain ⟨t,e⟩ := H
    exact ⟨t,e.trans (zeroAddCF _).symm⟩

def natCongr (m : Nat) (a b : Code) : Prop :=
  ∃ u v : Nat, a.pos+b.neg+m*v = a.neg+b.pos+m*u

theorem rawNatural (m : Nat) (a b : Code) : rawCongr (natCode m) a b ↔ natCongr m a b := by
  constructor
  · intro H; obtain ⟨u,v,e⟩ := H
    change a.pos+(b.neg+(0*u+m*v))=a.neg+(b.pos+(m*u+0*v)) at e
    rw [Nat.zero_mul,Nat.zero_add,Nat.zero_mul,Nat.add_zero,←Nat.add_assoc,←Nat.add_assoc] at e
    exact ⟨u,v,e⟩
  · intro H; obtain ⟨u,v,e⟩ := H
    refine ⟨u,v,?_⟩
    change a.pos+(b.neg+(0*u+m*v))=a.neg+(b.pos+(m*u+0*v))
    rw [Nat.zero_mul,Nat.zero_add,Nat.zero_mul,Nat.add_zero,←Nat.add_assoc,←Nat.add_assoc]
    exact e

theorem rawNegNatural (m : Nat) (a b : Code) : rawCongr (rawNeg (natCode m)) a b ↔ natCongr m a b := by
  constructor
  · intro H; obtain ⟨u,v,e⟩ := H
    change a.pos+(b.neg+(m*u+0*v))=a.neg+(b.pos+(0*u+m*v)) at e
    rw [Nat.zero_mul,Nat.add_zero,Nat.zero_mul,Nat.zero_add,←Nat.add_assoc,←Nat.add_assoc] at e
    exact ⟨v,u,e⟩
  · intro H; obtain ⟨u,v,e⟩ := H
    refine ⟨v,u,?_⟩
    change a.pos+(b.neg+(m*v+0*u))=a.neg+(b.pos+(0*v+m*u))
    rw [Nat.zero_mul,Nat.add_zero,Nat.zero_mul,Nat.zero_add,←Nat.add_assoc,←Nat.add_assoc]
    exact e

theorem natCongrEq (m:Nat) (a b:Code) (h:Eqv a b) : natCongr m a b := by
  refine ⟨0,0,?_⟩
  rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero]
  exact h

theorem natCongrSymm (m:Nat) (a b:Code) : natCongr m a b → natCongr m b a := by
  rintro ⟨u,v,e⟩
  exact ⟨v,u,by rw [Nat.add_comm b.pos a.neg,Nat.add_comm b.neg a.pos]; exact e.symm⟩

private theorem interleave (a b c d v t : Nat) :
    ((a+c)+(v+t))+(b+d) = (a+d+v)+(b+c+t) := by
  calc
    _ = ((a+c)+(b+d))+(v+t) := Nat.add_right_comm _ _ _
    _ = ((a+c)+(d+b))+(v+t) := congrArg (fun x => (a+c)+x+(v+t)) (Nat.add_comm b d)
    _ = ((a+d)+(c+b))+(v+t) := congrArg (fun x => x+(v+t)) (Nat.add_add_add_comm a c d b)
    _ = ((a+d)+(b+c))+(v+t) := congrArg (fun x => (a+d)+x+(v+t)) (Nat.add_comm c b)
    _ = _ := Nat.add_add_add_comm (a+d) (b+c) v t

private theorem cancelRightCF {a b:Nat} (c:Nat) : a+c=b+c → a=b := by
  induction c with
  | zero => exact id
  | succ c ih => intro e; exact ih (Nat.succ.inj e)

theorem natCongrTrans (m:Nat) (a b c:Code) :
  natCongr m a b → natCongr m b c → natCongr m a c := by
  rintro ⟨u,v,e⟩ ⟨s,t,f⟩
  refine ⟨u+s,v+t,?_⟩
  apply cancelRightCF (b.pos+b.neg)
  rw [Nat.mul_add,Nat.mul_add]
  calc
    _ = (a.pos+b.neg+m*v)+(b.pos+c.neg+m*t) := interleave a.pos b.pos c.neg b.neg (m*v) (m*t)
    _ = (a.neg+b.pos+m*u)+(b.neg+c.pos+m*s) := (congrArg (fun x => x+(b.pos+c.neg+m*t)) e).trans (congrArg (fun x => (a.neg+b.pos+m*u)+x) f)
    _ = _ := ((congrArg (fun x => ((a.neg+c.pos)+(m*u+m*s))+x) (Nat.add_comm b.pos b.neg)).trans (interleave a.neg b.neg c.pos b.pos (m*u) (m*s))).symm

theorem natCongrDecode (m:Nat) (a b:Code) :
  natCongr m a b ↔ ∃ t:Int, decode a=decode b+(m:Int)*t :=
  (rawNatural m _ _).symm.trans ((rawCongrDecode _ _ _).trans (by rw [natCode_correct]))

theorem naturalize (m a b:Code) :
  rawCongr m a b ↔ natCongr (decode m).natAbs a b := by
  have H:=rawCongrDecode m a b
  cases e : decode m with
  | ofNat k =>
    rw [e] at H
    exact H.trans (natCongrDecode k a b).symm
  | negSucc k =>
    have h : decode (rawNeg (natCode (k+1))) = Int.negSucc k :=
      Peanis.Analysis.Difference.neg k
    rw [e] at H
    have K:=rawCongrDecode (rawNeg (natCode (k+1))) a b
    rw [h] at K
    exact H.trans (K.symm.trans (rawNegNatural _ _ _))

theorem repPositive (a m:Nat) (hm:0<m) : natCongr m (encode (Int.ofNat a)) (natCode (a%m)) := by
  refine ⟨a/m,0,?_⟩
  change (a+0)+m*0 = (0+a%m)+m*(a/m)
  rw [Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.add_comm (a%m)]
  exact (splitNat hm a).symm

theorem repNegative (a m:Nat) (hm:0<m) :
    natCongr m (encode (Int.negSucc a)) (natCode (m-(a%m+1))) := by
  let r:=m-(a%m+1)
  have hs : a%m+1 ≤ m := Nat.mod_lt a hm
  have hr : (a%m+1)+r=m := addSub hs
  have hq := splitNat hm a
  refine ⟨0,a/m+1,?_⟩
  change (0+0)+m*(a/m+1) = ((a+1)+r)+m*0
  rw [Nat.zero_add,Nat.mul_zero,Nat.add_zero,Nat.mul_add,Nat.mul_one]
  calc
    _ = (m*(a/m)+a%m)+(1+r) := by
      exact (congrArg (fun z => m*(a/m)+z) (hr.symm.trans (Nat.add_assoc _ _ _))).trans (Nat.add_assoc _ _ _).symm
    _ = a+(1+r) := congrArg (fun x => x+(1+r)) hq
    _ = _ := (Nat.add_assoc a 1 r).symm

theorem remRep (x n:Int) (hm:0<n.natAbs) :
    ∃ r:Nat, x%n=(r:Int) ∧ r<n.natAbs ∧ natCongr n.natAbs (encode x) (natCode r) := by
  cases x with
  | ofNat a =>
    exact ⟨a%n.natAbs,rfl,Nat.mod_lt a hm,repPositive a n.natAbs hm⟩
  | negSucc a =>
    let m:=n.natAbs
    let r:=m-(a%m+1)
    have hl:a%m+1≤m:=Nat.mod_lt a hm
    have hzero : (a%m+1)-m=0 := subZero hl
    refine ⟨r,?_,?_,repNegative a m hm⟩
    · change Int.subNatNat m (a%m+1)=Int.ofNat r
      exact Int.subNatNat_of_sub_eq_zero hzero
    · exact Nat.sub_lt hm (Nat.succ_pos _)

theorem remZero (x n:Int) (h:n.natAbs=0) : x%n=x := by
  cases x with
  | ofNat a =>
    change Int.ofNat (a%n.natAbs)=Int.ofNat a
    rw [h,modZero]
  | negSucc a =>
    change Int.subNatNat n.natAbs (a%n.natAbs+1)=Int.negSucc a
    rw [h,modZero]
    exact Peanis.Analysis.Difference.neg a

theorem natCongrTransport (m : Nat) (a b c d : Code)
    (h : decode a=decode c) (k : decode b=decode d) : natCongr m a b ↔ natCongr m c d := by
  calc
    _ ↔ ∃ t:Int, decode a=decode b+(m:Int)*t := natCongrDecode _ _ _
    _ ↔ ∃ t:Int, decode c=decode d+(m:Int)*t := by rw [h,k]
    _ ↔ _ := (natCongrDecode _ _ _).symm

theorem modEqOrdinary (n a b:Int) :
    natCongr n.natAbs (encode a) (encode b) ↔ Int.ModEq n a b := by
  by_cases h:n.natAbs=0
  · rw [h]
    unfold Int.ModEq
    rw [remZero a n h,remZero b n h]
    constructor
    · rintro ⟨u,v,e⟩
      rw [Nat.zero_mul,Nat.zero_mul,Nat.add_zero,Nat.add_zero] at e
      exact (decode_encode a).symm.trans (((eqv_iff _ _).mp e).trans (decode_encode b))
    · intro e
      exact natCongrEq _ _ _ ((eqv_iff _ _).mpr ((decode_encode a).trans (e.trans (decode_encode b).symm)))
  · have hm := Nat.pos_of_ne_zero h
    obtain ⟨r,er,hr,ar⟩ := remRep a n hm
    obtain ⟨s,es,hs,bs⟩ := remRep b n hm
    unfold Int.ModEq
    rw [er,es]
    constructor
    · intro g
      have H:=natCongrTrans _ _ _ _ (natCongrSymm _ _ _ ar) (natCongrTrans _ _ _ _ g bs)
      obtain ⟨u,v,e⟩ := H
      change (r+0)+n.natAbs*v=(0+s)+n.natAbs*u at e
      rw [Nat.add_zero,Nat.zero_add,Nat.add_comm r,Nat.add_comm s] at e
      exact congrArg Int.ofNat (splitUnique hr hs e).2
    · intro e
      have z : r=s := Int.ofNat.inj e
      subst s
      exact natCongrTrans _ _ _ _ ar (natCongrSymm _ _ _ bs)

theorem rawModEq (n a b:Code) :
    rawCongr n a b ↔ Int.ModEq (decode n) (decode a) (decode b) :=
  (naturalize _ _ _).trans ((natCongrTransport _ _ _ _ _ (decode_encode _).symm (decode_encode _).symm).trans (modEqOrdinary _ _ _))

end Peanlib.SignedCongr


namespace Peanlib.SignedCongr
open Peanlib.SignedEncoding

def negCongr (m a b : Code) : Prop :=
  (∀ u : Nat, ((∀ v : Nat, Eqv a (rawAdd b (rawMul m ⟨u,v⟩)) → False) → False) → False) → False

theorem negCongrIff (m a b:Code) : negCongr m a b ↔ rawCongr m a b := by
  constructor
  · intro h
    apply (rawModEq _ _ _).mpr
    change decode a % decode m = decode b % decode m
    apply Decidable.byContradiction
    intro no
    apply h
    intro u z
    apply z
    intro v e
    exact no ((rawModEq _ _ _).mp ⟨u,v,e⟩)
  · rintro ⟨u,v,e⟩ h
    exact h u (fun k => k v e)

theorem modEqBridge (m a b : Code) {n x y : Int}
  (hm:decode m=n) (ha:decode a=x) (hb:decode b=y) : negCongr m a b ↔ Int.ModEq n x y := by
  apply (negCongrIff _ _ _).trans
  apply (rawModEq _ _ _).trans
  rw [hm,ha,hb]

theorem dvdBridge (m a : Code) {n x : Int}
  (hm:decode m=n) (ha:decode a=x) : negCongr m a (natCode 0) ↔ n ∣ x := by
  apply (negCongrIff _ _ _).trans
  apply (rawDvd _ _).trans
  rw [hm,ha]

theorem stableModEq (n x y:Int) : (¬¬Int.ModEq n x y) → Int.ModEq n x y :=
  fun h => Decidable.byContradiction h

theorem stableDvd (n x:Int) : (¬¬(n ∣ x)) → n ∣ x := by
  intro h
  let m := encode n
  let a := encode x
  have H := dvdBridge m a (decode_encode _) (decode_encode _)
  apply H.mp
  intro no
  exact h (fun yes => H.mpr yes no)

theorem congrImp {P Q A B : Prop} (p:P↔A) (q:Q↔B) : (P→Q) ↔ (A→B) :=
  ⟨fun f ha => q.mp (f (p.mpr ha)), fun f hp => q.mpr (f (p.mp hp))⟩

theorem stableIffBridge {P Q A B : Prop}
  (p:P↔A) (q:Q↔B) (sa:(¬¬A)→A) (sb:(¬¬B)→B) :
    (¬((P→Q)→(Q→P)→False)) ↔ (A↔B) := by
  constructor
  · intro h
    constructor
    · intro a
      apply sb
      intro nb
      exact h (fun pq _ => nb (q.mp (pq (p.mpr a))))
    · intro b
      apply sa
      intro na
      exact h (fun _ qp => na (p.mp (qp (q.mpr b))))
  · intro H no
    exact no ((congrImp p q).mpr H.mp) ((congrImp q p).mpr H.mpr)

end Peanlib.SignedCongr

namespace Peanlib.SignedHorner
open Peanlib.ScopeListSum Peanlib.SignedEncoding Peanlib.SignedCongr Peanlib.Compare

abbrev HBelow (xs : List Nat) := List.below (motive := fun _ => Int) xs

def signedHorner (b : Int) (xs : List Nat) : Int :=
  List.brecOn (motive := fun _=>Int) xs (fun l f =>
    (List.casesOn (motive := fun t => HBelow t → Int) l (fun _=>0)
      (fun a _ r => (a:Int)+b*r.1)) f)

def codeStep (b x : Code) (d : Nat) : Code :=
  rawAdd (natCode d) (rawMul b x)

def codeFoldScan (b : Code) (l : List Nat) (v : Code) : Nat → Code
  | 0 => v
  | i+1 => codeStep b (codeFoldScan b l v i) (readNat l i)

theorem codeScanPrefix (b : Code) (l r : List Nat) (v : Code) (i : Nat) (h : i≤l.length) :
    codeFoldScan b (l++r) v i=codeFoldScan b l v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h' : i<l.length := h
    exact (congrArg (fun t=>codeStep b t (readNat (l++r) i)) (ih (Nat.le_of_lt h'))).trans
      (congrArg (codeStep b (codeFoldScan b l v i)) (readAppendLeft l r i h'))

theorem codeRevEnd (b : Code) (l : List Nat) (v : Code) :
    codeFoldScan b l.reverse v l.length = l.foldr (fun d x=>codeStep b x d) v := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [reverseCons]
    change codeStep b (codeFoldScan b (l.reverse++[a]) v l.length) (readNat (l.reverse++[a]) l.length)=codeStep b (l.foldr (fun d x=>codeStep b x d) v) a
    have h : l.length≤l.reverse.length := (reverseLen l).symm ▸ Nat.le_refl l.length
    have p := codeScanPrefix b l.reverse [a] v l.length h
    have q : readNat (l.reverse++[a]) l.length=a := reverseLen l ▸ readAppendLast l.reverse a
    exact (congrArg (fun t=>codeStep b t (readNat (l.reverse++[a]) l.length)) (p.trans ih)).trans
      (congrArg (codeStep b (l.foldr (fun d x=>codeStep b x d) v)) q)

theorem decodeFold (b : Code) (l : List Nat) :
    decode (l.foldr (fun d x=>codeStep b x d) (natCode 0))=signedHorner (decode b) l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    exact add_correct _ _ (natCode_correct d) (mul_correct b _ rfl ih)

def signedScan (b : Int) (l : List Nat) (i : Nat) : Code :=
  codeFoldScan (encode b) l.reverse (natCode 0) i

theorem signedScanEnd (b : Int) (l : List Nat) : decode (signedScan b l l.length)=signedHorner b l := by
  exact (congrArg decode (codeRevEnd (encode b) l (natCode 0))).trans ((decodeFold (encode b) l).trans (congrArg (fun t=>signedHorner t l) (decode_encode b)))

abbrev PairMod (m : Nat) (a b : Code) :=
  nEx (fun u => nEx (fun v=>a.pos+b.neg+m*u=a.neg+b.pos+m*v))

theorem pairModIff (m : Nat) (a b : Code) :
    PairMod m a b ↔ Int.ModEq (m:Int) (decode a) (decode b) := by
  constructor
  · intro H
    have e := (nModEqIff m (a.pos+b.neg) (a.neg+b.pos)).mp H
    have T : natCongr m a b := ⟨(a.pos+b.neg)/m,(a.neg+b.pos)/m,writeBalanced e⟩
    have raw := (rawNatural m a b).mpr T
    exact (natCode_correct m) ▸ (rawModEq (natCode m) a b).mp raw
  · intro H no
    have raw := (rawModEq (natCode m) a b).mpr ((natCode_correct m).symm ▸ H)
    obtain ⟨u,v,e⟩ := (rawNatural m a b).mp raw
    exact no v (fun deny=>deny u e)

theorem pairModBridge (m : Nat) (a b : Code) {x y : Int}
    (ha:decode a=x) (hb:decode b=y) :
    PairMod m a b ↔ Int.ModEq (m:Int) x y := by
  rw [←ha,←hb]
  exact pairModIff m a b

theorem modResidueInt (b : Int) (m : Nat) : Int.ModEq (m:Int) b (b%(m:Int)) := by
  cases m with
  | zero =>
    have e := remZero b 0 rfl
    change b%0=(b%0)%0
    exact congrArg (fun t=>t%0) e.symm
  | succ m =>
    obtain ⟨r,er,hr,ar⟩ := remRep b (m.succ:Int) (Nat.succ_pos m)
    have H := (natCongrTransport (m+1) (encode b) (natCode r) (encode b) (encode (b%(m.succ:Int))) rfl
      ((natCode_correct r).trans (er.symm.trans (decode_encode _).symm))).mp ar
    exact (modEqOrdinary (m.succ:Int) b (b%(m.succ:Int))).mp H

abbrev QuadStep (b c : Code) (a h d e f g j k l : Nat) :=
  ∀ i u v w x, NLt i l → Cell a h i u → Cell d e i v → Cell f g i w → Cell j k i x →
    NEx fun digit => NPair (Cell a h (i+1) (digit+(b.pos*u+b.neg*v)))
      (NPair (Cell d e (i+1) (b.neg*u+b.pos*v))
        (NPair (Cell f g (i+1) (digit+(c.pos*w+c.neg*x))) (Cell j k (i+1) (c.neg*w+c.pos*x))))

theorem quadLaw (b c : Int) (l : List Nat) (a h d e f g j k : Nat)
    (ta : Table a h (l.length+1) (fun i=>(signedScan b l i).pos))
    (td : Table d e (l.length+1) (fun i=>(signedScan b l i).neg))
    (tf : Table f g (l.length+1) (fun i=>(signedScan c l i).pos))
    (tj : Table j k (l.length+1) (fun i=>(signedScan c l i).neg)) :
    QuadStep (encode b) (encode c) a h d e f g j k l.length := by
  intro i u v w x hi hu hv hw hx no
  have live := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
  cases cellUnique hu (ta i old)
  cases cellUnique hv (td i old)
  cases cellUnique hw (tf i old)
  cases cellUnique hx (tj i old)
  apply no (readNat l.reverse i)
  intro bad
  apply bad (ta (i+1) fresh)
  intro bad'
  have de : (signedScan b l (i+1)).neg=(encode b).neg*(signedScan b l i).pos+(encode b).pos*(signedScan b l i).neg := Nat.zero_add _
  apply bad' (Eq.mp (congrArg (Cell d e (i+1)) de) (td (i+1) fresh))
  intro bad''
  apply bad'' (tf (i+1) fresh)
  have de' : (signedScan c l (i+1)).neg=(encode c).neg*(signedScan c l i).pos+(encode c).pos*(signedScan c l i).neg := Nat.zero_add _
  exact Eq.mp (congrArg (Cell j k (i+1)) de') (tj (i+1) fresh)

end Peanlib.SignedHorner
namespace Peanlib.SignedHorner
open Peanlib.ScopeListSum

theorem signedNatHorner (b : Nat) (l : List Nat) :
    signedHorner (b:Int) l=Int.ofNat (hornerNat b l) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    change (d:Int)+(b:Int)*signedHorner (b:Int) l=(Int.ofNat d)+(Int.ofNat b)*Int.ofNat (hornerNat b l)
    exact congrArg (fun x=>(d:Int)+(b:Int)*x) ih

end Peanlib.SignedHorner
namespace Peanlib.SignedHorner
open Peanlib.ScopeListSum Peanlib.SignedEncoding Peanlib.SignedCongr Peanlib.Compare

theorem pairModRaw (m : Nat) (a b : Code) : PairMod m a b ↔ rawCongr (natCode m) a b := by
  constructor
  · intro H
    have e := (nModEqIff m (a.pos+b.neg) (a.neg+b.pos)).mp H
    have T : natCongr m a b := ⟨(a.pos+b.neg)/m,(a.neg+b.pos)/m,writeBalanced e⟩
    exact (rawNatural m a b).mpr T
  · intro H no
    obtain ⟨u,v,e⟩ := (rawNatural m a b).mp H
    exact no v (fun deny=>deny u e)

theorem pairDvdIff (m : Nat) (a : Code) : PairMod m a (natCode 0) ↔ (m:Int)∣decode a := by
  have H := (pairModRaw m a (natCode 0)).trans (rawDvd (natCode m) a)
  rw [natCode_correct] at H
  exact H

theorem pairDvdBridge (m : Nat) (a : Code) {x : Int} (ha : decode a=x) :
    PairMod m a (natCode 0) ↔ (m:Int)∣x := by
  rw [←ha]
  exact pairDvdIff m a

theorem naturalSignedDvd (m n : Nat) : (m:Int)∣(n:Int) ↔ m∣n := by
  constructor
  · intro H
    have p := (pairDvdBridge m (natCode n) (natCode_correct n)).mpr H
    have r := (nModEqIff m n 0).mp p
    rw [Nat.zero_mod] at r
    cases m with
    | zero =>
      have E := (modZero n).symm.trans r
      exact ⟨0,E⟩
    | succ m =>
      have sp := Peanlib.Compare.splitNat (Nat.succ_pos m) n
      rw [r,Nat.add_zero] at sp
      exact ⟨n/(m+1),sp.symm⟩
  · rintro ⟨t,e⟩
    exact ⟨Int.ofNat t,congrArg Int.ofNat e⟩

theorem differenceCongr (m : Nat) (a b : Int) (H : (m:Int)∣a-b) : Int.ModEq (m:Int) a b := by
  obtain ⟨t,e⟩ := H
  let A := encode a
  let B := encode b
  let T := encode t
  have lhs : decode (rawAdd A (rawNeg B))=a-b :=
    (add_correct A _ (decode_encode a) (neg_correct B (decode_encode b))).trans Int.sub_eq_add_neg.symm
  have rhs : decode (rawMul (natCode m) T)=(m:Int)*t :=
    mul_correct _ T (natCode_correct m) (decode_encode t)
  have p := (eqv_iff _ _).mpr (lhs.trans (e.trans rhs.symm))
  have raw : rawCongr (natCode m) A B := by
    refine ⟨T.pos,T.neg,?_⟩
    change A.pos+B.neg+(rawMul (natCode m) T).neg=A.neg+B.pos+(rawMul (natCode m) T).pos at p
    change A.pos+(B.neg+(rawMul (natCode m) T).neg)=A.neg+(B.pos+(rawMul (natCode m) T).pos)
    rw [←Nat.add_assoc,←Nat.add_assoc]
    exact p
  exact (pairModBridge m A B (decode_encode a) (decode_encode b)).mp ((pairModRaw m A B).mpr raw)

theorem alternatingTwo (a b : Nat) (x : Int) :
    (a:Int)+(-1:Int)*((b:Int)+(-1:Int)*x)= (a:Int)+(-(b:Int))+x := by
  let X := encode x
  let Z : Code := ⟨0,1⟩
  let P := rawAdd (natCode a) (rawMul Z (rawAdd (natCode b) (rawMul Z X)))
  let Q := rawAdd (rawAdd (natCode a) (rawNeg (natCode b))) X
  have hZ : decode Z=(-1:Int) := rfl
  have hP : decode P=(a:Int)+(-1:Int)*((b:Int)+(-1:Int)*x) :=
    add_correct _ _ (natCode_correct a) (mul_correct _ _ hZ (add_correct _ _ (natCode_correct b) (mul_correct _ _ hZ (decode_encode x))))
  have hQ : decode Q=(a:Int)+(-(b:Int))+x :=
    add_correct _ _ (add_correct _ _ (natCode_correct a) (neg_correct _ (natCode_correct b))) (decode_encode x)
  apply (eqBridge P Q hP hQ).mp
  simp only [P,Q,Z,rawAdd,rawNeg,rawMul,natCode,Eqv,Nat.zero_mul,Nat.one_mul,Nat.zero_add,Nat.add_zero]
  exact Nat.add_comm _ _

def cleanAlt (l : List Nat) : Int := @List.alternatingSum Int ⟨0⟩ Int.instAdd ⟨Int.neg⟩ (l.map Int.ofNat)

-- Native representation of the alternating sum, used only as the interpretation
-- of the eleven-divisibility source, not counted separately as a PA result.
theorem signedAltIdentity (l : List Nat) : signedHorner (-1:Int) l=cleanAlt l := by
  have gen : ∀ n : Nat, ∀ l : List Nat, l.length=n →
      signedHorner (-1:Int) l=cleanAlt l := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro l h
      cases l with
      | nil => rfl
      | cons a tail =>
        cases tail with
        | nil =>
          change (a:Int)+(-1:Int)*0=(a:Int)
          exact (congrArg (fun v=>(a:Int)+v) (Int.mul_zero _)).trans (Int.add_zero _)
        | cons b t =>
          have ht : t.length<n := by
            rw [←h]
            exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)
          have E := ih t.length ht t rfl
          change (a:Int)+(-1:Int)*((b:Int)+(-1:Int)*signedHorner (-1:Int) t)=
            (a:Int)+(-(b:Int))+cleanAlt t
          exact (alternatingTwo a b _).trans (congrArg (fun v=>(a:Int)+(-(b:Int))+v) E)
  exact gen l.length l rfl

end Peanlib.SignedHorner
namespace Peanlib.SignedHorner
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.SignedEncoding Peanlib.SignedCongr
theorem signedBasesNew : ∀ b c : Int, ∀ m : Nat, Int.ModEq (m:Int) b c → ∀ l : List Nat, Int.ModEq (m:Int) (signedHorner b l) (signedHorner c l) := by
  intro b c m H l
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro append pair
  apply pair
  intro law dvdLaw
  let f := signedScan b l
  let g := signedScan c l
  apply withThreeTables append l.length (fun i=>(f i).pos) (fun i=>(f i).neg) (fun i=>(g i).pos)
  intro a h d e q r ta td tq
  apply tableExists append (fun i=>(g i).neg) (l.length+1)
  intro j no
  apply no
  intro k tj
  have he := (pairModBridge m (encode b) (encode c) (decode_encode b) (decode_encode c)).mpr H
  have cert := law m (encode b).pos (encode b).neg (encode c).pos (encode c).neg a h d e q r j k l.length (f l.length).pos (f l.length).neg (g l.length).pos (g l.length).neg he (firstCell ta) (firstCell td) (firstCell tq) (firstCell tj) (lastCell ta) (lastCell td) (lastCell tq) (lastCell tj) (quadLaw b c l a h d e q r j k ta td tq tj)
  exact deny ((pairModBridge m (f l.length) (g l.length) (signedScanEnd b l) (signedScanEnd c l)).mp cert)


end Peanlib.SignedHorner



namespace Peanlib.SignedDvdExact
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.SignedEncoding Peanlib.SignedCongr Peanlib.SignedHorner
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
theorem exactDvd : ∀ b c : Nat, ∀ d : Int, (b:Int)∣(c:Int)-d → ∀ n : Nat, b∣n ↔ (b:Int)∣signedHorner d (cleanDigits c n) := by
  intro b c d H n
  let l := cleanDigits c n
  have C := signedBasesNew (c:Int) d b (differenceCongr b (c:Int) d H) l
  have E : signedHorner (c:Int) l=(n:Int) := (signedNatHorner c l).trans (congrArg Int.ofNat (digitsInverseNative c n))
  let A := encode (n:Int)
  let B := encode (signedHorner d l)
  have mod := (pairModBridge b A B (decode_encode _) (decode_encode _)).mpr (E ▸ C)
  constructor
  · intro hn
    have p := (pairDvdBridge b A (decode_encode _)).mpr ((naturalSignedDvd b n).mpr hn)
    apply (pairDvdBridge b B (decode_encode _)).mp
    intro no
    apply Replay.exportedNegative
    intro app pair
    apply pair
    intro law dvdLaw
    exact dvdLaw b A.pos A.neg B.pos B.neg mod (fun fwd rev=>fwd p no)
  · intro hn
    have p := (pairDvdBridge b B (decode_encode _)).mpr hn
    apply (naturalSignedDvd b n).mp
    apply (pairDvdBridge b A (decode_encode _)).mp
    intro no
    apply Replay.exportedNegative
    intro app pair
    apply pair
    intro law dvdLaw
    exact dvdLaw b A.pos A.neg B.pos B.neg mod (fun fwd rev=>rev p no)

theorem exactElevenDvd : ∀ n : Nat, 11∣n ↔ (11:Int)∣cleanAlt (cleanDigits 10 n) := by
  intro n
  have H : (11:Int)∣(10:Int)-(-1:Int) := ⟨1,rfl⟩
  have C := exactDvd 11 10 (-1) H n
  rw [signedAltIdentity] at C
  exact C

theorem exactElevenMod : ∀ n : Nat, Int.ModEq (11:Int) (n:Int) (cleanAlt (cleanDigits 10 n)) := by
  intro n
  let l := cleanDigits 10 n
  have H : Int.ModEq (11:Int) (10:Int) (-1:Int) := rfl
  have C := signedBasesNew 10 (-1) 11 H l
  have E : signedHorner (10:Int) l=(n:Int) := (signedNatHorner 10 l).trans (congrArg Int.ofNat (digitsInverseNative 10 n))
  rw [E,signedAltIdentity] at C
  exact C
end Peanlib.SignedDvdExact
#print axioms Peanlib.SignedDvdExact.exactDvd
#print axioms Peanlib.SignedDvdExact.exactElevenDvd
#print axioms Peanlib.SignedDvdExact.exactElevenMod
