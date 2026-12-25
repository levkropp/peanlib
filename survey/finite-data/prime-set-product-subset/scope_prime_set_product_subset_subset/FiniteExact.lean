import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Squarefree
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

theorem factorProdMapId (l : List Nat) : prodNat (l.map id)=prodNat l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a*·) ih
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem primeSetDvdTrans {a b c : Nat} (h : a∣b) (g : b∣c) : a∣c := by
  obtain ⟨x,e⟩ := h
  obtain ⟨y,f⟩ := g
  exact ⟨x*y,f.trans ((congrArg (·*y) e).trans (mulAssoc _ _ _))⟩

theorem factorNodupSubsetProductDvd (l r : List Nat) (h : l.Nodup) (sub : ∀ p∈l,p∈r) : prodNat l∣prodNat r := by
  induction h generalizing r with
  | nil => exact ⟨prodNat r,(Nat.one_mul _).symm⟩
  | @cons a l notmem nd ih =>
    obtain ⟨r',pr,subr⟩ := permSplitMember (sub a (List.Mem.head _))
    have sub' : ∀ p∈l,p∈r' := by
      intro p hp
      have hp' : p∈a::r' := by
        let : Decidable (p∈a::r') := factorsMemDec _ _
        apply Decidable.byContradiction
        intro no
        have eq := (permCountPerm pr p).trans (permCountZero p _ no)
        exact Nat.not_lt_zero _ (Eq.mp (congrArg (fun t=>0<t) eq) (permCountPos (sub p (List.Mem.tail _ hp))))
      cases hp' with
      | head => exact False.elim (notmem a hp rfl)
      | tail _ h => exact h
    obtain ⟨q,eq⟩ := ih r' sub'
    exact ⟨q,(prodPermValue pr).trans ((congrArg (a*·) eq).trans (mulAssoc _ _ _).symm)⟩

theorem primeSetProductDvdValue (app : AppendLaw) (product : FactorProductLaw) (n : Nat) : prodNat ((cleanPrimeFactorsList n).dedup.map id)∣n := by
  by_cases e : n=0
  · exact ⟨0, e.trans (Nat.mul_zero _).symm⟩
  · have d := sublistProductDvd (factorDedupSublist (cleanPrimeFactorsList n))
    exact Eq.mp (congrArg₂ (fun a b=>a∣b) (factorProdMapId _).symm (cleanFactorsProductValue app product n e)) d

theorem primeSetProductForward (app : AppendLaw) (product : FactorProductLaw) (member : ProductMemberDvdLaw)
    (base : MinBaseLaw) (evenLaw : MinEvenLaw) (advance : MinAdvanceLaw) (terminal : MinTerminalLaw) (leastPrime : DvdLeastPrimeLaw)
    (occurs : PrimeDivisorOccurrenceLaw) (n k p : Nat) (hk : k≠0)
    (h : prodNat ((cleanPrimeFactorsList n).dedup.map id)∣k) (hp : p∈(cleanPrimeFactorsList n).dedup) : p∈(cleanPrimeFactorsList k).dedup := by
  have pp := factorPrimeAtMember base evenLaw advance terminal leastPrime ((factorDedupMem p _).mp hp)
  have d := memberProductDvdValue app member (cleanPrimeFactorsList n).dedup p hp
  have dk := primeSetDvdTrans d (Eq.mp (congrArg (fun x=>x∣k) (factorProdMapId _)) h)
  exact (factorDedupMem p _).mpr (factorPrimeDvdMemberValue app product base evenLaw advance terminal leastPrime occurs hk pp dk)

theorem primeSetProductBackward (app : AppendLaw) (product : FactorProductLaw) (n k : Nat)
    (h : ∀ {p:Nat},p∈(cleanPrimeFactorsList n).dedup→p∈(cleanPrimeFactorsList k).dedup) : prodNat ((cleanPrimeFactorsList n).dedup.map id)∣k := by
  have d := factorNodupSubsetProductDvd _ _ (factorDedupNodup _) (fun p hp=>h hp)
  have d' := Eq.mp (congrArg₂ (fun a b=>a∣b) (factorProdMapId _).symm (factorProdMapId _).symm) d
  exact primeSetDvdTrans d' (primeSetProductDvdValue app product k)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem digits_exact_subset : ∀ {n k:Nat}, k≠0 → (Peanlib.ScopeListSum.prodNat ((Peanlib.ScopeListSum.cleanPrimeFactorsList n).dedup.map id)∣k ↔ ∀ {p:Nat},p∈(Peanlib.ScopeListSum.cleanPrimeFactorsList n).dedup→p∈(Peanlib.ScopeListSum.cleanPrimeFactorsList k).dedup) := by
  intro n k hk
  constructor
  · intro h p hp
    let : Decidable (p∈(cleanPrimeFactorsList k).dedup) := factorsMemDec _ _
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro app rest
    apply rest
    intro product rest
    apply rest
    intro member rest
    apply rest
    intro base rest
    apply rest
    intro evenLaw rest
    apply rest
    intro advance rest
    apply rest
    intro terminal rest
    apply rest
    intro leastPrime rest
    apply rest
    intro occurs rest
    apply rest
    intro cancel rest
    apply rest
    intro next sorted
    exact bad (primeSetProductForward app product member base evenLaw advance terminal leastPrime occurs n k p hk h hp)
  · intro h
    let : Decidable (prodNat ((cleanPrimeFactorsList n).dedup.map id)∣k) := cleanDvdDec _ _
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro app rest
    apply rest
    intro product rest
    apply rest
    intro member rest
    apply rest
    intro base rest
    apply rest
    intro evenLaw rest
    apply rest
    intro advance rest
    apply rest
    intro terminal rest
    apply rest
    intro leastPrime rest
    apply rest
    intro occurs rest
    apply rest
    intro cancel rest
    apply rest
    intro next sorted
    exact bad (primeSetProductBackward app product n k h)

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.digits_exact_subset
