import Mathlib.Combinatorics.Enumerative.Pentagonal.Basic
import Mathlib.Data.List.Basic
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
abbrev pentPN (t:Nat) := (t+1)*(3*t+2)
abbrev pentMN (t:Nat) := (t+1)*(3*t+4)
def cleanPentagonal (k:Int) : Nat := Int.toNat (Int.ediv (Int.mul k (Int.sub (Int.mul (Int.ofNat 3) k) (Int.ofNat 1))) (Int.ofNat 2))
def cleanPentNumerator (k:Int) : Int := Int.mul k (Int.sub (Int.mul (Int.ofNat 3) k) (Int.ofNat 1))
def cleanPentPlusNumerator (k:Int) : Int := Int.mul k (Int.add (Int.mul (Int.ofNat 3) k) (Int.ofNat 1))
theorem pentNumPos (t:Nat) : cleanPentNumerator (Int.ofNat (t+1))=Int.ofNat (pentPN t) := by
  change Int.mul (Int.ofNat (t+1)) (Int.subNatNat (3*t+3) 1)=_
  have h:1≤3*t+3 := Nat.le_add_left 1 (3*t+2)
  unfold Int.subNatNat
  rw [subZero h]
  rfl
theorem pentNumNeg (t:Nat) : cleanPentNumerator (Int.negSucc t)=Int.ofNat (pentMN t) := rfl
theorem pentPlusPos (t:Nat) : cleanPentPlusNumerator (Int.ofNat (t+1))=Int.ofNat (pentMN t) := rfl
theorem pentPlusNeg (t:Nat) : cleanPentPlusNumerator (Int.negSucc t)=Int.ofNat (pentPN t) := rfl
theorem pentPos (t:Nat) : cleanPentagonal (Int.ofNat (t+1))=pentPN t/2 := by
  change Int.toNat (Int.ediv (cleanPentNumerator (Int.ofNat (t+1))) 2)=_
  rw [pentNumPos]; rfl
theorem pentNeg (t:Nat) : cleanPentagonal (Int.negSucc t)=pentMN t/2 := rfl

abbrev PentDiv (num q r:Nat) := NPair (NLt r 2) (2*q+r=num)
abbrev PentPosDivision := ∀ t q r,PentDiv (pentPN t) q r→2*q=pentPN t
abbrev PentNegDivision := ∀ t q r,PentDiv (pentMN t) q r→2*q=pentMN t
abbrev PentPosStrict := ∀ t u x y,NLt t u→2*x=pentPN t→2*y=pentPN u→NLt x y
abbrev PentNegStrict := ∀ t u x y,NLt t u→2*x=pentMN t→2*y=pentMN u→NLt x y
abbrev PentPosPositive := ∀ t x,2*x=pentPN t→NLt 0 x
abbrev PentNegPositive := ∀ t x,2*x=pentMN t→NLt 0 x
abbrev PentPosNeg := ∀ t x y,2*x=pentPN t→2*y=pentMN t→NLt x y
abbrev PentNegNext := ∀ t x y,2*x=pentMN t→2*y=pentPN (t+1)→NLt x y
abbrev PentDisjoint := ∀ t u x y,2*x=pentPN t→2*y=pentMN u→x≠y

theorem pentDivWitness (n:Nat) : PentDiv n (n/2) (n%2) := fun no=>no ((nLtIff _ _).mpr (Nat.mod_lt _ (Nat.zero_lt_succ _))) (splitNat (Nat.zero_lt_succ _) n)

theorem pentPosGraph (law:PentPosDivision) (t:Nat) : 2*cleanPentagonal (Int.ofNat (t+1))=pentPN t := by
  rw [pentPos]
  exact law t _ _ (pentDivWitness (pentPN t))

theorem pentNegGraph (law:PentNegDivision) (t:Nat) : 2*cleanPentagonal (Int.negSucc t)=pentMN t := by
  rw [pentNeg]
  exact law t _ _ (pentDivWitness (pentMN t))

theorem pentDoubleCancel (x y:Nat) (h:2*x=2*y) : x=y := by
  induction x generalizing y with
  | zero=>cases y with | zero=>rfl | succ y=>cases h
  | succ x ih=>cases y with | zero=>cases h | succ y=>exact congrArg Nat.succ (ih y (Nat.succ.inj (Nat.succ.inj h)))

theorem pentNatCastValue (pl:PentPosDivision) (ml:PentNegDivision) (k:Int) : Int.ofNat (cleanPentagonal k)=Int.ediv (cleanPentNumerator k) 2 := by
  cases k with
  | ofNat n=>
    cases n with
    | zero=>rfl
    | succ t=>
      have e:=pentPosGraph pl t
      rw [pentPos,pentNumPos]
      exact congrArg Int.ofNat (pentDoubleCancel _ _ ((congrArg (2*·) (pentPos t)).symm.trans (e.trans (pl t _ _ (pentDivWitness (pentPN t))).symm)))
  | negSucc t=>
    have e:=pentNegGraph ml t
    rw [pentNeg,pentNumNeg]
    exact congrArg Int.ofNat (pentDoubleCancel _ _ ((congrArg (2*·) (pentNeg t)).symm.trans (e.trans (ml t _ _ (pentDivWitness (pentMN t))).symm)))

theorem pentNegNumerator (k:Int) : cleanPentNumerator (-k)=cleanPentPlusNumerator k := by
  cases k with
  | ofNat n=>
    cases n with
    | zero=>rfl
    | succ t=>exact (pentNumNeg t).trans (pentPlusPos t).symm
  | negSucc t=>exact (pentNumPos t).trans (pentPlusNeg t).symm

theorem pentDefValue (pl:PentPosDivision) (ml:PentNegDivision) (k:Int) : cleanPentagonal k=Int.toNat (Int.ediv (cleanPentNumerator k) 2) := by
  have e:=congrArg Int.toNat (pentNatCastValue pl ml k)
  exact e

theorem pentNegValue (pl:PentPosDivision) (ml:PentNegDivision) (k:Int) : cleanPentagonal (-k)=Int.toNat (Int.ediv (cleanPentPlusNumerator k) 2) :=
  (pentDefValue pl ml (-k)).trans (congrArg (fun z=>Int.toNat (Int.ediv z 2)) (pentNegNumerator k))

theorem pentDoubleValue (pl:PentPosDivision) (ml:PentNegDivision) (k:Int) : Int.mul (Int.ofNat 2) (Int.ofNat (cleanPentagonal k))=cleanPentNumerator k := by
  cases k with
  | ofNat n=>
    cases n with
    | zero=>rfl
    | succ t=>rw [pentNumPos]; exact congrArg Int.ofNat (pentPosGraph pl t)
  | negSucc t=>rw [pentNumNeg]; exact congrArg Int.ofNat (pentNegGraph ml t)

theorem pentDoubleNegValue (pl:PentPosDivision) (ml:PentNegDivision) (k:Int) : Int.mul (Int.ofNat 2) (Int.ofNat (cleanPentagonal (-k)))=cleanPentPlusNumerator k :=
  (pentDoubleValue pl ml (-k)).trans (pentNegNumerator k)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem pentSubNonNeg (a b:Nat) : Int.NonNeg (Int.subNatNat b a) ↔ a≤b := by
  constructor
  · intro h
    by_cases hb:a≤b
    · exact hb
    · have lt:b<a := Nat.lt_of_not_ge hb
      obtain ⟨k,e⟩:=Nat.le.dest lt
      have e2:b+(k+1)=a := by rw [Nat.add_succ,←Nat.succ_add]; exact e
      have he:a-b=k+1 := (readSub e2).symm
      unfold Int.subNatNat at h
      rw [he] at h
      cases h
  · intro h
    unfold Int.subNatNat
    rw [subZero h]
    exact Int.NonNeg.mk _

theorem pentIntLeNat (a b:Nat) : (Int.ofNat a≤Int.ofNat b) ↔ a≤b := by
  cases a with
  | zero=>exact ⟨fun _=>Nat.zero_le _,fun _=>Int.NonNeg.mk _⟩
  | succ a=>exact pentSubNonNeg (a+1) b

theorem pentIntLtNat (a b:Nat) : (Int.ofNat a<Int.ofNat b) ↔ a<b := pentIntLeNat (a+1) b

theorem pentIntLeNeg (a b:Nat) : (Int.negSucc a≤Int.negSucc b) ↔ b≤a := by
  change Int.NonNeg (Int.subNatNat (a+1) (b+1)) ↔ b≤a
  constructor
  · intro h; exact Nat.le_of_succ_le_succ ((pentIntLeNat (b+1) (a+1)).mp h)
  · intro h; exact (pentIntLeNat (b+1) (a+1)).mpr (Nat.succ_le_succ h)

theorem pentNatNotLeNeg (a b:Nat) : ¬(Int.ofNat a≤Int.negSucc b) := by
  intro h
  cases a with
  | zero=>change Int.NonNeg (Int.negSucc b) at h; cases h
  | succ a=>change Int.NonNeg (Int.negSucc (b+a+1)) at h; cases h

theorem pentIntLtNeg (a b:Nat) (h:Int.negSucc a<Int.negSucc b) : b<a := by
  cases a with
  | zero=>exact False.elim (pentNatNotLeNeg 0 b h)
  | succ a=>exact Nat.succ_le_succ ((pentIntLeNeg a b).mp h)

theorem pentIntNatNotLtNeg (a b:Nat) : ¬(Int.ofNat a<Int.negSucc b) := pentNatNotLeNeg (a+1) b

theorem pentNonnegPos (a:Nat) : (0:Int)≤Int.ofNat a := (pentIntLeNat 0 a).mpr (Nat.zero_le _)

theorem pentPosPositiveValue (pl:PentPosDivision) (law:PentPosPositive) (t:Nat) : 0<cleanPentagonal (Int.ofNat (t+1)) := (nLtIff _ _).mp (law t _ (pentPosGraph pl t))

theorem pentNegPositiveValue (ml:PentNegDivision) (law:PentNegPositive) (t:Nat) : 0<cleanPentagonal (Int.negSucc t) := (nLtIff _ _).mp (law t _ (pentNegGraph ml t))

theorem pentPosStrictValue (pl:PentPosDivision) (law:PentPosStrict) (t u:Nat) (h:t<u) : cleanPentagonal (Int.ofNat (t+1))<cleanPentagonal (Int.ofNat (u+1)) := (nLtIff _ _).mp (law t u _ _ ((nLtIff _ _).mpr h) (pentPosGraph pl t) (pentPosGraph pl u))

theorem pentNegStrictValue (ml:PentNegDivision) (law:PentNegStrict) (t u:Nat) (h:t<u) : cleanPentagonal (Int.negSucc t)<cleanPentagonal (Int.negSucc u) := (nLtIff _ _).mp (law t u _ _ ((nLtIff _ _).mpr h) (pentNegGraph ml t) (pentNegGraph ml u))

theorem pentIndexEq (f:Nat→Nat) (strict:∀ t u,t<u→f t<f u) (t u:Nat) (h:f t=f u) : t=u := by
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt; intro e
    exact Nat.not_lt_of_ge (Nat.le_of_eq h) (strict u t e)
  · apply Nat.le_of_not_gt; intro e
    exact Nat.not_lt_of_ge (Nat.le_of_eq h.symm) (strict t u e)

theorem pentInjectiveValue (pl:PentPosDivision) (ml:PentNegDivision) (ps:PentPosStrict) (ms:PentNegStrict) (pp:PentPosPositive) (mp:PentNegPositive) (dj:PentDisjoint) (a b:Int) (h:cleanPentagonal a=cleanPentagonal b) : a=b := by
  cases a with
  | ofNat a=>
    cases a with
    | zero=>
      cases b with
      | ofNat b=>cases b with | zero=>rfl | succ b=>exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq h.symm) (pentPosPositiveValue pl pp b))
      | negSucc b=>exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq h.symm) (pentNegPositiveValue ml mp b))
    | succ a=>
      cases b with
      | ofNat b=>
        cases b with
        | zero=>exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq h) (pentPosPositiveValue pl pp a))
        | succ b=>exact congrArg (fun i=>Int.ofNat (i+1)) (pentIndexEq (fun i=>cleanPentagonal (Int.ofNat (i+1))) (pentPosStrictValue pl ps) a b h)
      | negSucc b=>exact False.elim (dj a b _ _ (pentPosGraph pl a) (pentNegGraph ml b) h)
  | negSucc a=>
    cases b with
    | ofNat b=>
      cases b with
      | zero=>exact False.elim (Nat.not_lt_of_ge (Nat.le_of_eq h) (pentNegPositiveValue ml mp a))
      | succ b=>exact False.elim (dj b a _ _ (pentPosGraph pl b) (pentNegGraph ml a) h.symm)
    | negSucc b=>exact congrArg Int.negSucc (pentIndexEq (fun i=>cleanPentagonal (Int.negSucc i)) (pentNegStrictValue ml ms) a b h)

theorem pentLtNegValue (pl:PentPosDivision) (ml:PentNegDivision) (law:PentPosNeg) (k:Int) (h:0<k) : cleanPentagonal k<cleanPentagonal (-k) := by
  cases k with
  | negSucc t=>exact False.elim (pentIntNatNotLtNeg 0 t h)
  | ofNat n=>
    cases n with
    | zero=>exact False.elim (Nat.not_lt_zero _ ((pentIntLtNat 0 0).mp h))
    | succ t=>exact (nLtIff _ _).mp (law t _ _ (pentPosGraph pl t) (pentNegGraph ml t))

theorem pentNegLtNextValue (pl:PentPosDivision) (ml:PentNegDivision) (pp:PentPosPositive) (law:PentNegNext) (k:Int) (h:0≤k) : cleanPentagonal (-k)<cleanPentagonal (k+1) := by
  cases k with
  | negSucc t=>exact False.elim (pentNatNotLeNeg 0 t h)
  | ofNat n=>
    cases n with
    | zero=>exact pentPosPositiveValue pl pp 0
    | succ t=>exact (nLtIff _ _).mp (law t _ _ (pentNegGraph ml t) (pentPosGraph pl (t+1)))

theorem pentMonoValue (pl:PentPosDivision) (pp:PentPosPositive) (ps:PentPosStrict) (a b:Int) (ha:0≤a) (hb:0≤b) (h:a<b) : cleanPentagonal a<cleanPentagonal b := by
  cases a with
  | negSucc a=>exact False.elim (pentNatNotLeNeg 0 a ha)
  | ofNat a=>
    cases b with
    | negSucc b=>exact False.elim (pentNatNotLeNeg 0 b hb)
    | ofNat b=>
      have hab: a<b := (pentIntLtNat a b).mp h
      cases a with
      | zero=>cases b with | zero=>exact False.elim (Nat.not_lt_zero _ hab) | succ b=>exact pentPosPositiveValue pl pp b
      | succ a=>cases b with | zero=>exact False.elim (Nat.not_lt_zero _ hab) | succ b=>exact pentPosStrictValue pl ps a b (Nat.lt_of_succ_lt_succ hab)

theorem pentAntiValue (ml:PentNegDivision) (mp:PentNegPositive) (ms:PentNegStrict) (a b:Int) (ha:a≤0) (hb:b≤0) (h:a<b) : cleanPentagonal b<cleanPentagonal a := by
  cases a with
  | ofNat a=>
    have e:a=0 := Nat.le_antisymm ((pentIntLeNat a 0).mp ha) (Nat.zero_le _)
    cases e
    cases b with
    | ofNat b=>
      have e:b=0 := Nat.le_antisymm ((pentIntLeNat b 0).mp hb) (Nat.zero_le _)
      cases e
      exact False.elim (Nat.not_lt_zero _ ((pentIntLtNat 0 0).mp h))
    | negSucc b=>exact False.elim (pentIntNatNotLtNeg 0 b h)
  | negSucc a=>
    cases b with
    | ofNat b=>
      have e:b=0 := Nat.le_antisymm ((pentIntLeNat b 0).mp hb) (Nat.zero_le _)
      cases e
      exact pentNegPositiveValue ml mp a
    | negSucc b=>exact pentNegStrictValue ml ms b a (pentIntLtNeg a b h)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem scopeExact_def : ∀ k:Int,Peanlib.ScopeListSum.cleanPentagonal k=Int.toNat (Int.ediv (Peanlib.ScopeListSum.cleanPentNumerator k) 2) := by
  intro k
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro pl rest
  apply rest
  intro ml rest
  apply rest
  intro ps rest
  apply rest
  intro ms rest
  apply rest
  intro pp rest
  apply rest
  intro mp rest
  apply rest
  intro pn rest
  apply rest
  intro nn dj
  exact bad (pentDefValue pl ml k)

theorem scopeExact_neg : ∀ k:Int,Peanlib.ScopeListSum.cleanPentagonal (-k)=Int.toNat (Int.ediv (Peanlib.ScopeListSum.cleanPentPlusNumerator k) 2) := by
  intro k
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro pl rest
  apply rest
  intro ml rest
  apply rest
  intro ps rest
  apply rest
  intro ms rest
  apply rest
  intro pp rest
  apply rest
  intro mp rest
  apply rest
  intro pn rest
  apply rest
  intro nn dj
  exact bad (pentNegValue pl ml k)

theorem scopeExact_cast : ∀ k:Int,Int.ofNat (Peanlib.ScopeListSum.cleanPentagonal k)=Int.ediv (Peanlib.ScopeListSum.cleanPentNumerator k) 2 := by
  intro k
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro pl rest
  apply rest
  intro ml rest
  apply rest
  intro ps rest
  apply rest
  intro ms rest
  apply rest
  intro pp rest
  apply rest
  intro mp rest
  apply rest
  intro pn rest
  apply rest
  intro nn dj
  exact bad (pentNatCastValue pl ml k)

theorem scopeExact_double : ∀ k:Int,Int.mul 2 (Int.ofNat (Peanlib.ScopeListSum.cleanPentagonal k))=Peanlib.ScopeListSum.cleanPentNumerator k := by
  intro k
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro pl rest
  apply rest
  intro ml rest
  apply rest
  intro ps rest
  apply rest
  intro ms rest
  apply rest
  intro pp rest
  apply rest
  intro mp rest
  apply rest
  intro pn rest
  apply rest
  intro nn dj
  exact bad (pentDoubleValue pl ml k)

theorem scopeExact_double_neg : ∀ k:Int,Int.mul 2 (Int.ofNat (Peanlib.ScopeListSum.cleanPentagonal (-k)))=Peanlib.ScopeListSum.cleanPentPlusNumerator k := by
  intro k
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro pl rest
  apply rest
  intro ml rest
  apply rest
  intro ps rest
  apply rest
  intro ms rest
  apply rest
  intro pp rest
  apply rest
  intro mp rest
  apply rest
  intro pn rest
  apply rest
  intro nn dj
  exact bad (pentDoubleNegValue pl ml k)

theorem scopeExact_injective : ∀ {a b:Int}, Peanlib.ScopeListSum.cleanPentagonal a=Peanlib.ScopeListSum.cleanPentagonal b → a=b := by
  intro a b h
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro pl rest
  apply rest
  intro ml rest
  apply rest
  intro ps rest
  apply rest
  intro ms rest
  apply rest
  intro pp rest
  apply rest
  intro mp rest
  apply rest
  intro pn rest
  apply rest
  intro nn dj
  exact bad (pentInjectiveValue pl ml ps ms pp mp dj a b h)

theorem scopeExact_lt_neg : ∀ {k:Int},0<k→Peanlib.ScopeListSum.cleanPentagonal k<Peanlib.ScopeListSum.cleanPentagonal (-k) := by
  intro k h
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro pl rest
  apply rest
  intro ml rest
  apply rest
  intro ps rest
  apply rest
  intro ms rest
  apply rest
  intro pp rest
  apply rest
  intro mp rest
  apply rest
  intro pn rest
  apply rest
  intro nn dj
  exact bad (pentLtNegValue pl ml pn k h)

theorem scopeExact_neg_next : ∀ {k:Int},0≤k→Peanlib.ScopeListSum.cleanPentagonal (-k)<Peanlib.ScopeListSum.cleanPentagonal (k+1) := by
  intro k h
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro pl rest
  apply rest
  intro ml rest
  apply rest
  intro ps rest
  apply rest
  intro ms rest
  apply rest
  intro pp rest
  apply rest
  intro mp rest
  apply rest
  intro pn rest
  apply rest
  intro nn dj
  exact bad (pentNegLtNextValue pl ml pp nn k h)

theorem scopeExact_mono : ∀ {a:Int},0≤a → ∀ {b:Int},0≤b→a<b→Peanlib.ScopeListSum.cleanPentagonal a<Peanlib.ScopeListSum.cleanPentagonal b := by
  intro a ha b hb h
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro pl rest
  apply rest
  intro ml rest
  apply rest
  intro ps rest
  apply rest
  intro ms rest
  apply rest
  intro pp rest
  apply rest
  intro mp rest
  apply rest
  intro pn rest
  apply rest
  intro nn dj
  exact bad (pentMonoValue pl pp ps a b ha hb h)

theorem scopeExact_anti : ∀ {a:Int},a≤0 → ∀ {b:Int},b≤0→a<b→Peanlib.ScopeListSum.cleanPentagonal b<Peanlib.ScopeListSum.cleanPentagonal a := by
  intro a ha b hb h
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro pl rest
  apply rest
  intro ml rest
  apply rest
  intro ps rest
  apply rest
  intro ms rest
  apply rest
  intro pp rest
  apply rest
  intro mp rest
  apply rest
  intro pn rest
  apply rest
  intro nn dj
  exact bad (pentAntiValue ml mp ms a b ha hb h)

theorem scopeExact_inj : ∀ {a b:Int},Peanlib.ScopeListSum.cleanPentagonal a=Peanlib.ScopeListSum.cleanPentagonal b↔a=b := by
  intro a b
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro pl rest
    apply rest
    intro ml rest
    apply rest
    intro ps rest
    apply rest
    intro ms rest
    apply rest
    intro pp rest
    apply rest
    intro mp rest
    apply rest
    intro pn rest
    apply rest
    intro nn dj
    exact bad (pentInjectiveValue pl ml ps ms pp mp dj a b h)
  · intro h; exact congrArg cleanPentagonal h

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_def
#print axioms Peanlib.ScopeListSum.scopeExact_neg
#print axioms Peanlib.ScopeListSum.scopeExact_cast
#print axioms Peanlib.ScopeListSum.scopeExact_double
#print axioms Peanlib.ScopeListSum.scopeExact_double_neg
#print axioms Peanlib.ScopeListSum.scopeExact_injective
#print axioms Peanlib.ScopeListSum.scopeExact_lt_neg
#print axioms Peanlib.ScopeListSum.scopeExact_neg_next
#print axioms Peanlib.ScopeListSum.scopeExact_mono
#print axioms Peanlib.ScopeListSum.scopeExact_anti
#print axioms Peanlib.ScopeListSum.scopeExact_inj
