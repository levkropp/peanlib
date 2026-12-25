import Mathlib.Combinatorics.Enumerative.Stirling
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



set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
namespace Peanlib.ScopeListSum
abbrev StirNative (m : Bool) (n k : Nat) := if m then Nat.stirlingFirst n k else Nat.stirlingSecond n k
abbrev StirAlpha (m : Bool) : Nat := if m then 1 else 0
abbrev StirBeta (m : Bool) : Nat := if m then 0 else 1
abbrev StirIndex (K i j : Nat) := i*(K+1)+j
abbrev StirCell (a b K i j x : Nat) := Cell a b (StirIndex K i j) x
abbrev StirWeight (A B i j : Nat) := A*i+B*j
abbrev StirOrigin (a b K : Nat) := StirCell a b K 0 0 1
abbrev StirRowZero (a b K : Nat) := ∀ j,NLt 0 j→NLe j K→StirCell a b K 0 j 0
abbrev StirColZero (a b N K : Nat) := ∀ i,NLt i N→StirCell a b K (i+1) 0 0
abbrev StirStep (a b N K A B : Nat) := ∀ i j k x y,NLt i N→NLe j K→j=k+1→StirCell a b K i j x→StirCell a b K i k y→StirCell a b K (i+1) j (StirWeight A B i j*x+y)
abbrev StirOff (a b N K A B : Nat) := ∀ i,NLe i N→∀ j x,NLe j K→NLt i j→StirCell a b K i j x→x=0
abbrev StirDiag (a b N K A B : Nat) := ∀ i,NLe i N→NLe i K→∀ x,StirCell a b K i i x→x=1
abbrev StirOffLaw := ∀ a b N K A B,StirOrigin a b K→StirRowZero a b K→StirColZero a b N K→StirStep a b N K A B→StirOff a b N K A B
abbrev StirDiagLaw := ∀ a b N K A B,StirOrigin a b K→StirRowZero a b K→StirColZero a b N K→StirStep a b N K A B→StirDiag a b N K A B

theorem stirNativeStep (m : Bool) (i j : Nat) : StirNative m (i+1) (j+1)=StirWeight (StirAlpha m) (StirBeta m) i (j+1)*StirNative m i (j+1)+StirNative m i j := by
  cases m
  · change (j+1)*Nat.stirlingSecond i (j+1)+Nat.stirlingSecond i j=(0*i+1*(j+1))*Nat.stirlingSecond i (j+1)+Nat.stirlingSecond i j
    rw [Nat.zero_mul,Nat.one_mul,Nat.zero_add]
  · change i*Nat.stirlingFirst i (j+1)+Nat.stirlingFirst i j=(1*i+0*(j+1))*Nat.stirlingFirst i (j+1)+Nat.stirlingFirst i j
    rw [Nat.zero_mul,Nat.one_mul,Nat.add_zero] <;> rfl

theorem stirNativeOrigin (m : Bool) : StirNative m 0 0=1 := by cases m <;> rfl

theorem stirNativeRowZero (m : Bool) (j : Nat) (h:0<j) : StirNative m 0 j=0 := by
  cases j with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ j => cases m <;> rfl

theorem stirNativeColZero (m : Bool) (i : Nat) : StirNative m (i+1) 0=0 := by cases m <;> rfl

theorem stirIndexRead (K i j : Nat) (hj:j≤K) : StirIndex K i j/(K+1)=i ∧ StirIndex K i j%(K+1)=j := by
  let z := StirIndex K i j
  have e := splitNat (Nat.zero_lt_succ K) z
  have he : (K+1)*(z/(K+1))+z%(K+1)=(K+1)*i+j := e.trans (congrArg (·+j) (Nat.mul_comm i (K+1)))
  exact splitUnique (Nat.mod_lt z (Nat.zero_lt_succ K)) (Nat.lt_succ_of_le hj) he

theorem stirIndexBound (N K i j : Nat) (hi:i≤N) (hj:j≤K) : StirIndex K i j < (N+1)*(K+1) := by
  have le := Nat.mul_le_mul_right (K+1) (Nat.succ_le_succ hi)
  have e : i*(K+1)+(K+1)=(i+1)*(K+1) := by rw [Nat.mul_comm i (K+1),Nat.mul_comm (i+1) (K+1),Nat.mul_succ]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le hj) _) (Eq.mpr (congrArg (·≤(N+1)*(K+1)) e) le)

abbrev StirNativeCells (m : Bool) (a b N K : Nat) := ∀ i j, NLe i N→NLe j K→StirCell a b K i j (StirNative m i j)

theorem stirRectWitness (app : AppendLaw) (m : Bool) (N K : Nat) (no : ∀ a b, StirOrigin a b K→StirRowZero a b K→StirColZero a b N K→StirStep a b N K (StirAlpha m) (StirBeta m)→StirNativeCells m a b N K→False) : False := by
  let f := fun z=>StirNative m (z/(K+1)) (z%(K+1))
  apply tableExists app f ((N+1)*(K+1))
  intro a na
  apply na
  intro b tab
  have cells : StirNativeCells m a b N K := by
    intro i j hi hj
    have h := stirIndexRead K i j ((nLeIff _ _).mp hj)
    have t := tab (StirIndex K i j) ((nLtIff _ _).mpr (stirIndexBound N K i j ((nLeIff _ _).mp hi) ((nLeIff _ _).mp hj)))
    change Cell a b (StirIndex K i j) (StirNative m (StirIndex K i j/(K+1)) (StirIndex K i j%(K+1))) at t
    rw [h.1,h.2] at t; exact t
  have o : StirOrigin a b K := Eq.mp (congrArg (StirCell a b K 0 0) (stirNativeOrigin m)) (cells 0 0 ((nLeIff _ _).mpr (Nat.zero_le N)) ((nLeIff _ _).mpr (Nat.zero_le K)))
  have r : StirRowZero a b K := fun j hj hK=>Eq.mp (congrArg (StirCell a b K 0 j) (stirNativeRowZero m j ((nLtIff _ _).mp hj))) (cells 0 j ((nLeIff _ _).mpr (Nat.zero_le N)) hK)
  have c : StirColZero a b N K := fun i hi=>Eq.mp (congrArg (StirCell a b K (i+1) 0) (stirNativeColZero m i)) (cells (i+1) 0 hi ((nLeIff _ _).mpr (Nat.zero_le K)))
  have step : StirStep a b N K (StirAlpha m) (StirBeta m) := by
    intro i j k x y hi hj e hx hy
    subst j
    have pi := (nLtIff _ _).mp hi
    have pk := (nLeIff _ _).mp hj
    have xi := cellUnique hx (cells i (k+1) ((nLeIff _ _).mpr (Nat.le_of_lt pi)) hj)
    have yi := cellUnique hy (cells i k ((nLeIff _ _).mpr (Nat.le_of_lt pi)) ((nLeIff _ _).mpr (Nat.le_trans (Nat.le_succ _) pk)))
    rw [xi,yi]
    exact Eq.mp (congrArg (StirCell a b K (i+1) (k+1)) (stirNativeStep m i k)) (cells (i+1) (k+1) hi hj)
  exact no a b o r c step cells

theorem stirOffValue (app:AppendLaw) (law:StirOffLaw) (m:Bool) (n k:Nat) (h:n<k) : StirNative m n k=0 := by
  apply Decidable.byContradiction; intro bad
  apply stirRectWitness app m n k
  intro a b o r c step cells
  exact bad (law a b n k (StirAlpha m) (StirBeta m) o r c step n ((nLeIff _ _).mpr (Nat.le_refl _)) k _ ((nLeIff _ _).mpr (Nat.le_refl _)) ((nLtIff _ _).mpr h) (cells n k ((nLeIff _ _).mpr (Nat.le_refl _)) ((nLeIff _ _).mpr (Nat.le_refl _))))

theorem stirDiagValue (app:AppendLaw) (law:StirDiagLaw) (m:Bool) (n:Nat) : StirNative m n n=1 := by
  apply Decidable.byContradiction; intro bad
  apply stirRectWitness app m n n
  intro a b o r c step cells
  exact bad (law a b n n (StirAlpha m) (StirBeta m) o r c step n ((nLeIff _ _).mpr (Nat.le_refl _)) ((nLeIff _ _).mpr (Nat.le_refl _)) _ (cells n n ((nLeIff _ _).mpr (Nat.le_refl _)) ((nLeIff _ _).mpr (Nat.le_refl _))))
abbrev StirOriginOut := ∀ a b K x,StirOrigin a b K→StirCell a b K 0 0 x→x=1
abbrev StirRowOut := ∀ a b K j x,StirRowZero a b K→NLt 0 j→NLe j K→StirCell a b K 0 j x→x=0
abbrev StirColOut := ∀ a b N K i x,StirColZero a b N K→NLt i N→StirCell a b K (i+1) 0 x→x=0
abbrev StirStepOut := ∀ a b N K A B i j k x y z,StirStep a b N K A B→NLt i N→NLe j K→j=k+1→StirCell a b K i j x→StirCell a b K i k y→StirCell a b K (i+1) j z→z=StirWeight A B i j*x+y

theorem stirOriginValue (app:AppendLaw) (law:StirOriginOut) (m:Bool) : StirNative m 0 0=1 := by
  apply Decidable.byContradiction; intro bad
  apply stirRectWitness app m 0 0
  intro a b o r c step cells
  have le0 := (nLeIff 0 0).mpr (Nat.le_refl 0)
  exact bad (law a b 0 _ o (cells 0 0 le0 le0))

theorem stirRowValue (app:AppendLaw) (law:StirRowOut) (m:Bool) (k:Nat) : StirNative m 0 (k+1)=0 := by
  apply Decidable.byContradiction; intro bad
  apply stirRectWitness app m 0 (k+1)
  intro a b o r c step cells
  have hi := (nLeIff 0 0).mpr (Nat.le_refl 0)
  have hj := (nLeIff (k+1) (k+1)).mpr (Nat.le_refl _)
  exact bad (law a b (k+1) (k+1) _ r ((nLtIff _ _).mpr (Nat.zero_lt_succ _)) hj (cells 0 (k+1) hi hj))

theorem stirColValue (app:AppendLaw) (law:StirColOut) (m:Bool) (n:Nat) : StirNative m (n+1) 0=0 := by
  apply Decidable.byContradiction; intro bad
  apply stirRectWitness app m (n+1) 0
  intro a b o r c step cells
  have hi := (nLeIff (n+1) (n+1)).mpr (Nat.le_refl _)
  have hj := (nLeIff 0 0).mpr (Nat.le_refl 0)
  exact bad (law a b (n+1) 0 n _ c hi (cells (n+1) 0 hi hj))

theorem stirStepValue (app:AppendLaw) (law:StirStepOut) (m:Bool) (n k:Nat) : StirNative m (n+1) (k+1)=StirWeight (StirAlpha m) (StirBeta m) n (k+1)*StirNative m n (k+1)+StirNative m n k := by
  apply Decidable.byContradiction; intro bad
  apply stirRectWitness app m (n+1) (k+1)
  intro a b o r c step cells
  have hi := (nLeIff (n+1) (n+1)).mpr (Nat.le_refl _)
  have hj := (nLeIff (k+1) (k+1)).mpr (Nat.le_refl _)
  have pi := (nLeIff n (n+1)).mpr (Nat.le_succ _)
  have pj := (nLeIff k (k+1)).mpr (Nat.le_succ _)
  exact bad (law a b (n+1) (k+1) (StirAlpha m) (StirBeta m) n (k+1) k _ _ _ step hi hj rfl (cells n (k+1) pi hj) (cells n k pi pj) (cells (n+1) (k+1) hi hj))

theorem stirFirstStepValue (app:AppendLaw) (law:StirStepOut) (n k:Nat) : Nat.stirlingFirst (n+1) (k+1)=n*Nat.stirlingFirst n (k+1)+Nat.stirlingFirst n k := by
  have h:=stirStepValue app law true n k
  change Nat.stirlingFirst (n+1) (k+1)=(1*n+0*(k+1))*Nat.stirlingFirst n (k+1)+Nat.stirlingFirst n k at h
  rw [Nat.one_mul,Nat.zero_mul,Nat.add_zero] at h
  exact h

theorem stirSecondStepValue (app:AppendLaw) (law:StirStepOut) (n k:Nat) : Nat.stirlingSecond (n+1) (k+1)=(k+1)*Nat.stirlingSecond n (k+1)+Nat.stirlingSecond n k := by
  have h:=stirStepValue app law false n k
  change Nat.stirlingSecond (n+1) (k+1)=(0*n+1*(k+1))*Nat.stirlingSecond n (k+1)+Nat.stirlingSecond n k at h
  rw [Nat.zero_mul,Nat.one_mul,Nat.zero_add] at h
  exact h
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem digits_exact_first_zero : Nat.stirlingFirst 0 0=1 := by
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro off rest
  apply rest
  intro diag rest
  apply rest
  intro origin rest
  apply rest
  intro row rest
  apply rest
  intro col step
  exact bad (stirOriginValue app origin true)

theorem digits_exact_first_succ_succ : ∀ n k:Nat,Nat.stirlingFirst (n+1) (k+1)=n*Nat.stirlingFirst n (k+1)+Nat.stirlingFirst n k := by
  intro n k
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro off rest
  apply rest
  intro diag rest
  apply rest
  intro origin rest
  apply rest
  intro row rest
  apply rest
  intro col step
  exact bad (stirFirstStepValue app step n k)

theorem digits_exact_first_succ_left : ∀ n k:Nat,k≠0→Nat.stirlingFirst (n+1) k=n*Nat.stirlingFirst n k+Nat.stirlingFirst n (k-1) := by
  intro n k hk
  cases k with
  | zero => exact False.elim (hk rfl)
  | succ k =>
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro app rest
    apply rest
    intro off rest
    apply rest
    intro diag rest
    apply rest
    intro origin rest
    apply rest
    intro row rest
    apply rest
    intro col step
    exact bad (stirFirstStepValue app step n k)

theorem digits_exact_first_succ_right : ∀ n k:Nat,n≠0→Nat.stirlingFirst n (k+1)=(n-1)*Nat.stirlingFirst (n-1) (k+1)+Nat.stirlingFirst (n-1) k := by
  intro n k hn
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro app rest
    apply rest
    intro off rest
    apply rest
    intro diag rest
    apply rest
    intro origin rest
    apply rest
    intro row rest
    apply rest
    intro col step
    exact bad (stirFirstStepValue app step n k)

theorem digits_exact_first_eq_zero_of_lt : ∀ {n k:Nat},n<k→Nat.stirlingFirst n k=0 := by
  intro n k h
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro off rest
  apply rest
  intro diag rest
  apply rest
  intro origin rest
  apply rest
  intro row rest
  apply rest
  intro col step
  exact bad (stirOffValue app off true n k h)

theorem digits_exact_first_self : ∀ n:Nat,Nat.stirlingFirst n n=1 := by
  intro n
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro off rest
  apply rest
  intro diag rest
  apply rest
  intro origin rest
  apply rest
  intro row rest
  apply rest
  intro col step
  exact bad (stirDiagValue app diag true n)

theorem digits_exact_second_zero : Nat.stirlingSecond 0 0=1 := by
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro off rest
  apply rest
  intro diag rest
  apply rest
  intro origin rest
  apply rest
  intro row rest
  apply rest
  intro col step
  exact bad (stirOriginValue app origin false)

theorem digits_exact_second_succ_succ : ∀ n k:Nat,Nat.stirlingSecond (n+1) (k+1)=(k+1)*Nat.stirlingSecond n (k+1)+Nat.stirlingSecond n k := by
  intro n k
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro off rest
  apply rest
  intro diag rest
  apply rest
  intro origin rest
  apply rest
  intro row rest
  apply rest
  intro col step
  exact bad (stirSecondStepValue app step n k)

theorem digits_exact_second_succ_left : ∀ n k:Nat,k≠0→Nat.stirlingSecond (n+1) k=k*Nat.stirlingSecond n k+Nat.stirlingSecond n (k-1) := by
  intro n k hk
  cases k with
  | zero => exact False.elim (hk rfl)
  | succ k =>
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro app rest
    apply rest
    intro off rest
    apply rest
    intro diag rest
    apply rest
    intro origin rest
    apply rest
    intro row rest
    apply rest
    intro col step
    exact bad (stirSecondStepValue app step n k)

theorem digits_exact_second_succ_right : ∀ n k:Nat,n≠0→Nat.stirlingSecond n (k+1)=(k+1)*Nat.stirlingSecond (n-1) (k+1)+Nat.stirlingSecond (n-1) k := by
  intro n k hn
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro app rest
    apply rest
    intro off rest
    apply rest
    intro diag rest
    apply rest
    intro origin rest
    apply rest
    intro row rest
    apply rest
    intro col step
    exact bad (stirSecondStepValue app step n k)

theorem digits_exact_second_eq_zero_of_lt : ∀ {n k:Nat},n<k→Nat.stirlingSecond n k=0 := by
  intro n k h
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro off rest
  apply rest
  intro diag rest
  apply rest
  intro origin rest
  apply rest
  intro row rest
  apply rest
  intro col step
  exact bad (stirOffValue app off false n k h)

theorem digits_exact_second_self : ∀ n:Nat,Nat.stirlingSecond n n=1 := by
  intro n
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro off rest
  apply rest
  intro diag rest
  apply rest
  intro origin rest
  apply rest
  intro row rest
  apply rest
  intro col step
  exact bad (stirDiagValue app diag false n)

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.digits_exact_first_zero
#print axioms Peanlib.ScopeListSum.digits_exact_first_succ_succ
#print axioms Peanlib.ScopeListSum.digits_exact_first_succ_left
#print axioms Peanlib.ScopeListSum.digits_exact_first_succ_right
#print axioms Peanlib.ScopeListSum.digits_exact_first_eq_zero_of_lt
#print axioms Peanlib.ScopeListSum.digits_exact_first_self
#print axioms Peanlib.ScopeListSum.digits_exact_second_zero
#print axioms Peanlib.ScopeListSum.digits_exact_second_succ_succ
#print axioms Peanlib.ScopeListSum.digits_exact_second_succ_left
#print axioms Peanlib.ScopeListSum.digits_exact_second_succ_right
#print axioms Peanlib.ScopeListSum.digits_exact_second_eq_zero_of_lt
#print axioms Peanlib.ScopeListSum.digits_exact_second_self
