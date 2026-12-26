import Mathlib.Data.Tree.Basic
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
open BinaryTree
universe u

theorem binaryLeftAddLeCancel (a b c:Nat) (h:a+b≤a+c) : b≤c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add,Nat.succ_add] at h; exact ih (Nat.le_of_succ_le_succ h)
abbrev BinaryMetricRow := Nat×Nat×Nat

def binaryRowRead : List BinaryMetricRow→Nat→BinaryMetricRow
  | [],_ => (0,1,0)
  | a::_,0=>a
  | _::l,i+1=>binaryRowRead l i

theorem binaryRowLengthApp (l r:List BinaryMetricRow) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem binaryRowReadLeft (l r:List BinaryMetricRow) (i:Nat) (h:i<l.length) : binaryRowRead (l++r) i=binaryRowRead l i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem binaryRowReadShift (l r:List BinaryMetricRow) (i:Nat) : binaryRowRead (l++r) (l.length+i)=binaryRowRead r i := by
  induction l with
  | nil=>change binaryRowRead r (0+i)=_; rw [Nat.zero_add]
  | cons a l ih=>change binaryRowRead (a::(l++r)) (l.length+1+i)=_; rw [Nat.succ_add]; exact ih

abbrev binaryRowJoin (a b:BinaryMetricRow) : BinaryMetricRow := (a.1+b.1+1,a.2.1+b.2.1,max a.2.2 b.2.2+1)
abbrev BinaryRowsValid (l:List BinaryMetricRow) := ∀ i:Nat,i<l.length→binaryRowRead l i=(0,1,0) ∨ ∃ j k:Nat,j<i ∧ k<i ∧ binaryRowRead l i=binaryRowJoin (binaryRowRead l j) (binaryRowRead l k)

theorem binaryRowsValidAppend (l r:List BinaryMetricRow) (hl:BinaryRowsValid l) (hr:BinaryRowsValid r) : BinaryRowsValid (l++r) := by
  intro i hi
  by_cases il:i<l.length
  · rw [binaryRowReadLeft l r i il]
    cases hl i il with
    | inl e=>exact Or.inl e
    | inr h=>
      obtain ⟨j,k,hj,hk,e⟩:=h
      refine Or.inr ⟨j,k,hj,hk,?_⟩
      rw [binaryRowReadLeft l r j (Nat.lt_trans hj il),binaryRowReadLeft l r k (Nat.lt_trans hk il)]
      exact e
  · let v:=i-l.length
    have e:l.length+v=i := addSub (Nat.le_of_not_gt il)
    have iv:v<r.length := by
      rw [binaryRowLengthApp,←e] at hi
      exact binaryLeftAddLeCancel l.length (v+1) r.length hi
    rw [←e,binaryRowReadShift]
    cases hr v iv with
    | inl h=>exact Or.inl h
    | inr h=>
      obtain ⟨j,k,hj,hk,eq⟩:=h
      refine Or.inr ⟨l.length+j,l.length+k,Nat.add_lt_add_left hj _,Nat.add_lt_add_left hk _,?_⟩
      rw [binaryRowReadShift,binaryRowReadShift]
      exact eq

theorem binaryRowsValidSnoc (l:List BinaryMetricRow) (v:BinaryMetricRow) (hl:BinaryRowsValid l) (j k:Nat) (hj:j<l.length) (hk:k<l.length) (e:v=binaryRowJoin (binaryRowRead l j) (binaryRowRead l k)) : BinaryRowsValid (l++[v]) := by
  intro i hi
  by_cases il:i<l.length
  · rw [binaryRowReadLeft l [v] i il]
    cases hl i il with
    | inl h=>exact Or.inl h
    | inr h=>
      obtain ⟨u,w,hu,hw,he⟩:=h
      refine Or.inr ⟨u,w,hu,hw,?_⟩
      rw [binaryRowReadLeft l [v] u (Nat.lt_trans hu il),binaryRowReadLeft l [v] w (Nat.lt_trans hw il)]
      exact he
  · have he:i=l.length := Nat.le_antisymm (Nat.le_of_lt_succ (Eq.mp (congrArg (Nat.lt i) (binaryRowLengthApp l [v])) hi)) (Nat.le_of_not_gt il)
    rw [he]
    refine Or.inr ⟨j,k,hj,hk,?_⟩
    rw [binaryRowReadLeft l [v] j hj,binaryRowReadLeft l [v] k hk]
    exact (binaryRowReadShift l [v] 0).trans e

abbrev BinaryRowsWitness {α:Type u} (t:BinaryTree α) := ∃ l:List BinaryMetricRow,∃ n:Nat,l.length=n+1 ∧ BinaryRowsValid l ∧ binaryRowRead l n=(t.numNodes,t.numLeaves,t.height)

theorem binaryRowsLeaf {α:Type u} : BinaryRowsWitness (BinaryTree.nil : BinaryTree α) := by
  refine ⟨[(0,1,0)],0,rfl,?_,rfl⟩
  intro i hi
  cases i with
  | zero=>exact Or.inl rfl
  | succ i=>exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))

theorem binaryRowsJoin {α:Type u} (v:α) (a b:BinaryTree α) (wl:BinaryRowsWitness a) (wr:BinaryRowsWitness b) : BinaryRowsWitness (BinaryTree.node v a b) := by
  obtain ⟨l,n,ln,lv,le⟩:=wl
  obtain ⟨r,m,rm,rv,re⟩:=wr
  let rows:=l++r
  let t:=BinaryTree.node v a b
  let endRow:BinaryMetricRow:=(t.numNodes,t.numLeaves,t.height)
  have rl:rows.length=l.length+r.length := binaryRowLengthApp l r
  have nn:n<l.length := Eq.mpr (congrArg (Nat.lt n) ln) (Nat.lt_succ_self _)
  have mm:m<r.length := Eq.mpr (congrArg (Nat.lt m) rm) (Nat.lt_succ_self _)
  have nL:n<rows.length := Eq.mpr (congrArg (Nat.lt n) rl) (Nat.lt_of_lt_of_le nn (Nat.le_add_right _ _))
  have mL:l.length+m<rows.length := Eq.mpr (congrArg (Nat.lt (l.length+m)) rl) (Nat.add_lt_add_left mm _)
  have ej:binaryRowRead rows n=(a.numNodes,a.numLeaves,a.height) := (binaryRowReadLeft l r n nn).trans le
  have ek:binaryRowRead rows (l.length+m)=(b.numNodes,b.numLeaves,b.height) := (binaryRowReadShift l r m).trans re
  have er:endRow=binaryRowJoin (binaryRowRead rows n) (binaryRowRead rows (l.length+m)) := by rw [ej,ek]; rfl
  refine ⟨rows++[endRow],rows.length,binaryRowLengthApp rows [endRow],binaryRowsValidSnoc rows endRow (binaryRowsValidAppend l r lv rv) n (l.length+m) nL mL er,?_⟩
  exact binaryRowReadShift rows [endRow] 0

theorem binaryRowsWitness {α:Type u} (t:BinaryTree α) : BinaryRowsWitness t := by
  induction t with
  | nil=>exact binaryRowsLeaf
  | node v a b ih1 ih2=>exact binaryRowsJoin v a b ih1 ih2

abbrev BinaryMetricBranch (a b c d e f i u v w:Nat) := NEx fun j=>NEx fun k=>NEx fun n1=>NEx fun n2=>NEx fun l1=>NEx fun l2=>NEx fun h1=>NEx fun h2=>
    NPair (NLt j i) (NPair (NLt k i) (NPair (Cell a b j n1) (NPair (Cell a b k n2) (NPair (Cell c d j l1) (NPair (Cell c d k l2) (NPair (Cell e f j h1) (NPair (Cell e f k h2) (NPair (u=n1+n2+1) (NPair (v=l1+l2) ((w=h1+1→False)→w=h2+1))))))))))
abbrev BinaryMetricValid (a b c d e f L:Nat) := ∀ i u v w,NLe i L→Cell a b i u→Cell c d i v→Cell e f i w→(NPair (u=0) (NPair (v=1) (w=0))→False)→BinaryMetricBranch a b c d e f i u v w
abbrev BinaryMetricLaw := ∀ a b c d e f L u v w,BinaryMetricValid a b c d e f L→Cell a b L u→Cell c d L v→Cell e f L w→NPair (v=u+1) (NPair (NLt 0 v) (NLe w u))

theorem binPair {P Q:Prop} (p:P) (q:Q) : NPair P Q := fun no=>no p q

theorem binEx {P:Nat→Prop} (i:Nat) (h:P i) : NEx P := fun no=>no i h

theorem binaryMetricsValue {α:Type u} (app:AppendLaw) (law:BinaryMetricLaw) (t:BinaryTree α) : t.numLeaves=t.numNodes+1 ∧ 0<t.numLeaves ∧ t.height≤t.numNodes := by
  obtain ⟨l,n,ln,lv,le⟩:=binaryRowsWitness t
  let A:=fun i=>(binaryRowRead l i).1
  let B:=fun i=>(binaryRowRead l i).2.1
  let C:=fun i=>(binaryRowRead l i).2.2
  apply Decidable.byContradiction; intro bad
  apply tableExists app A l.length
  intro a na; apply na; intro b atab
  apply tableExists app B l.length
  intro c nc; apply nc; intro d btab
  apply tableExists app C l.length
  intro e ne; apply ne; intro f ctab
  have nl:NLt n l.length := (nLtIff _ _).mpr (Eq.mpr (congrArg (Nat.lt n) ln) (Nat.lt_succ_self _))
  have xa:Cell a b n t.numNodes := Eq.mp (congrArg (Cell a b n) (congrArg Prod.fst le)) (atab n nl)
  have xb:Cell c d n t.numLeaves := Eq.mp (congrArg (Cell c d n) (congrArg (fun r:BinaryMetricRow=>r.2.1) le)) (btab n nl)
  have xc:Cell e f n t.height := Eq.mp (congrArg (Cell e f n) (congrArg (fun r:BinaryMetricRow=>r.2.2) le)) (ctab n nl)
  have valid:BinaryMetricValid a b c d e f n := by
    intro i u v w hi hu hv hw notLeaf
    have il:i<l.length := Eq.mpr (congrArg (Nat.lt i) ln) (Nat.lt_succ_of_le ((nLeIff _ _).mp hi))
    have ilp:NLt i l.length := (nLtIff _ _).mpr il
    have eu:=cellUnique hu (atab i ilp)
    have ev:=cellUnique hv (btab i ilp)
    have ew:=cellUnique hw (ctab i ilp)
    cases lv i il with
    | inl h=>exact False.elim (notLeaf (binPair (eu.trans (congrArg Prod.fst h)) (binPair (ev.trans (congrArg (fun r:BinaryMetricRow=>r.2.1) h)) (ew.trans (congrArg (fun r:BinaryMetricRow=>r.2.2) h)))))
    | inr h=>
      obtain ⟨j,k,hj,hk,r⟩:=h
      have jlp:NLt j l.length := (nLtIff _ _).mpr (Nat.lt_trans hj il)
      have klp:NLt k l.length := (nLtIff _ _).mpr (Nat.lt_trans hk il)
      refine binEx j ?_
      refine binEx k ?_
      refine binEx (A j) ?_
      refine binEx (A k) ?_
      refine binEx (B j) ?_
      refine binEx (B k) ?_
      refine binEx (C j) ?_
      refine binEx (C k) ?_
      refine binPair ((nLtIff _ _).mpr hj) ?_
      refine binPair ((nLtIff _ _).mpr hk) ?_
      refine binPair (atab j jlp) ?_
      refine binPair (atab k klp) ?_
      refine binPair (btab j jlp) ?_
      refine binPair (btab k klp) ?_
      refine binPair (ctab j jlp) ?_
      refine binPair (ctab k klp) ?_
      refine binPair (eu.trans (congrArg Prod.fst r)) ?_
      refine binPair (ev.trans (congrArg (fun r:BinaryMetricRow=>r.2.1) r)) ?_
      have he:w=max (C j) (C k)+1 := ew.trans (congrArg (fun r:BinaryMetricRow=>r.2.2) r)
      intro no
      by_cases h:C j≤C k
      · exact he.trans (congrArg Nat.succ (Nat.max_eq_right h))
      · have eq:max (C j) (C k)=C j := if_neg h
        exact False.elim (no (he.trans (congrArg Nat.succ eq)))
  exact law a b c d e f n _ _ _ valid xa xb xc (fun en rest=>rest (fun pos height=>bad ⟨en,(nLtIff _ _).mp pos,(nLeIff _ _).mp height⟩))
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem scopeExact_leaves_nodes : ∀ {α:Type*} (t:BinaryTree α),t.numLeaves=t.numNodes+1 := by
  intro α t
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app law
  exact bad (binaryMetricsValue app law t).1

theorem scopeExact_leaves_pos : ∀ {α:Type*} (t:BinaryTree α),0<t.numLeaves := by
  intro α t
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app law
  exact bad (binaryMetricsValue app law t).2.1

theorem scopeExact_height_nodes : ∀ {α:Type*} (t:BinaryTree α),t.height≤t.numNodes := by
  intro α t
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app law
  exact bad (binaryMetricsValue app law t).2.2

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_leaves_nodes
#print axioms Peanlib.ScopeListSum.scopeExact_leaves_pos
#print axioms Peanlib.ScopeListSum.scopeExact_height_nodes
