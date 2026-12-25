import Mathlib.Data.List.Range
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

def readBlock : List (List Nat) → Nat → List Nat
  | [], _ => []
  | x::_,0 => x
  | _::l,i+1 => readBlock l i

theorem readBlockMap (f : List Nat → List Nat) (l : List (List Nat)) (i : Nat) (h : i<l.length) :
    readBlock (l.map f) i=f (readBlock l i) := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem rangesOuterLen (l : List Nat) : l.ranges.length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change ((l.ranges.map (List.map (a+·))).length+1)=l.length+1
    exact congrArg Nat.succ ((mapLen _ _).trans ih)

theorem rangeLoopMembership (n : Nat) (acc : List Nat) {x : Nat} (h : x∈List.range.loop n acc) :
    x<n ∨ x∈acc := by
  induction n generalizing acc with
  | zero => exact Or.inr h
  | succ n ih =>
    change x∈List.range.loop n (n::acc) at h
    cases ih (n::acc) h with
    | inl h => exact Or.inl (Nat.lt_trans h (Nat.lt_succ_self n))
    | inr h =>
      cases h with
      | head => exact Or.inl (Nat.lt_succ_self _)
      | tail _ h => exact Or.inr h

theorem rangeMemLt (n : Nat) {x : Nat} (h : x∈List.range n) : x<n := by
  cases rangeLoopMembership n [] h with
  | inl h => exact h
  | inr h => cases h

theorem mapMemOrigin (f : Nat → Nat) (l : List Nat) {x : Nat} (h : x∈l.map f) :
    ∃ y,y∈l ∧ x=f y := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | head => exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ h =>
      obtain ⟨y,hy,e⟩ := ih h
      exact ⟨y,List.Mem.tail a hy,e⟩

theorem scanOffset (l : List Nat) (a i : Nat) : scan l a i=a+scan l 0 i := by
  induction i with
  | zero => exact (Nat.add_zero a).symm
  | succ i ih =>
    change scan l a i+readNat l i=a+(scan l 0 i+readNat l i)
    exact (congrArg (fun t=>t+readNat l i) ih).trans (Nat.add_assoc _ _ _)

theorem rangeBlockMember (l : List Nat) (i : Nat) (hi : i<l.length) (x : Nat)
    (hx : x∈readBlock l.ranges i) :
    ∃ k,k<readNat l i ∧ x=scan l 0 i+k := by
  induction l generalizing i x with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih =>
    cases i with
    | zero =>
      exact ⟨x,rangeMemLt a hx,(Nat.zero_add x).symm⟩
    | succ i =>
      have il := Nat.lt_of_succ_lt_succ hi
      have live : i<l.ranges.length := (rangesOuterLen l).symm ▸ il
      change x∈readBlock (l.ranges.map (List.map (a+·))) i at hx
      rw [readBlockMap (List.map (a+·)) l.ranges i live] at hx
      obtain ⟨y,hy,ey⟩ := mapMemOrigin (a+·) (readBlock l.ranges i) hx
      obtain ⟨k,hk,ek⟩ := ih i il y hy
      have sc : scan (a::l) 0 (i+1)=a+scan l 0 i :=
        (scanCons a l 0 i).trans ((congrArg (fun v=>scan l v i) (Nat.zero_add a)).trans (scanOffset l a i))
      exact ⟨k,hk,ey.trans ((congrArg (fun t=>a+t) ek).trans ((Nat.add_assoc a _ k).symm.trans (congrArg (fun t=>t+k) sc.symm)))⟩

theorem indexOfBlockMem {l : List (List Nat)} {block : List Nat} (hm : block∈l) :
    ∃ j,j<l.length ∧ readBlock l j=block := by
  induction hm with
  | head l => exact ⟨0,Nat.zero_lt_succ _,rfl⟩
  | tail x hm ih =>
    obtain ⟨j,hj,e⟩ := ih
    exact ⟨j+1,Nat.succ_lt_succ hj,e⟩

theorem rangesWithTwoTables (append : AppendLaw) (n : Nat) (f g : Nat → Nat)
    (k : ∀ a b c d, Table a b (n+1) f → Table c d (n+1) g → False) : False := by
  apply tableExists append f (n+1)
  intro a ax; apply ax; intro b tf
  apply tableExists append g (n+1)
  intro c cx; apply cx; intro d tg
  exact k a b c d tf tg
theorem pairwiseIndexed (l : List (List Nat))
    (h : ∀ i j, i<j → j<l.length → List.Disjoint (readBlock l i) (readBlock l j)) : l.Pairwise List.Disjoint := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    constructor
    · intro block hm
      obtain ⟨j,hj,e⟩ := indexOfBlockMem hm
      exact Eq.mp (congrArg (List.Disjoint a) e) (h 0 (j+1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj))
    · exact ih (fun i j hij hj=>h (i+1) (j+1) (Nat.succ_lt_succ hij) (Nat.succ_lt_succ hj))

abbrev PrefixStep (a b c d n : Nat) :=
  ∀ i x y, NLt i n → Cell a b i x → Cell c d i y → Cell a b (i+1) (x+y)

theorem rangePrefixStep (l : List Nat) (a b c d : Nat)
    (tf : Table a b (l.length+1) (scan l 0))
    (tg : Table c d (l.length+1) (readNat l)) : PrefixStep a b c d l.length := by
  intro i x y hi hx hy
  have il := (nLtIff _ _).mp hi
  have live := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
  have ex := cellUnique hx (tf i live)
  have ey := cellUnique hy (tg i live)
  cases ex; cases ey
  exact tf (i+1) fresh

abbrev RangeDisjointLaw := ∀ a b c d n i j x y z u w : Nat, NLe j n → NLt i j →
    Cell a b i x → Cell c d i y → Cell a b j z → PrefixStep a b c d n → NLt u y → x+u≠z+w

theorem rangesDisjointValue (app : AppendLaw) (claim : RangeDisjointLaw) (l : List Nat) :
    l.ranges.Pairwise List.Disjoint := by
  apply pairwiseIndexed
  intro i j hij hj
  have hj' : j<l.length := (rangesOuterLen l) ▸ hj
  have hi' := Nat.lt_trans hij hj'
  intro x hx hy
  obtain ⟨u,hu,eu⟩ := rangeBlockMember l i hi' x hx
  obtain ⟨w,_,ew⟩ := rangeBlockMember l j hj' x hy
  apply rangesWithTwoTables app l.length (scan l 0) (readNat l)
  intro a b c d tf tg
  have ilive := (nLtIff _ _).mpr (Nat.lt_trans hi' (Nat.lt_succ_self _))
  have jlive := (nLtIff _ _).mpr (Nat.lt_trans hj' (Nat.lt_succ_self _))
  exact claim a b c d l.length i j _ _ _ u w ((nLeIff _ _).mpr (Nat.le_of_lt hj'))
    ((nLtIff _ _).mpr hij) (tf i ilive) (tg i ilive) (tf j jlive) (rangePrefixStep l a b c d tf tg)
    ((nLtIff _ _).mpr hu) (eu.symm.trans ew)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem ranges_exact_disjoint : ∀ (l : List Nat), l.ranges.Pairwise List.Disjoint := by
  intro l
  apply pairwiseIndexed
  intro i j hij hj
  have hj' : j<l.length := (rangesOuterLen l) ▸ hj
  have hi' := Nat.lt_trans hij hj'
  intro x hx hy
  apply Replay.exportedNegative
  intro app claim
  obtain ⟨u,hu,eu⟩ := rangeBlockMember l i hi' x hx
  obtain ⟨w,_,ew⟩ := rangeBlockMember l j hj' x hy
  apply rangesWithTwoTables app l.length (scan l 0) (readNat l)
  intro a b c d tf tg
  have ilive := (nLtIff _ _).mpr (Nat.lt_trans hi' (Nat.lt_succ_self _))
  have jlive := (nLtIff _ _).mpr (Nat.lt_trans hj' (Nat.lt_succ_self _))
  exact claim a b c d l.length i j _ _ _ u w ((nLeIff _ _).mpr (Nat.le_of_lt hj'))
    ((nLtIff _ _).mpr hij) (tf i ilive) (tg i ilive) (tf j jlive) (rangePrefixStep l a b c d tf tg)
    ((nLtIff _ _).mpr hu) (eu.symm.trans ew)
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.ranges_exact_disjoint
