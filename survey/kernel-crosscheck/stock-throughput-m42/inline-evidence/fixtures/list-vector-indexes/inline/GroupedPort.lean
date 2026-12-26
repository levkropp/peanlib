import Lean.Util.CollectAxioms
import Mathlib.Data.Vector.Basic
import Mathlib.Data.List.Rotate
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
universe u
def _root_.List.rotGetOpt {α:Type u} : List α→Nat→Option α
  | [], _=>none
  | a::_,0=>some a
  | _::l,i+1=>List.rotGetOpt l i

theorem rotAppendNil {α:Type u} (l:List α) : l++[]=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem rotAppendAssoc {α:Type u} (l r t:List α) : (l++r)++t=l++(r++t) := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem rotReverseAux {α:Type u} (l r t:List α) : l.reverseAux (r++t)=l.reverseAux r++t := by
  induction l generalizing r with | nil=>rfl | cons a l ih=>exact ih (a::r)
theorem rotReverseCons {α:Type u} (a:α) (l:List α) : (a::l).reverse=l.reverse++[a] := rotReverseAux l [] [a]
theorem rotGoTake {α:Type u} (orig xs acc:List α) (n:Nat) (h:acc.reverse++xs=orig) :
    (List.splitAt.go orig xs n acc).1=acc.reverse++xs.take n := by
  induction xs generalizing acc n with
  | nil=>cases n <;> exact h.symm
  | cons a xs ih=>
    cases n with
    | zero=>exact (rotAppendNil _).symm
    | succ n=>
      have h' : (a::acc).reverse++xs=orig := by rw [rotReverseCons,rotAppendAssoc];exact h
      change (List.splitAt.go orig xs n (a::acc)).1=acc.reverse++a::xs.take n
      rw [ih (a::acc) n h',rotReverseCons,rotAppendAssoc]
      rfl
theorem rotGoDrop {α:Type u} (orig xs acc:List α) (n:Nat) : (List.splitAt.go orig xs n acc).2=xs.drop n := by
  induction xs generalizing n acc with
  | nil=>cases n <;> rfl
  | cons a xs ih=>cases n with | zero=>rfl | succ n=>exact ih (a::acc) n

theorem rotForm {α:Type u} (l:List α) (n:Nat) : l.rotate n=l.drop (n%l.length)++l.take (n%l.length) := by
  change (List.splitAt.go l l (n%l.length) []).2++(List.splitAt.go l l (n%l.length) []).1=_
  rw [rotGoDrop,rotGoTake l l [] _ rfl]
  rfl

theorem rotAppendLen {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem rotTakeLen {α:Type u} (l:List α) (n:Nat) (h:n≤l.length) : (l.take n).length=n := by
  induction l generalizing n with
  | nil=>cases n with | zero=>rfl | succ n=>exact False.elim (Nat.not_succ_le_zero _ h)
  | cons a l ih=>cases n with | zero=>rfl | succ n=>exact congrArg Nat.succ (ih n (Nat.le_of_succ_le_succ h))
theorem rotDropLen {α:Type u} (l:List α) (n:Nat) : (l.drop n).length=l.length-n := List.length_drop
theorem rotTakeDrop {α:Type u} (l:List α) (n:Nat) : l.take n++l.drop n=l := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons a l ih=>cases n with | zero=>rfl | succ n=>exact congrArg (List.cons a) (ih n)
theorem rotTakeAll {α:Type u} (l:List α) : l.take l.length=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem rotDropAll {α:Type u} (l:List α) : l.drop l.length=[] := by
  induction l with | nil=>rfl | cons a l ih=>exact ih

theorem rotRemBound (n m:Nat) (h:0<m) : n%m<m := Nat.mod_lt _ h
abbrev RotSmall := ∀ n m r,RGraphPA n m r→NLt n m→r=n
abbrev RotReduce := ∀ i n m r x y,RGraphPA n m r→RGraphPA (i+n) m x→RGraphPA (i+r) m y→x=y
abbrev RotIdem := ∀ n m r x,RGraphPA n m r→RGraphPA r m x→x=r
abbrev RotWrap := ∀ m r d i j x,NLt i m→NLt r m→r+d=m→d+j=i→RGraphPA (i+r) m x→x=j

theorem rotSmallValue (small:RotSmall) (n m:Nat) (h:n<m) : n%m=n :=
  small n m _ (remGraphPA _ _) ((nLtIff _ _).mpr h)

theorem rotLengthValue {α:Type u} (l:List α) (n:Nat) : (l.rotate n).length=l.length := by
  cases l with
  | nil=>rfl
  | cons a l=>
    let q:=(a::l).length
    let r:=n%q
    have h:r≤q:=Nat.le_of_lt (Nat.mod_lt _ (Nat.succ_pos _))
    rw [rotForm,rotAppendLen,rotDropLen,rotTakeLen _ _ h,Nat.add_comm]
    exact addSub h

theorem rotModValue {α:Type u} (idem:RotIdem) (l:List α) (n:Nat) : l.rotate (n%l.length)=l.rotate n := by
  have e:=idem n l.length _ _ (remGraphPA _ _) (remGraphPA _ _)
  rw [rotForm,rotForm l n,e]

theorem rotZeroValue {α:Type u} (small:RotSmall) (l:List α) : l.rotate 0=l := by
  cases l with
  | nil=>rfl
  | cons a l=>
    have e : 0%(a::l).length=0 := rotSmallValue small 0 _ (Nat.succ_pos _)
    rw [rotForm,e]
    exact rotAppendNil _
theorem rotGetDrop {α:Type u} (l:List α) (n i:Nat) : (l.drop n).rotGetOpt i=l.rotGetOpt (n+i) := by
  induction l generalizing n i with
  | nil=>cases n <;> cases i <;> rfl
  | cons a l ih=>
    cases n with
    | zero=>rw [Nat.zero_add];rfl
    | succ n=>
      rw [Nat.succ_add]
      exact ih n i

theorem rotGetAppendLeft {α:Type u} (l r:List α) (i:Nat) (h:i<l.length) : (l++r).rotGetOpt i=l.rotGetOpt i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem rotGetAppendAt {α:Type u} (l r:List α) (j:Nat) : (l++r).rotGetOpt (l.length+j)=r.rotGetOpt j := by
  induction l with
  | nil=>change r.rotGetOpt (0+j)=r.rotGetOpt j; rw [Nat.zero_add]
  | cons a l ih=>
    change (a::(l++r)).rotGetOpt (l.length.succ+j)=r.rotGetOpt j
    rw [Nat.succ_add]
    exact ih

theorem rotGetTake {α:Type u} (l:List α) (n i:Nat) (h:i<n) : (l.take n).rotGetOpt i=l.rotGetOpt i := by
  induction l generalizing n i with
  | nil=>cases n <;> cases i <;> rfl
  | cons a l ih=>
    cases n with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ n=>
      cases i with
      | zero=>rfl
      | succ i=>exact ih n i (Nat.lt_of_succ_lt_succ h)

theorem rotGetValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (l:List α) (n i:Nat) (hi:i<l.length) :
    (l.rotate n).rotGetOpt i=l.rotGetOpt ((i+n)%l.length) := by
  let m:=l.length
  let r:=n%m
  let d:=m-r
  have hr:r<m:=Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  have ed:r+d=m:=addSub (Nat.le_of_lt hr)
  have ei:(i+n)%m=(i+r)%m:=red i n m r _ _ (remGraphPA _ _) (remGraphPA _ _) (remGraphPA _ _)
  rw [rotForm]
  change (l.drop r++l.take r).rotGetOpt i=l.rotGetOpt ((i+n)%m)
  rw [ei]
  by_cases h:i<d
  · have h1:i<(l.drop r).length:=Eq.mpr (congrArg (fun z=>i<z) (rotDropLen l r)) h
    rw [rotGetAppendLeft _ _ _ h1,rotGetDrop,Nat.add_comm r i]
    have h2:i+r<m:=Eq.mp (congrArg (fun z=>i+r<z) ((Nat.add_comm d r).trans ed)) (Nat.add_lt_add_right h r)
    rw [rotSmallValue small _ _ h2]
  · have hd:d≤i:=Nat.le_of_not_gt h
    let j:=i-d
    have ej:d+j=i:=addSub hd
    have e:(i+r)%m=j:=wrap m r d i j _ ((nLtIff _ _).mpr hi) ((nLtIff _ _).mpr hr) ed ej (remGraphPA _ _)
    have hj:j<r:=by
      apply Nat.lt_of_not_ge
      intro hh
      have hk:=Nat.add_le_add_left hh d
      rw [ej] at hk
      exact Nat.not_lt_of_ge (Nat.le_trans (Eq.mp (congrArg (fun z=>z≤i) ((Nat.add_comm d r).trans ed)) hk) (Nat.le_refl _)) hi
    have ex:(l.drop r).length+j=i:=(congrArg (fun z=>z+j) (rotDropLen l r)).trans ej
    calc
      _ = (l.drop r++l.take r).rotGetOpt ((l.drop r).length+j) := congrArg (fun z=>(l.drop r++l.take r).rotGetOpt z) ex.symm
      _ = (l.take r).rotGetOpt j := rotGetAppendAt _ _ _
      _ = l.rotGetOpt j := rotGetTake _ _ _ hj
      _ = l.rotGetOpt ((i+r)%m) := congrArg (fun z=>l.rotGetOpt z) e.symm
theorem rotGetSome {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : l.rotGetOpt i=some (l.get ⟨i,hi⟩) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem rotInputIndex {α:Type u} (l:List α) (n i:Nat) (hi:i<(l.rotate n).length) : i<l.length := rotLengthValue l n ▸ hi
theorem rotOutputIndex {α:Type u} (l:List α) (n i:Nat) (hi:i<(l.rotate n).length) : (i+n)%l.length<l.length :=
  Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) (rotInputIndex l n i hi))

theorem rotGetDirectValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (l:List α) (n i:Nat) (hi:i<(l.rotate n).length) :
    (l.rotate n).get ⟨i,hi⟩=l.get ⟨(i+n)%l.length,rotOutputIndex l n i hi⟩ := by
  apply Option.some.inj
  rw [←rotGetSome,←rotGetSome]
  exact rotGetValue small red wrap l n i (rotInputIndex l n i hi)

theorem rotHeadGet {α:Type u} (l:List α) : l.head?=l.rotGetOpt 0 := by cases l <;> rfl

theorem rotHeadValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (l:List α) (n:Nat) (hi:n<l.length) :
    (l.rotate n).head?=l.rotGetOpt n := by
  rw [rotHeadGet,rotGetValue small red wrap _ _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi),Nat.zero_add,rotSmallValue small _ _ hi]
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u
abbrev RotCompose := ∀ m i n j r x y,RGraphPA (i+j) m r→RGraphPA (r+n) m x→RGraphPA (i+(n+j)) m y→x=y
abbrev RotPartition := ∀ m r d : Nat,r+d=m→d+r=m
abbrev RotMultiple := ∀ m k x,RGraphPA (m*k) m x→x=0
abbrev RotInverse := ∀ m n r d x,RGraphPA n m r→r+d=m→RGraphPA (n+d) m x→x=0

theorem rotOptNone {α:Type u} (l:List α) (i:Nat) (hi:l.length≤i) : l.rotGetOpt i=none := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>
    cases i with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ hi)
    | succ i=>exact ih i (Nat.le_of_succ_le_succ hi)

theorem rotExtOpt {α:Type u} (l r:List α) (h:∀ i,l.rotGetOpt i=r.rotGetOpt i) : l=r := by
  induction l generalizing r with
  | nil=>
    cases r with
    | nil=>rfl
    | cons b r=>have e:=h 0; cases e
  | cons a l ih=>
    cases r with
    | nil=>have e:=h 0; cases e
    | cons b r=>
      have e:a=b:=Option.some.inj (h 0)
      have et:l=r:=ih r (fun i=>h (i+1))
      exact (congrArg (fun z=>z::l) e).trans (congrArg (List.cons b) et)

theorem rotLengthPA {α:Type u} (part:RotPartition) (l:List α) (n:Nat) : (l.rotate n).length=l.length := by
  cases l with
  | nil=>rfl
  | cons a l=>
    let q:=(a::l).length
    let r:=n%q
    have h:r≤q:=Nat.le_of_lt (Nat.mod_lt _ (Nat.succ_pos _))
    rw [rotForm,rotAppendLen,rotDropLen,rotTakeLen _ _ h]
    exact part q r (q-r) (addSub h)

theorem rotComposeValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (l:List α) (n j:Nat) :
    (l.rotate n).rotate j=l.rotate (n+j) := by
  apply rotExtOpt
  intro i
  let m:=l.length
  have hlen:(l.rotate n).length=m:=rotLengthValue l n
  by_cases hi:i<m
  · have hi':i<(l.rotate n).length:=hlen.symm ▸ hi
    have e:=rotGetValue small red wrap (l.rotate n) j i hi'
    rw [hlen] at e
    rw [e,rotGetValue small red wrap l n _ (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)),rotGetValue small red wrap l (n+j) i hi]
    exact congrArg l.rotGetOpt (comp m i n j ((i+j)%m) _ _ (remGraphPA _ _) (remGraphPA _ _) (remGraphPA _ _))
  · have hi':m≤i:=Nat.le_of_not_gt hi
    have h1:((l.rotate n).rotate j).length≤i:=Eq.mpr (congrArg (fun z=>z≤i) ((rotLengthValue (l.rotate n) j).trans hlen)) hi'
    have h2:(l.rotate (n+j)).length≤i:=Eq.mpr (congrArg (fun z=>z≤i) (rotLengthValue l (n+j))) hi'
    rw [rotOptNone _ _ h1,rotOptNone _ _ h2]

theorem rotRemainderZero {α:Type u} (l:List α) (n:Nat) (h:n%l.length=0) : l.rotate n=l := by
  rw [rotForm,h]
  exact rotAppendNil _

theorem rotMultipleValue {α:Type u} (multiple:RotMultiple) (l:List α) (k:Nat) : l.rotate (l.length*k)=l :=
  rotRemainderZero l _ (multiple l.length k _ (remGraphPA _ _))

theorem rotInverseValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (inv:RotInverse) (l:List α) (n:Nat) :
    (l.rotate n).rotate (l.length-n%l.length)=l := by
  cases l with
  | nil=>rfl
  | cons a l=>
    let m:=(a::l).length
    let r:=n%m
    let d:=m-r
    have ed:r+d=m:=addSub (Nat.le_of_lt (Nat.mod_lt _ (Nat.succ_pos _)))
    rw [rotComposeValue small red wrap comp]
    exact rotRemainderZero (a::l) _ (inv m n r d _ (remGraphPA _ _) ed (remGraphPA _ _))

theorem rotInverseReverseValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (inv:RotInverse) (l:List α) (n:Nat) :
    (l.rotate (l.length-n%l.length)).rotate n=l := by
  rw [rotComposeValue small red wrap comp,Nat.add_comm,←rotComposeValue small red wrap comp]
  exact rotInverseValue small red wrap comp inv l n

theorem rotInjectiveValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (inv:RotInverse) (n:Nat) (l r:List α) (h:l.rotate n=r.rotate n) : l=r := by
  have el:l.length=r.length:=(rotLengthValue l n).symm.trans ((congrArg List.length h).trans (rotLengthValue r n))
  have e:=congrArg (fun l' : List α=>l'.rotate (l.length-n%l.length)) h
  rw [rotInverseValue small red wrap comp inv l n,el,rotInverseValue small red wrap comp inv r n] at e
  exact e

theorem rotEqIffValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (inv:RotInverse) (n:Nat) (l r:List α) :
    l.rotate n=r ↔ l=r.rotate (r.length-n%r.length) := by
  constructor
  · intro h
    have el:l.length=r.length:=(rotLengthValue l n).symm.trans (congrArg List.length h)
    rw [←el,←h]
    exact (rotInverseValue small red wrap comp inv l n).symm
  · intro h
    rw [h,rotInverseReverseValue small red wrap comp inv]
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u

theorem rotOneValue {α:Type u} (small:RotSmall) (a:α) (l:List α) : (a::l).rotate 1=l++[a] := by
  cases l with
  | nil=>exact rotRemainderZero [a] 1 (by change 1%1=0; decide)
  | cons b l=>
    have e:1%(a::b::l).length=1:=rotSmallValue small 1 _ (Nat.succ_lt_succ (Nat.zero_lt_succ _))
    rw [rotForm,e]
    rfl

theorem rotSlowEq {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (l:List α) (n:Nat) :
    l.rotate n=l.rotate' n := by
  induction n generalizing l with
  | zero=>cases l with | nil=>rfl | cons a l=>exact rotZeroValue small (a::l)
  | succ n ih=>
    cases l with
    | nil=>rfl
    | cons a l=>
      change (a::l).rotate (n+1)=(l++[a]).rotate' n
      have e:(a::l).rotate (n+1)=((a::l).rotate 1).rotate n := by
        rw [rotComposeValue small red wrap comp,Nat.add_comm]
      rw [e,rotOneValue small]
      exact ih _

theorem rotFullDropTake {α:Type u} (small:RotSmall) (multiple:RotMultiple) (l:List α) (n:Nat) (h:n≤l.length) :
    l.rotate n=l.drop n++l.take n := by
  by_cases e:n=l.length
  · subst n
    have e:l.rotate l.length=l:=by
      rw [←Nat.mul_one l.length]
      exact rotMultipleValue multiple l 1
    rw [e,rotDropAll,rotTakeAll]
    rfl
  · have hn:n<l.length:=Nat.lt_of_le_of_ne h e
    rw [rotForm,rotSmallValue small _ _ hn]

theorem rotDropAppendLength {α:Type u} (l r:List α) : (l++r).drop l.length=r := by
  induction l with | nil=>rfl | cons a l ih=>exact ih
theorem rotTakeAppendLength {α:Type u} (l r:List α) : (l++r).take l.length=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem rotAppendLength {α:Type u} (small:RotSmall) (multiple:RotMultiple) (l r:List α) :
    (l++r).rotate l.length=r++l := by
  have h:l.length≤(l++r).length:=Eq.mpr (congrArg (fun z=>l.length≤z) (rotAppendLen l r)) (Nat.le_add_right _ _)
  rw [rotFullDropTake small multiple _ _ h]
  rw [rotDropAppendLength,rotTakeAppendLength]

theorem rotNilIff {α:Type u} (part:RotPartition) (l:List α) (n:Nat) : l.rotate n=[] ↔ l=[] := by
  constructor
  · intro h
    have e:l.length=0:=(rotLengthPA part l n).symm.trans (congrArg List.length h)
    cases l with | nil=>rfl | cons a l=>exact False.elim (Nat.noConfusion e)
  · intro h; subst l; rfl

theorem rotSingleton {α:Type u} (multiple:RotMultiple) (a:α) (n:Nat) : ([a]:List α).rotate n=[a] := by
  apply rotRemainderZero
  change n%1=0
  have e:=multiple 1 n _ (remGraphPA _ _)
  rw [Nat.one_mul] at e
  exact e

theorem rotSingleIff {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (inv:RotInverse) (multiple:RotMultiple) (l:List α) (a:α) (n:Nat) :
    l.rotate n=[a] ↔ l=[a] := by
  constructor
  · intro h
    exact ((rotEqIffValue small red wrap comp inv n l [a]).mp h).trans (rotSingleton multiple a _)
  · intro h; subst l;exact rotSingleton multiple a n
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v

theorem rotAppendSinglePerm {α:Type u} (a:α) (l:List α) : List.Perm (l++[a]) (a::l) := by
  induction l with
  | nil=>exact List.Perm.refl _
  | cons b l ih=>exact List.Perm.trans (.cons b ih) (.swap a b l)

theorem rotSlowPerm {α:Type u} (l:List α) (n:Nat) : List.Perm (l.rotate' n) l := by
  induction n generalizing l with
  | zero=>cases l <;> exact List.Perm.refl _
  | succ n ih=>
    cases l with
    | nil=>exact List.Perm.nil
    | cons a l=>exact List.Perm.trans (ih (l++[a])) (rotAppendSinglePerm a l)

theorem rotPermValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (l:List α) (n:Nat) : List.Perm (l.rotate n) l := by
  rw [rotSlowEq small red wrap comp]
  exact rotSlowPerm l n

theorem rotPermMem {α:Type u} {l r:List α} (h:List.Perm l r) {a:α} (ha:a∈l) : a∈r := by
  induction h with
  | nil=>exact nomatch ha
  | cons b h ih=>
    cases ha with
    | head=>exact .head _
    | tail _ ha=>exact .tail _ (ih ha)
  | swap x y l=>
    cases ha with
    | head=>exact .tail _ (.head _)
    | tail _ ha=>
      cases ha with
      | head=>exact .head _
      | tail _ ha=>exact .tail _ (.tail _ ha)
  | trans _ _ ih₁ ih₂=>exact ih₂ (ih₁ ha)

theorem rotPermNodup {α:Type u} {l r:List α} (h:List.Perm l r) (hn:l.Nodup) : r.Nodup := by
  induction h with
  | nil=>exact List.Pairwise.nil
  | cons b h ih=>
    cases hn with
    | cons hb htail=>exact List.Pairwise.cons (fun z hz=>hb z (rotPermMem h.symm hz)) (ih htail)
  | swap x y l=>
    cases hn with
    | cons hy hx=>
      cases hx with
      | cons hx htail=>
        refine List.Pairwise.cons ?_ (List.Pairwise.cons (fun z hz=>hy z (.tail _ hz)) htail)
        intro z hz
        cases hz with
        | head=>exact fun he=>hy x (.head _) he.symm
        | tail _ hz=>exact hx z hz
  | trans _ _ ih₁ ih₂=>exact ih₂ (ih₁ hn)

theorem rotIsRefl {α:Type u} (small:RotSmall) (l:List α) : l.IsRotated l := ⟨0,rotZeroValue small l⟩
theorem rotIsSymm {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (inv:RotInverse) {l r:List α} (h:l.IsRotated r) : r.IsRotated l := by
  obtain ⟨n,e⟩:=h
  exact ⟨l.length-n%l.length,e ▸ rotInverseValue small red wrap comp inv l n⟩
theorem rotIsTrans {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) {l r t:List α} (h:l.IsRotated r) (h2:r.IsRotated t) : l.IsRotated t := by
  obtain ⟨n,e⟩:=h
  obtain ⟨m,e2⟩:=h2
  exact ⟨n+m,(rotComposeValue small red wrap comp l n m).symm.trans ((congrArg (fun l':List α=>l'.rotate m) e).trans e2)⟩
theorem rotIsPerm {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) {l r:List α} (h:l.IsRotated r) : List.Perm l r := by
  obtain ⟨n,e⟩:=h
  exact e ▸ (rotPermValue small red wrap comp l n).symm

theorem rotIsBound {α:Type u} (idem:RotIdem) (part:RotPartition) (l r:List α) :
    l.IsRotated r ↔ ∃ n,n≤l.length∧l.rotate n=r := by
  constructor
  · intro h
    obtain ⟨n,e⟩:=h
    cases l with
    | nil=>
      have hlen:r.length=0:=(congrArg List.length e).symm.trans (rotLengthPA part [] n)
      cases r with
      | nil=>exact ⟨0,Nat.le_refl _,rfl⟩
      | cons a r=>exact False.elim (Nat.noConfusion hlen)
    | cons a l=>exact ⟨n%(a::l).length,Nat.le_of_lt (Nat.mod_lt _ (Nat.succ_pos _)),(rotModValue idem (a::l) n).trans e⟩
  · intro h
    obtain ⟨n,_,e⟩:=h
    exact ⟨n,e⟩

theorem rotIsNilIff {α:Type u} (small:RotSmall) (part:RotPartition) (l:List α) : l.IsRotated [] ↔ l=[] := by
  constructor
  · intro h; obtain ⟨n,e⟩:=h; exact (rotNilIff part l n).mp e
  · intro h; exact ⟨0,(rotZeroValue small l).trans h⟩

theorem rotIsSingleIff {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (inv:RotInverse) (multiple:RotMultiple) (l:List α) (a:α) : l.IsRotated [a] ↔ l=[a] := by
  constructor
  · intro h; obtain ⟨n,e⟩:=h; exact (rotSingleIff small red wrap comp inv multiple l a n).mp e
  · intro h; exact ⟨0,(rotZeroValue small l).trans h⟩

theorem rotFullDropMod {α:Type u} (small:RotSmall) (multiple:RotMultiple) (idem:RotIdem) (l:List α) (n:Nat) :
    l.rotate n=l.drop (n%l.length)++l.take (n%l.length) := by
  cases l with
  | nil=>exact rotForm [] n
  | cons a l=>
    let k:=n%(a::l).length
    have hk:k≤(a::l).length:=Nat.le_of_lt (Nat.mod_lt _ (Nat.succ_pos _))
    exact (rotModValue idem (a::l) n).symm.trans (rotFullDropTake small multiple (a::l) k hk)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v w

theorem rotGetAtEq {α:Type u} {l r:List α} (e:l=r) (i:Nat) (h1:i<l.length) (h2:i<r.length) : l.get ⟨i,h1⟩=r.get ⟨i,h2⟩ := by cases e;rfl

theorem rotBackIndex {α:Type u} (l:List α) (n i:Nat) (hi:i<l.length) :
  (l.length-n%l.length+i)%l.length<(l.rotate n).length :=
  (rotLengthValue l n).symm ▸ Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)

theorem rotGetBackValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (inv:RotInverse) (l:List α) (n i:Nat) (hi:i<l.length) :
    l.get ⟨i,hi⟩=(l.rotate n).get ⟨(l.length-n%l.length+i)%l.length,rotBackIndex l n i hi⟩ := by
  let d:=l.length-n%l.length
  let r:=l.rotate n
  have eq:(r.rotate d)=l:=rotInverseValue small red wrap comp inv l n
  have hi':i<(r.rotate d).length:=eq.symm ▸ hi
  have e:=rotGetDirectValue small red wrap r d i hi'
  have he:l.get ⟨i,hi⟩=(r.rotate d).get ⟨i,hi'⟩:=rotGetAtEq eq.symm i hi hi'
  -- transport indices separately through the proven length and commutativity of addition
  let j:=(i+d)%r.length
  have hj:j<r.length:=rotOutputIndex r d i hi'
  have jEq:j=(d+i)%l.length:=by
    dsimp [j,r]
    rw [rotLengthValue,Nat.add_comm i d]
  exact he.trans (e.trans (congrArg r.get (Fin.ext jEq)))

theorem rotRepLen {α:Type u} (a:α) (k:Nat) : (List.replicate k a).length=k := by
  induction k with | zero=>rfl | succ k ih=>exact congrArg Nat.succ ih

theorem rotRepGet {α:Type u} (a:α) (k i:Nat) (hi:i<k) : (List.replicate k a).rotGetOpt i=some a := by
  induction k generalizing i with
  | zero=>exact False.elim (Nat.not_lt_zero _ hi)
  | succ k ih=>cases i with | zero=>rfl | succ i=>exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem rotRepValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (a:α) (k n:Nat) : (List.replicate k a).rotate n=List.replicate k a := by
  let l:=List.replicate k a
  apply rotExtOpt
  intro i
  by_cases hi:i<k
  · have hi':i<l.length:=(rotRepLen a k).symm ▸ hi
    rw [rotGetValue small red wrap l n i hi',rotRepLen]
    have hi2:(i+n)%k<k:=Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
    exact (rotRepGet a k _ hi2).trans (rotRepGet a k i hi).symm
  · have hk:k≤i:=Nat.le_of_not_gt hi
    have h1:(l.rotate n).length≤i:=Eq.mpr (congrArg (fun z=>z≤i) ((rotLengthValue l n).trans (rotRepLen a k))) hk
    have h2:l.length≤i:=Eq.mpr (congrArg (fun z=>z≤i) (rotRepLen a k)) hk
    rw [rotOptNone _ _ h1,rotOptNone _ _ h2]

theorem rotAllSelfRep {α:Type u} [Nonempty α] (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (l:List α) :
    (∀ n,l.rotate n=l) ↔ ∃ a:α,l=List.replicate l.length a := by
  constructor
  · intro h
    cases l with
    | nil=>exact Nonempty.elim ‹Nonempty α› (fun a=>⟨a,rfl⟩)
    | cons a l=>
      refine ⟨a,rotExtOpt _ _ ?_⟩
      intro i
      let L:=a::l
      by_cases hi:i<L.length
      · have e:=rotHeadValue small red wrap L i hi
        rw [h i] at e
        exact e.symm.trans (rotRepGet a L.length i hi).symm
      · have hk:L.length≤i:=Nat.le_of_not_gt hi
        exact (rotOptNone L i hk).trans (rotOptNone (List.replicate L.length a) i ((rotRepLen a L.length).symm ▸ hk)).symm
  · intro h n
    obtain ⟨a,e⟩:=h
    exact (congrArg (fun t:List α=>t.rotate n) e).trans ((rotRepValue small red wrap a l.length n).trans e.symm)

theorem rotOneSelfRep {α:Type u} [Nonempty α] (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (comp:RotCompose) (l:List α) :
    l.rotate 1=l ↔ ∃ a:α,l=List.replicate l.length a := by
  constructor
  · intro h
    apply (rotAllSelfRep small red wrap l).mp
    intro n
    induction n with
    | zero=>exact rotZeroValue small l
    | succ n ih=>
      rw [←rotComposeValue small red wrap comp,ih,h]
  · intro h
    exact (rotAllSelfRep small red wrap l).mpr h 1

theorem rotMapLen {α:Type u} {β:Type v} (f:α→β) (l:List α) : (l.map f).length=l.length := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg Nat.succ ih

theorem rotMapGet {α:Type u} {β:Type v} (f:α→β) (l:List α) (i:Nat) :
    (l.map f).rotGetOpt i=(l.rotGetOpt i).map f := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact ih i

theorem rotMapValue {α:Type u} {β:Type v} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (f:α→β) (l:List α) (n:Nat) :
    (l.map f).rotate n=(l.rotate n).map f := by
  apply rotExtOpt
  intro i
  by_cases hi:i<l.length
  · have hi':i<(l.map f).length:=(rotMapLen f l).symm ▸ hi
    rw [rotGetValue small red wrap _ _ _ hi',rotMapLen,rotMapGet,rotMapGet,rotGetValue small red wrap _ _ _ hi]
  · have hk:l.length≤i:=Nat.le_of_not_gt hi
    have h1:((l.map f).rotate n).length≤i:=Eq.mpr (congrArg (fun z=>z≤i) ((rotLengthValue (l.map f) n).trans (rotMapLen f l))) hk
    have h2:((l.rotate n).map f).length≤i:=Eq.mpr (congrArg (fun z=>z≤i) ((rotMapLen f (l.rotate n)).trans (rotLengthValue l n))) hk
    rw [rotOptNone _ _ h1,rotOptNone _ _ h2]

theorem rotIsMap {α:Type u} {β:Type v} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) {l r:List α} (h:l.IsRotated r) (f:α→β) : (l.map f).IsRotated (r.map f) := by
  obtain ⟨n,e⟩:=h
  exact ⟨n,(rotMapValue small red wrap f l n).trans (congrArg (List.map f) e)⟩

def rotZipOpt {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ) (a:Option α) (b:Option β) : Option γ :=
  match a with | none=>none | some x=>match b with | none=>none | some y=>some (f x y)

theorem rotZipLen {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ) (l:List α) (r:List β) (h:l.length=r.length) :
    (List.zipWith f l r).length=l.length := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>
    cases r with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons b r=>exact congrArg Nat.succ (ih r (Nat.succ.inj h))

theorem rotZipGet {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ) (l:List α) (r:List β) (i:Nat) :
    (List.zipWith f l r).rotGetOpt i=rotZipOpt f (l.rotGetOpt i) (r.rotGetOpt i) := by
  induction l generalizing r i with
  | nil=>cases r <;> cases i <;> rfl
  | cons a l ih=>
    cases r with
    | nil=>cases i with
      | zero=>rfl
      | succ i=>change none=rotZipOpt f (l.rotGetOpt i) none; cases l.rotGetOpt i <;> rfl
    | cons b r=>cases i with | zero=>rfl | succ i=>exact ih r i

theorem rotZipValue {α:Type u} {β:Type v} {γ:Type w} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (f:α→β→γ) (l:List α) (r:List β) (n:Nat) (h:l.length=r.length) :
    (List.zipWith f l r).rotate n=List.zipWith f (l.rotate n) (r.rotate n) := by
  apply rotExtOpt
  intro i
  have hrlen:(l.rotate n).length=(r.rotate n).length:=(rotLengthValue l n).trans (h.trans (rotLengthValue r n).symm)
  by_cases hi:i<l.length
  · have hi':i<(List.zipWith f l r).length:=(rotZipLen f l r h).symm ▸ hi
    have hir:i<r.length:=h ▸ hi
    rw [rotGetValue small red wrap _ _ _ hi',rotZipLen f l r h,rotZipGet,rotZipGet,rotGetValue small red wrap l n i hi,rotGetValue small red wrap r n i hir,h]
  · have hk:l.length≤i:=Nat.le_of_not_gt hi
    have h1:((List.zipWith f l r).rotate n).length≤i:=Eq.mpr (congrArg (fun z=>z≤i) ((rotLengthValue (List.zipWith f l r) n).trans (rotZipLen f l r h))) hk
    have h2:(List.zipWith f (l.rotate n) (r.rotate n)).length≤i:=Eq.mpr (congrArg (fun z=>z≤i) ((rotZipLen f (l.rotate n) (r.rotate n) hrlen).trans (rotLengthValue l n))) hk
    rw [rotOptNone _ _ h1,rotOptNone _ _ h2]
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u

theorem rotGetMem {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : l.get ⟨i,hi⟩∈l := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>exact .head _
    | succ i=>exact .tail _ (ih i (Nat.lt_of_succ_lt_succ hi))

theorem rotNodupGetInjective {α:Type u} (l:List α) (hn:l.Nodup) (i j:Nat) (hi:i<l.length) (hj:j<l.length) (e:l.get ⟨i,hi⟩=l.get ⟨j,hj⟩) : i=j := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases hn with
    | cons hall ht=>
      cases i with
      | zero=>
        cases j with
        | zero=>rfl
        | succ j=>exact False.elim (hall _ (rotGetMem l j (Nat.lt_of_succ_lt_succ hj)) e)
      | succ i=>
        cases j with
        | zero=>exact False.elim (hall _ (rotGetMem l i (Nat.lt_of_succ_lt_succ hi)) e.symm)
        | succ j=>exact congrArg Nat.succ (ih ht i j (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) e)

theorem rotNodupCongr {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (idem:RotIdem) (l:List α) (hd:l.Nodup) (hn:l≠[]) (i j:Nat) (e:l.rotate i=l.rotate j) :
    i%l.length=j%l.length := by
  have hlen:0<l.length:=by cases l with | nil=>exact False.elim (hn rfl) | cons a l=>exact Nat.succ_pos _
  have h1:i%l.length<l.length:=Nat.mod_lt _ hlen
  have h2:j%l.length<l.length:=Nat.mod_lt _ hlen
  have h: l.rotate (i%l.length)=l.rotate (j%l.length):=(rotModValue idem l i).trans (e.trans (rotModValue idem l j).symm)
  have eh:=congrArg List.head? h
  rw [rotHeadValue small red wrap l _ h1,rotHeadValue small red wrap l _ h2,rotGetSome l _ h1,rotGetSome l _ h2] at eh
  exact rotNodupGetInjective l hd _ _ h1 h2 (Option.some.inj eh)

theorem rotNodupCongrIff {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (idem:RotIdem) (part:RotPartition) (l:List α) (hd:l.Nodup) (i j:Nat) :
    l.rotate i=l.rotate j↔i%l.length=j%l.length∨l=[] := by
  cases l with
  | nil=>
    exact ⟨fun _=>Or.inr rfl,fun _=>((rotNilIff part [] i).mpr rfl).trans ((rotNilIff part [] j).mpr rfl).symm⟩
  | cons a l=>
    constructor
    · intro h
      exact Or.inl (rotNodupCongr small red wrap idem (a::l) hd (fun h=>by cases h) i j h)
    · intro h
      cases h with
      | inl h=>rw [←rotModValue idem (a::l) i,←rotModValue idem (a::l) j,h]
      | inr h=>exact nomatch h

theorem rotNodupSelfIff {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (idem:RotIdem) (part:RotPartition) (l:List α) (hd:l.Nodup) (n:Nat) :
    l.rotate n=l↔n%l.length=0∨l=[] := by
  cases l with
  | nil=>exact ⟨fun _=>Or.inr rfl,fun _=>(rotNilIff part [] n).mpr rfl⟩
  | cons a l=>
    have e:0%(a::l).length=0:=rotSmallValue small 0 _ (Nat.succ_pos _)
    have h:=rotNodupCongrIff small red wrap idem part (a::l) hd n 0
    rw [rotZeroValue small (a::l),e] at h
    exact h

theorem rotMemGet {α:Type u} {a:α} {l:List α} (h:a∈l) : ∃ i,∃ hi:i<l.length,l.get ⟨i,hi⟩=a := by
  induction h with
  | head l=>exact ⟨0,Nat.succ_pos _,rfl⟩
  | tail b h ih=>
    obtain ⟨i,hi,e⟩:=ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩

theorem rotNodupFromGet {α:Type u} (l:List α)
    (inj:∀ i j (hi:i<l.length) (hj:j<l.length),l.get ⟨i,hi⟩=l.get ⟨j,hj⟩→i=j) : l.Nodup := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>
    refine List.Pairwise.cons ?_ (ih ?_)
    · intro b hb e
      obtain ⟨j,hj,he⟩:=rotMemGet hb
      have eq:=inj 0 (j+1) (Nat.succ_pos _) (Nat.succ_lt_succ hj) (e.trans he.symm)
      exact Nat.noConfusion eq
    · intro i j hi hj h
      exact Nat.succ.inj (inj (i+1) (j+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) h)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v w
abbrev Vect := List.Vector
abbrev VecLenUnique := ∀ n m,NLe n m→NLe m n→n=m
abbrev VecOutside := ∀ n i,(NLt i n→False)→NLe n i
abbrev VecShift := ∀ n i,NLt i n→NLt (i+1) (n+1)
abbrev VecUnshift := ∀ n i,NLt (i+1) (n+1)→NLt i n
abbrev VecSingle := ∀ i,NLt i 1→i=0
abbrev VecZero := ∀ n,NLt 0 (n+1)
abbrev VecPositive := ∀ n i,NLt i n→NLt 0 n
abbrev VecComplement := ∀ n i j,i+j+1=n→NLt j n
abbrev VecAppendLeft := ∀ n m i,NLt i n→NLt i (n+m)
abbrev VecAppendRight := ∀ n m i,NLt i m→NLt (n+i) (n+m)

theorem vecEq {α:Type u} {n:Nat} (a b:Vect α n) (h:a.val=b.val) : a=b := by cases a;cases b;cases h;rfl

theorem vecLenValue {α:Type u} {n:Nat} (law:VecLenUnique) (a:Vect α n) : a.val.length=n :=
    law _ _ ((nLeIff _ _).mpr (Nat.le_of_eq a.property)) ((nLeIff _ _).mpr (Nat.le_of_eq a.property.symm))

theorem vecGetRaw {α:Type u} {n:Nat} (a:Vect α n) (i:Fin n) :
    a.get i=a.val.get ⟨i.val,a.property.symm ▸ i.isLt⟩ := by cases a;rfl

theorem vecOpt {α:Type u} {n:Nat} (a:Vect α n) (i:Nat) (hi:i<n) : a.val.rotGetOpt i=some (a.get ⟨i,hi⟩) := by
  rw [vecGetRaw,rotGetSome]

theorem vecOptChecked {α:Type u} {n:Nat} (law:VecLenUnique) (a:Vect α n) (i:Nat) (hi:i<n) : a.val.rotGetOpt i=some (a.get ⟨i,hi⟩) := by
  have hr:i<a.val.length:=(vecLenValue law a).symm ▸ hi
  exact (rotGetSome a.val i hr).trans (congrArg some (vecGetRaw a ⟨i,hi⟩).symm)

theorem vecExt {α:Type u} {n:Nat} (outside:VecOutside) (a b:Vect α n) (h:∀ i:Fin n,a.get i=b.get i) : a=b := by
  apply vecEq
  apply rotExtOpt
  intro i
  by_cases hi:i<n
  · rw [vecOpt a i hi,vecOpt b i hi,h ⟨i,hi⟩]
  · have h2:n≤i:=(nLeIff _ _).mp (outside n i (fun lt=>hi ((nLtIff _ _).mp lt)))
    rw [rotOptNone _ _ (a.property.symm ▸ h2),rotOptNone _ _ (b.property.symm ▸ h2)]

theorem vecGetTransport {α:Type u} {n:Nat} (a b:Vect α n) (h:a.val=b.val) (i:Fin n) : a.get i=b.get i := by
  apply Option.some.inj
  rw [←vecOpt a i.val i.isLt,←vecOpt b i.val i.isLt,h]

theorem vecToListInjective {α:Type u} {n:Nat} (outside:VecOutside) (a b:Vect α n) (h:a.toList=b.toList) : a=b :=
  vecExt outside a b (vecGetTransport a b h)

theorem vecEmptyValue {α:Type u} (outside:VecOutside) (a:Vect α 0) : a.toList=[] := by
  have eqv:=vecExt outside a List.Vector.nil (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))
  exact congrArg List.Vector.toList eqv

theorem vecConsValue {α:Type u} {n:Nat} (a:α) (v:Vect α n) : (List.Vector.cons a v).val=a::v.val := by cases v;rfl

theorem vecDecomp {α:Type u} {n:Nat} (zero:VecZero) (v:Vect α (n+1)) :
    List.Vector.cons v.head v.tail=v := by
  have hn:0<v.val.length:=v.property.symm ▸ (nLtIff _ _).mp (zero n)
  cases v with
  | mk l h=>
    cases l with
    | nil=>exact False.elim (Nat.not_lt_zero _ hn)
    | cons a l=>rfl

def vecZeroIdx (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩

theorem vecHeadValue {α:Type u} {n:Nat} (zero:VecZero) (a:Vect α (n+1)) :
    a.get (vecZeroIdx n)=a.head := by
  have hn:0<a.val.length:=a.property.symm ▸ (nLtIff _ _).mp (zero n)
  cases a with
  | mk l h=>cases l with | nil=>exact False.elim (Nat.not_lt_zero _ hn) | cons a l=>rfl

theorem vecConsHeadValue {α:Type u} {n:Nat} (zero:VecZero) (a:α) (v:Vect α n) : (List.Vector.cons a v).get (vecZeroIdx n)=a := by
  rw [vecHeadValue zero]
  cases v;rfl

theorem vecConsSuccValue {α:Type u} {n:Nat} (shift:VecShift) (a:α) (v:Vect α n) (i:Fin n) :
    (List.Vector.cons a v).get i.succ=v.get i := by
  have h1:i.val+1<n+1:=(nLtIff _ _).mp (shift n i.val ((nLtIff _ _).mpr i.isLt))
  change (List.Vector.cons a v).get ⟨i.val+1,h1⟩=v.get ⟨i.val,i.isLt⟩
  apply Option.some.inj
  rw [←vecOpt (List.Vector.cons a v) (i.val+1) h1,←vecOpt v i.val i.isLt,vecConsValue]
  rfl

theorem vecTailIndex {n:Nat} (i:Fin (n-1)) : i.val+1<n := by
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ i.isLt)
  | succ n=>exact Nat.succ_lt_succ i.isLt

theorem vecTailGetValue {α:Type u} {n:Nat} (shift:VecShift) (a:Vect α n) (i:Fin (n-1)) :
    a.tail.get i=a.get ⟨i.val+1,vecTailIndex i⟩ := by
  cases n with
  | zero=>exact False.elim (Nat.not_lt_zero _ i.isLt)
  | succ n=>
    have hi:i.val+1<n+1:=(nLtIff _ _).mp (shift n i.val ((nLtIff _ _).mpr i.isLt))
    apply Option.some.inj
    rw [←vecOpt a.tail i.val i.isLt,←vecOpt a (i.val+1) hi]
    cases a with
    | mk l h=>
      cases l with
      | nil=>exact False.elim (Nat.noConfusion h)
      | cons b l=>rfl

theorem vecSingleGet {α:Type u} (single:VecSingle) (zero:VecZero) (a:α) (i:Fin 1) : (List.Vector.cons a List.Vector.nil).get i=a := by
  have e:=single i.val ((nLtIff _ _).mpr i.isLt)
  have eq:i=vecZeroIdx 0:=Fin.ext e
  rw [eq,vecConsHeadValue zero]

theorem vecTailZero {α:Type u} (outside:VecOutside) (a:Vect α 1) : a.tail=List.Vector.nil :=
  vecExt outside _ _ (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))

theorem vecSingletonValue {α:Type u} (outside:VecOutside) (zero:VecZero) (a:Vect α 1) : a.toList=[a.head] := by
  have h:=vecDecomp zero a
  rw [vecTailZero outside a] at h
  exact congrArg List.Vector.toList h.symm

theorem vecHeadOpt {α:Type u} {n:Nat} (zero:VecZero) (a:Vect α (n+1)) : a.toList.head?=some a.head := by
  rw [rotHeadGet]
  change a.val.rotGetOpt 0=some a.head
  exact (vecOpt a 0 ((nLtIff _ _).mp (zero n))).trans (congrArg some (vecHeadValue zero a))

def vecMap {α:Type u} {β:Type v} {n:Nat} (f:α→β) (a:Vect α n) : Vect β n := ⟨a.val.map f,(rotMapLen f a.val).trans a.property⟩
def vecReplicate {α:Type u} (n:Nat) (a:α) : Vect α n := ⟨List.replicate n a,rotRepLen a n⟩
def vecMapTwo {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (f:α→β→γ) (a:Vect α n) (b:Vect β n) : Vect γ n :=
  ⟨List.zipWith f a.val b.val,(rotZipLen f a.val b.val (a.property.trans b.property.symm)).trans a.property⟩

theorem vecMapGet {α:Type u} {β:Type v} {n:Nat} (law:VecLenUnique) (f:α→β) (a:Vect α n) (i:Fin n) :
    (vecMap f a).get i=f (a.get i) := by
  have h:i.val<n:=i.isLt
  apply Option.some.inj
  rw [←vecOptChecked law (vecMap f a) i.val h]
  change (a.val.map f).rotGetOpt i.val=some (f (a.get i))
  rw [rotMapGet,vecOptChecked law a i.val h]
  rfl

theorem vecRepGet {α:Type u} {n:Nat} (law:VecLenUnique) (a:α) (i:Fin n) :
    (vecReplicate n a).get i=a := by
  apply Option.some.inj
  rw [←vecOptChecked law (vecReplicate n a) i.val i.isLt]
  exact rotRepGet a n i.val i.isLt

theorem vecMapTwoGet {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (law:VecLenUnique) (f:α→β→γ) (a:Vect α n) (b:Vect β n) (i:Fin n) :
    (vecMapTwo f a b).get i=f (a.get i) (b.get i) := by
  apply Option.some.inj
  rw [←vecOptChecked law (vecMapTwo f a b) i.val i.isLt]
  change (List.zipWith f a.val b.val).rotGetOpt i.val=some (f (a.get i) (b.get i))
  rw [rotZipGet,vecOptChecked law a i.val i.isLt,vecOptChecked law b i.val i.isLt]
  rfl

theorem vecNodupGetIff {α:Type u} {n:Nat} (law:VecLenUnique) (a:Vect α n) :
    a.toList.Nodup↔Function.Injective a.get := by
  constructor
  · intro hd i j e
    apply Fin.ext
    exact rotNodupGetInjective a.val hd i.val j.val ((vecLenValue law a).symm ▸ i.isLt) ((vecLenValue law a).symm ▸ j.isLt) ((vecGetRaw a i).symm.trans (e.trans (vecGetRaw a j)))
  · intro h
    apply rotNodupFromGet
    intro i j hi hj e
    exact congrArg Fin.val (h (show a.get ⟨i,(vecLenValue law a) ▸ hi⟩=a.get ⟨j,(vecLenValue law a) ▸ hj⟩ from (vecGetRaw a ⟨i,(vecLenValue law a) ▸ hi⟩).trans (e.trans (vecGetRaw a ⟨j,(vecLenValue law a) ▸ hj⟩).symm)))
theorem vecEqConsIff {α:Type u} {n:Nat} (zero:VecZero) (a:α) (v:Vect α (n+1)) (r:Vect α n) :
    v=List.Vector.cons a r↔v.head=a∧v.tail=r := by
  constructor
  · intro h;subst v
    cases r
    exact ⟨rfl,rfl⟩
  · intro h
    exact (vecDecomp zero v).symm.trans ((congrArg (fun b=>List.Vector.cons b v.tail) h.1).trans (congrArg (List.Vector.cons a) h.2))

theorem vecExistsCons {α:Type u} {n:Nat} (zero:VecZero) (v:Vect α (n+1)) : ∃ a,∃ r:Vect α n,v=List.Vector.cons a r := by
  exact ⟨v.head,v.tail,(vecDecomp zero v).symm⟩

theorem vecMapHeadValue {α:Type u} {β:Type v} {n:Nat} (len:VecLenUnique) (zero:VecZero) (v:Vect α (n+1)) (f:α→β) :
    (vecMap f v).head=f v.head := by
  rw [←vecHeadValue zero (vecMap f v),vecMapGet len,vecHeadValue zero v]

theorem vecMapTailValue {α:Type u} {β:Type v} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (v:Vect α (n+1)) (f:α→β) :
    (vecMap f v).tail=vecMap f v.tail := by
  apply vecExt outside
  intro i
  rw [vecTailGetValue shift,vecMapGet len,vecMapGet len,vecTailGetValue shift]

theorem vecMapIdValue {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (v:Vect α n) : vecMap id v=v := by
  apply vecExt outside
  intro i
  exact vecMapGet len id v i

theorem vecMapListValue {α:Type u} {β:Type v} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (v:Vect α n) (f:α→β) :
    (vecMap f v).toList=v.toList.map f := by
  apply rotExtOpt
  intro i
  by_cases hi:i<n
  · change (vecMap f v).val.rotGetOpt i=(v.val.map f).rotGetOpt i
    rw [vecOptChecked len _ i hi,rotMapGet,vecOptChecked len v i hi,vecMapGet len]
    rfl
  · have hn:n≤i:=(nLeIff _ _).mp (outside n i (fun e=>hi ((nLtIff _ _).mp e)))
    change (vecMap f v).val.rotGetOpt i=(v.val.map f).rotGetOpt i
    exact (rotOptNone _ _ ((vecLenValue len (vecMap f v)).symm ▸ hn)).trans (rotOptNone _ _ (((rotMapLen f v.val).trans (vecLenValue len v)).symm ▸ hn)).symm

theorem vecNonemptyBool {α:Type u} {n:Nat} (zero:VecZero) (v:Vect α (n+1)) : v.toList.isEmpty=false := by
  have h:0<v.val.length:=v.property.symm ▸ (nLtIff _ _).mp (zero n)
  cases v with
  | mk l hv=>cases l with | nil=>exact False.elim (Nat.not_lt_zero _ h) | cons a l=>rfl

theorem vecConsValPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (zero:VecZero) (a:α) (v:Vect α n) :
    (List.Vector.cons a v).val=a::v.val := by
  apply rotExtOpt
  intro i
  cases i with
  | zero=>
    exact (vecOptChecked len (List.Vector.cons a v) 0 ((nLtIff _ _).mp (zero n))).trans (congrArg some (vecConsHeadValue zero a v))
  | succ i=>
    by_cases hi:i<n
    · have hi':i+1<n+1:=(nLtIff _ _).mp (shift n i ((nLtIff _ _).mpr hi))
      exact (vecOptChecked len (List.Vector.cons a v) (i+1) hi').trans ((congrArg some (vecConsSuccValue shift a v ⟨i,hi⟩)).trans (vecOptChecked len v i hi).symm)
    · have hn:n≤i:=(nLeIff _ _).mp (outside n i (fun e=>hi ((nLtIff _ _).mp e)))
      have h1:(List.Vector.cons a v).val.length≤i+1:=(vecLenValue len _).symm ▸ Nat.succ_le_succ hn
      have h2:v.val.length≤i:=(vecLenValue len _).symm ▸ hn
      exact (rotOptNone _ _ h1).trans (rotOptNone _ _ h2).symm

theorem vecGetListPA {α:Type u} {n:Nat} (len:VecLenUnique) (v:Vect α n) (i:Fin n) :
    v.get i=v.toList.get (Fin.cast v.property.symm i) := by
  have hi:i.val<v.val.length:=(vecLenValue len v).symm ▸ i.isLt
  apply Option.some.inj
  exact (vecOptChecked len v i.val i.isLt).symm.trans (rotGetSome v.val i.val hi)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem scopeExact_injective : ∀ {α:Type u} {n:Nat},Function.Injective (@List.Vector.toList α n) := by
  intro α n a b h
  have outside : VecOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro outside _
    exact outside n i h bad
  exact vecToListInjective outside a b h

theorem scopeExact_ext : ∀ {α:Type u} {n:Nat} {a b:List.Vector α n},(∀ i:Fin n,a.get i=b.get i)→a=b := by
  intro α n a b h
  have outside : VecOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro outside _
    exact outside n i h bad
  exact vecExt outside a b h

theorem scopeExact_length : ∀ {α:Type u} {n:Nat} (v:List.Vector α n),v.val.length=n := by
  intro α n v
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  exact vecLenValue len v

theorem scopeExact_mk : ∀ {α:Type u} {n:Nat} (v:List.Vector α n) (h:v.toList.length=n),(⟨v.toList,h⟩:List.Vector α n)=v := by
  intro α n v h
  have outside : VecOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro outside _
    exact outside n i h bad
  apply vecExt outside
  intro i
  cases v
  rfl

theorem scopeExact_cons_val : ∀ {α:Type u} {n:Nat} (a:α) (v:List.Vector α n),(List.Vector.cons a v).val=a::v.val := by
  intro α n a v
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  have outside : VecOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro outside _
    exact outside n i h bad
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro zero _
    exact zero n bad
  exact vecConsValPA len outside shift zero a v

theorem scopeExact_eq_cons : ∀ {α:Type u} {n:Nat} (a:α) (v:List.Vector α (n+1)) (r:List.Vector α n),v=List.Vector.cons a r↔v.head=a∧v.tail=r := by
  intro α n a v r
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro zero _
    exact zero n bad
  exact vecEqConsIff zero a v r

theorem scopeExact_exists_cons : ∀ {α:Type u} {n:Nat} (v:List.Vector α (n+1)),∃ a,∃ r:List.Vector α n,v=List.Vector.cons a r := by
  intro α n v
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro zero _
    exact zero n bad
  exact vecExistsCons zero v

theorem scopeExact_get_list : ∀ {α:Type u} {n:Nat} (v:List.Vector α n) (i:Fin n),v.get i=v.toList.get (Fin.cast v.property.symm i) := by
  intro α n v i
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  exact vecGetListPA len v i

theorem scopeExact_get_tail : ∀ {α:Type u} {n:Nat} (v:List.Vector α n) (i:Fin (n-1)),v.tail.get i=v.get ⟨i.val+1,Peanlib.ScopeListSum.vecTailIndex i⟩ := by
  intro α n v i
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  exact vecTailGetValue shift v i

theorem scopeExact_tail_succ : ∀ {α:Type u} {n:Nat} (v:List.Vector α (n+1)) (i:Fin n),v.tail.get i=v.get i.succ := by
  intro α n v i
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  exact vecTailGetValue shift v i

theorem scopeExact_get_zero : ∀ {α:Type u} {n:Nat} (v:List.Vector α (n+1)),v.get (Peanlib.ScopeListSum.vecZeroIdx n)=v.head := by
  intro α n v
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro zero _
    exact zero n bad
  exact vecHeadValue zero v

theorem scopeExact_cons_zero : ∀ {α:Type u} {n:Nat} (a:α) (v:List.Vector α n),(List.Vector.cons a v).get (Peanlib.ScopeListSum.vecZeroIdx n)=a := by
  intro α n a v
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro zero _
    exact zero n bad
  exact vecConsHeadValue zero a v

theorem scopeExact_cons_nil : ∀ {α:Type u} {i:Fin 1} (a:α),(List.Vector.cons a List.Vector.nil).get i=a := by
  intro α i a
  have single : VecSingle := by
    intro i h
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro single _
    exact bad (single i h)
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro zero _
    exact zero n bad
  exact vecSingleGet single zero a i

theorem scopeExact_cons_succ : ∀ {α:Type u} {n:Nat} (a:α) (v:List.Vector α n) (i:Fin n),(List.Vector.cons a v).get i.succ=v.get i := by
  intro α n a v i
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  exact vecConsSuccValue shift a v i

theorem scopeExact_tail_single : ∀ {α:Type u} (v:List.Vector α 1),v.tail=List.Vector.nil := by
  intro α v
  have outside : VecOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro outside _
    exact outside n i h bad
  exact vecTailZero outside v

theorem scopeExact_empty : ∀ {α:Type u} (v:List.Vector α 0),v.toList=[] := by
  intro α v
  have outside : VecOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro outside _
    exact outside n i h bad
  exact vecEmptyValue outside v

theorem scopeExact_single_list : ∀ {α:Type u} (v:List.Vector α 1),v.toList=[v.head] := by
  intro α v
  have outside : VecOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro outside _
    exact outside n i h bad
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro zero _
    exact zero n bad
  exact vecSingletonValue outside zero v

theorem scopeExact_notemptybool : ∀ {α:Type u} {n:Nat} (v:List.Vector α (n+1)),v.toList.isEmpty=false := by
  intro α n v
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro zero _
    exact zero n bad
  exact vecNonemptyBool zero v

theorem scopeExact_notempty : ∀ {α:Type u} {n:Nat} (v:List.Vector α (n+1)),¬v.toList.isEmpty := by
  intro α n v
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro zero _
    exact zero n bad
  intro h
  exact Bool.noConfusion ((vecNonemptyBool zero v).symm.trans h)

theorem scopeExact_head_opt : ∀ {α:Type u} {n:Nat} (v:List.Vector α (n+1)),v.toList.head?=some v.head := by
  intro α n v
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro zero _
    exact zero n bad
  exact vecHeadOpt zero v

theorem scopeExact_nodup : ∀ {α:Type u} {n:Nat} {v:List.Vector α n},v.toList.Nodup↔Function.Injective v.get := by
  intro α n v
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  exact vecNodupGetIff len v

theorem scopeExact_map_list : ∀ {α:Type u} {n:Nat} {β:Type v} (v:List.Vector α n) (f:α→β),(Peanlib.ScopeListSum.vecMap f v).toList=v.toList.map f := by
  intro α n β v f
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  have outside : VecOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro outside _
    exact outside n i h bad
  exact vecMapListValue len outside v f

theorem scopeExact_map_head : ∀ {α:Type u} {n:Nat} {β:Type v} (v:List.Vector α (n+1)) (f:α→β),(Peanlib.ScopeListSum.vecMap f v).head=f v.head := by
  intro α n β v f
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  have zero : VecZero := by
    intro n bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro zero _
    exact zero n bad
  exact vecMapHeadValue len zero v f

theorem scopeExact_map_tail : ∀ {α:Type u} {n:Nat} {β:Type v} (v:List.Vector α (n+1)) (f:α→β),(Peanlib.ScopeListSum.vecMap f v).tail=Peanlib.ScopeListSum.vecMap f v.tail := by
  intro α n β v f
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  have outside : VecOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro outside _
    exact outside n i h bad
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  exact vecMapTailValue len outside shift v f

theorem scopeExact_map_elem : ∀ {α:Type u} {n:Nat} {β:Type v} (v:List.Vector α n) (f:α→β) {i:Nat} (hi:i<n),(Peanlib.ScopeListSum.vecMap f v).get ⟨i,hi⟩=f (v.get ⟨i,hi⟩) := by
  intro α n β v f i hi
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  exact vecMapGet len f v ⟨i,hi⟩

theorem scopeExact_map_get : ∀ {α:Type u} {n:Nat} {β:Type v} (v:List.Vector α n) (f:α→β) (i:Fin n),(Peanlib.ScopeListSum.vecMap f v).get i=f (v.get i) := by
  intro α n β v f i
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  exact vecMapGet len f v i

theorem scopeExact_map_id : ∀ {α:Type u} {n:Nat} (v:List.Vector α n),Peanlib.ScopeListSum.vecMap id v=v := by
  intro α n v
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  have outside : VecOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro outside _
    exact outside n i h bad
  exact vecMapIdValue len outside v

theorem scopeExact_rep_get : ∀ {α:Type u} {n:Nat} (a:α) (i:Fin n),(Peanlib.ScopeListSum.vecReplicate n a).get i=a := by
  intro α n a i
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  exact vecRepGet len a i

theorem scopeExact_map2_get : ∀ {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (a:List.Vector α n) (b:List.Vector β n) (f:α→β→γ) (i:Fin n),(Peanlib.ScopeListSum.vecMapTwo f a b).get i=f (a.get i) (b.get i) := by
  intro α β γ n a b f i
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  exact vecMapTwoGet len f a b i

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_injective
#print axioms Peanlib.ScopeListSum.scopeExact_ext
#print axioms Peanlib.ScopeListSum.scopeExact_length
#print axioms Peanlib.ScopeListSum.scopeExact_mk
#print axioms Peanlib.ScopeListSum.scopeExact_cons_val
#print axioms Peanlib.ScopeListSum.scopeExact_eq_cons
#print axioms Peanlib.ScopeListSum.scopeExact_exists_cons
#print axioms Peanlib.ScopeListSum.scopeExact_get_list
#print axioms Peanlib.ScopeListSum.scopeExact_get_tail
#print axioms Peanlib.ScopeListSum.scopeExact_tail_succ
#print axioms Peanlib.ScopeListSum.scopeExact_get_zero
#print axioms Peanlib.ScopeListSum.scopeExact_cons_zero
#print axioms Peanlib.ScopeListSum.scopeExact_cons_nil
#print axioms Peanlib.ScopeListSum.scopeExact_cons_succ
#print axioms Peanlib.ScopeListSum.scopeExact_tail_single
#print axioms Peanlib.ScopeListSum.scopeExact_empty
#print axioms Peanlib.ScopeListSum.scopeExact_single_list
#print axioms Peanlib.ScopeListSum.scopeExact_notemptybool
#print axioms Peanlib.ScopeListSum.scopeExact_notempty
#print axioms Peanlib.ScopeListSum.scopeExact_head_opt
#print axioms Peanlib.ScopeListSum.scopeExact_nodup
#print axioms Peanlib.ScopeListSum.scopeExact_map_list
#print axioms Peanlib.ScopeListSum.scopeExact_map_head
#print axioms Peanlib.ScopeListSum.scopeExact_map_tail
#print axioms Peanlib.ScopeListSum.scopeExact_map_elem
#print axioms Peanlib.ScopeListSum.scopeExact_map_get
#print axioms Peanlib.ScopeListSum.scopeExact_map_id
#print axioms Peanlib.ScopeListSum.scopeExact_rep_get
#print axioms Peanlib.ScopeListSum.scopeExact_map2_get

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.toList_injective
  let proof := `Peanlib.ScopeListSum.scopeExact_injective
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_injective

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.ext
  let proof := `Peanlib.ScopeListSum.scopeExact_ext
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_ext

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.length_val
  let proof := `Peanlib.ScopeListSum.scopeExact_length
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_length

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.mk_toList
  let proof := `Peanlib.ScopeListSum.scopeExact_mk
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_mk

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.cons_val
  let proof := `Peanlib.ScopeListSum.scopeExact_cons_val
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cons_val

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.eq_cons_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_eq_cons
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_eq_cons

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.exists_eq_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_exists_cons
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_exists_cons

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.get_eq_get_toList
  let proof := `Peanlib.ScopeListSum.scopeExact_get_list
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_get_list

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.get_tail
  let proof := `Peanlib.ScopeListSum.scopeExact_get_tail
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_get_tail

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.get_tail_succ
  let proof := `Peanlib.ScopeListSum.scopeExact_tail_succ
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_tail_succ

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.get_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_get_zero
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_get_zero

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.get_cons_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_cons_zero
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cons_zero

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.get_cons_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_cons_nil
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cons_nil

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.get_cons_succ
  let proof := `Peanlib.ScopeListSum.scopeExact_cons_succ
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_cons_succ

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.singleton_tail
  let proof := `Peanlib.ScopeListSum.scopeExact_tail_single
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_tail_single

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.toList_empty
  let proof := `Peanlib.ScopeListSum.scopeExact_empty
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_empty

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.toList_singleton
  let proof := `Peanlib.ScopeListSum.scopeExact_single_list
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_single_list

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.empty_toList_eq_ff
  let proof := `Peanlib.ScopeListSum.scopeExact_notemptybool
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_notemptybool

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.not_empty_toList
  let proof := `Peanlib.ScopeListSum.scopeExact_notempty
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_notempty

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.head?_toList
  let proof := `Peanlib.ScopeListSum.scopeExact_head_opt
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_head_opt

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.nodup_iff_injective_get
  let proof := `Peanlib.ScopeListSum.scopeExact_nodup
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_nodup

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.toList_map
  let proof := `Peanlib.ScopeListSum.scopeExact_map_list
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_map_list

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.head_map
  let proof := `Peanlib.ScopeListSum.scopeExact_map_head
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_map_head

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.tail_map
  let proof := `Peanlib.ScopeListSum.scopeExact_map_tail
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_map_tail

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.getElem_map
  let proof := `Peanlib.ScopeListSum.scopeExact_map_elem
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_map_elem

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.get_map
  let proof := `Peanlib.ScopeListSum.scopeExact_map_get
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_map_get

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.map_id
  let proof := `Peanlib.ScopeListSum.scopeExact_map_id
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_map_id

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.get_replicate
  let proof := `Peanlib.ScopeListSum.scopeExact_rep_get
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_rep_get

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.get_map₂
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_get
  let some (.thmInfo raw) := env.find? source | throwError "actual source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  if clean.value.getUsedConstants.contains source then throwError "actual source proof used"
  unless clean.value.getUsedConstants.contains `Replay.exportedNegative do throwError "negative PA export missing"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependency"
  let mut rawDeps : Array String := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax.toString do rawDeps := rawDeps.push ax.toString
  unless raw.levelParams.length == clean.levelParams.length do throwError "actual universe arity mismatch"
  let lev := raw.levelParams.map Level.param
  let proofExpr := mkConst proof lev
  let cleanType := clean.type.instantiateLevelParams clean.levelParams lev
  let .ok true := Kernel.isDefEq env {} raw.type cleanType | throwError "actual raw type mismatch"
  IO.println (toJson rawDeps).compress
#print axioms Peanlib.ScopeListSum.scopeExact_map2_get
