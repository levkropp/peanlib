import Lean.Util.CollectAxioms
import Mathlib.Data.Vector.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Basic
import Replay
namespace Peanlib.ScopeListSum

abbrev NEx (P : Nat  →  Prop) := (∀ x, P x  →  False)  →  False
abbrev NPair (P Q : Prop) := (P  →  Q  →  False)  →  False
abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)
abbrev NLt (x y : Nat) := NLe x.succ y
abbrev modulus (b i : Nat) := (i.succ*b).succ
abbrev Cell (a b i x : Nat) := NPair (NLt x (modulus b i)) (NEx fun q => a=q*modulus b i+x)
abbrev Table (a b n : Nat) (f : Nat  →  Nat) := ∀ i, NLt i n  →  Cell a b i (f i)
abbrev AppendLaw := ∀ a b n y : Nat, NEx fun c => NEx fun d => NPair (Cell c d n y)
    (∀ i x, NLt i n  →  Cell a b i x  →  Cell c d i x)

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
theorem tableExists (append : AppendLaw) (f : Nat  →  Nat) (n : Nat) :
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

def readNat : List Nat  →  Nat  →  Nat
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

def scan (l : List Nat) (v : Nat) : Nat  →  Nat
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

def constScan (a : Nat) : Nat  →  Nat
  | 0 => 0
  | i+1 => constScan a i+a

theorem constScanEnd (a n : Nat) : constScan a n=sumNat (List.replicate n a) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun t => t+a) ih).trans (Nat.add_comm _ _)
end Peanlib.ScopeListSum



namespace Peanlib.ScopeListSum

abbrev OffsetStep (a b c d n : Nat) := ∀ i x y, NLt i n  →  Cell a b i x  →  Cell c d i y  → 
  NEx fun p => NPair (Cell a b (i+1) (x+p)) (Cell c d (i+1) (y+p))

theorem withOffsetTables (append : AppendLaw) (l : List Nat) (h : Nat)
    (k : ∀ a b c d, Cell a b 0 h  →  Cell c d 0 0  →  Cell a b l.length (scan l h l.length)  → 
      Cell c d l.length (scan l 0 l.length)  →  OffsetStep a b c d l.length  →  False) : False := by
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

theorem subRead (x y z : Nat) (h : NPair (NLe y x  →  y+z=x) (NLe x y  →  z=0)) : z=x-y := by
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

abbrev RGraph (n m r : Nat) := NPair (m=0  →  r=n) (NLt 0 m  →  NPair (NLt r m) (NEx fun q => n=m*q+r))

theorem remGraph (n m : Nat) : RGraph n m (n%m) := by
  intro no
  apply no
  · intro e; cases e; exact remZero n
  · intro h reject
    have hp := (nLtIff _ _).mp h
    apply reject ((nLtIff _ _).mpr (Nat.mod_lt n hp))
    intro none
    exact none (n/m) (splitNat hp n).symm

theorem mapLen {α : Type u} {β : Type v} (f : α  →  β) (l : List α) : (l.map f).length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

theorem readMap (f : Nat  →  Nat) (l : List Nat) (i : Nat) (h : i<l.length) :
    readNat (l.map f) i=f (readNat l i) := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

def foldScan (op : Nat  →  Nat  →  Nat) (l : List Nat) (v : Nat) : Nat  →  Nat
  | 0 => v
  | i+1 => op (foldScan op l v i) (readNat l i)

theorem foldScanCons (op : Nat  →  Nat  →  Nat) (a : Nat) (l : List Nat) (v i : Nat) :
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

abbrev ModStep (op : Nat  →  Nat  →  Nat) (a b c d n m : Nat) := ∀ i x y, NLt i n  →  Cell a b i x  →  Cell c d i y  → 
    NEx fun p => NEx fun q => NPair (RGraph p m q) (NPair (Cell a b (i+1) (op x p)) (Cell c d (i+1) (op y q)))

theorem withModTables (append : AppendLaw) (op : Nat  →  Nat  →  Nat) (l : List Nat) (v m : Nat)
    (k : ∀ a b c d, Cell a b 0 v  →  Cell c d 0 v  →  Cell a b l.length (foldScan op l v l.length)  → 
      Cell c d l.length (foldScan op (l.map (·%m)) v l.length)  →  ModStep op a b c d l.length m  →  False) : False := by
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
abbrev RGraphPA (n m r : Nat) := NPair (m=0  →  r=n) (NLt 0 m  →  NPair (NLt r m) (NEx fun q => m*q+r=n))

theorem remGraphPA (n m : Nat) : RGraphPA n m (n%m) := by
  intro no
  apply no
  · intro e; cases e; exact remZero n
  · intro h reject
    have hp := (nLtIff _ _).mp h
    apply reject ((nLtIff _ _).mpr (Nat.mod_lt n hp))
    intro none
    exact none (n/m) (splitNat hp n)

abbrev ModStepPA (op : Nat  →  Nat  →  Nat) (a b c d n m : Nat) := ∀ i x y, NLt i n  →  Cell a b i x  →  Cell c d i y  → 
    NEx fun p => NEx fun q => NPair (RGraphPA p m q) (NPair (Cell a b (i+1) (op x p)) (Cell c d (i+1) (op y q)))

theorem withModTablesPA (append : AppendLaw) (op : Nat  →  Nat  →  Nat) (l : List Nat) (v m : Nat)
    (k : ∀ a b c d, Cell a b 0 v  →  Cell c d 0 v  →  Cell a b l.length (foldScan op l v l.length)  → 
      Cell c d l.length (foldScan op (l.map (·%m)) v l.length)  →  ModStepPA op a b c d l.length m  →  False) : False := by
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
def _root_.List.rotGetOpt {α:Type u} : List α → Nat → Option α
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
abbrev RotSmall := ∀ n m r,RGraphPA n m r → NLt n m → r=n
abbrev RotReduce := ∀ i n m r x y,RGraphPA n m r → RGraphPA (i+n) m x → RGraphPA (i+r) m y → x=y
abbrev RotIdem := ∀ n m r x,RGraphPA n m r → RGraphPA r m x → x=r
abbrev RotWrap := ∀ m r d i j x,NLt i m → NLt r m → r+d=m → d+j=i → RGraphPA (i+r) m x → x=j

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
abbrev RotCompose := ∀ m i n j r x y,RGraphPA (i+j) m r → RGraphPA (r+n) m x → RGraphPA (i+(n+j)) m y → x=y
abbrev RotPartition := ∀ m r d : Nat,r+d=m → d+r=m
abbrev RotMultiple := ∀ m k x,RGraphPA (m*k) m x → x=0
abbrev RotInverse := ∀ m n r d x,RGraphPA n m r → r+d=m → RGraphPA (n+d) m x → x=0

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

theorem rotMapLen {α:Type u} {β:Type v} (f:α → β) (l:List α) : (l.map f).length=l.length := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg Nat.succ ih

theorem rotMapGet {α:Type u} {β:Type v} (f:α → β) (l:List α) (i:Nat) :
    (l.map f).rotGetOpt i=(l.rotGetOpt i).map f := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact ih i

theorem rotMapValue {α:Type u} {β:Type v} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (f:α → β) (l:List α) (n:Nat) :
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

theorem rotIsMap {α:Type u} {β:Type v} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) {l r:List α} (h:l.IsRotated r) (f:α → β) : (l.map f).IsRotated (r.map f) := by
  obtain ⟨n,e⟩:=h
  exact ⟨n,(rotMapValue small red wrap f l n).trans (congrArg (List.map f) e)⟩

def rotZipOpt {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (a:Option α) (b:Option β) : Option γ :=
  match a with | none=>none | some x=>match b with | none=>none | some y=>some (f x y)

theorem rotZipLen {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (l:List α) (r:List β) (h:l.length=r.length) :
    (List.zipWith f l r).length=l.length := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>
    cases r with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons b r=>exact congrArg Nat.succ (ih r (Nat.succ.inj h))

theorem rotZipGet {α:Type u} {β:Type v} {γ:Type w} (f:α → β → γ) (l:List α) (r:List β) (i:Nat) :
    (List.zipWith f l r).rotGetOpt i=rotZipOpt f (l.rotGetOpt i) (r.rotGetOpt i) := by
  induction l generalizing r i with
  | nil=>cases r <;> cases i <;> rfl
  | cons a l ih=>
    cases r with
    | nil=>cases i with
      | zero=>rfl
      | succ i=>change none=rotZipOpt f (l.rotGetOpt i) none; cases l.rotGetOpt i <;> rfl
    | cons b r=>cases i with | zero=>rfl | succ i=>exact ih r i

theorem rotZipValue {α:Type u} {β:Type v} {γ:Type w} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (f:α → β → γ) (l:List α) (r:List β) (n:Nat) (h:l.length=r.length) :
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
abbrev RotReverseIndex := ∀ m n r d i j li lj x,RGraphPA n m r → r+d=m → i+li+1=m → j+lj+1=m → RGraphPA (i+d) m j → RGraphPA (li+n) m x → x=lj

theorem rotRevAuxLen {α:Type u} (l r:List α) : (l.reverseAux r).length=l.length+r.length := by
  induction l generalizing r with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (ih (a::r)).trans (Nat.succ_add _ _).symm
theorem rotRevLen {α:Type u} (l:List α) : l.reverse.length=l.length := rotRevAuxLen l []
theorem rotRevAuxInv {α:Type u} (l r:List α) : (l.reverseAux r).reverse=r.reverse++l := by
  induction l generalizing r with
  | nil=>exact (rotAppendNil _).symm
  | cons a l ih=>
    change (l.reverseAux (a::r)).reverse=r.reverse++(a::l)
    rw [ih (a::r),rotReverseCons,rotAppendAssoc]
    rfl
theorem rotRevInv {α:Type u} (l:List α) : l.reverse.reverse=l := rotRevAuxInv l []

theorem rotCompWitness (i m:Nat) (hi:i<m) : i+(m-(i+1))+1=m := by
  exact (Nat.add_right_comm i (m-(i+1)) 1).trans (addSub hi)

theorem rotRevGet {α:Type u} (l:List α) (i j:Nat) (e:i+j+1=l.length) : l.reverse.rotGetOpt i=l.rotGetOpt j := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.noConfusion e)
  | cons a l ih=>
    cases j with
    | zero=>
      have h:i=l.length:=Nat.succ.inj e
      rw [rotReverseCons,h,←rotRevLen l]
      exact rotGetAppendAt l.reverse [a] 0
    | succ j=>
      have h:i+j+1=l.length:=Nat.succ.inj e
      have hi:i<l.length:=Eq.mpr (congrArg (fun z=>i<z) h.symm) (Nat.succ_le_succ (Nat.le_add_right i j))
      have hr:i<l.reverse.length:=(rotRevLen l).symm ▸ hi
      rw [rotReverseCons,rotGetAppendLeft _ _ _ hr]
      exact ih i j h

theorem rotReverseValue {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (rev:RotReverseIndex) (l:List α) (n:Nat) :
    (l.rotate n).reverse=l.reverse.rotate (l.length-n%l.length) := by
  apply rotExtOpt
  intro i
  let m:=l.length
  let r:=n%m
  let d:=m-r
  by_cases hi:i<m
  · have hm:0<m:=Nat.lt_of_le_of_lt (Nat.zero_le _) hi
    have ed:r+d=m:=addSub (Nat.le_of_lt (Nat.mod_lt _ hm))
    let j:=(i+d)%m
    have hj:j<m:=Nat.mod_lt _ hm
    let li:=m-(i+1)
    let lj:=m-(j+1)
    have e1:i+li+1=m:=rotCompWitness i m hi
    have e2:j+lj+1=m:=rotCompWitness j m hj
    have hli:li<l.length:=Eq.mpr (congrArg (fun z=>li<z) e1.symm) (Nat.succ_le_succ (Nat.le_add_left li i))
    have p:(li+n)%m=lj:=rev m n r d i j li lj _ (remGraphPA _ _) ed e1 e2 (remGraphPA _ _) (remGraphPA _ _)
    have ea:i+li+1=(l.rotate n).length:=e1.trans (rotLengthValue l n).symm
    have hb:i<l.reverse.length:=(rotRevLen l).symm ▸ hi
    rw [rotRevGet (l.rotate n) i li ea,rotGetValue small red wrap l n li hli,rotGetValue small red wrap l.reverse d i hb,rotRevLen]
    change l.rotGetOpt ((li+n)%m)=l.reverse.rotGetOpt j
    rw [p,rotRevGet l j lj e2]
  · have h:m≤i:=Nat.le_of_not_gt hi
    have hl:(l.rotate n).reverse.length≤i:=Eq.mpr (congrArg (fun z=>z≤i) ((rotRevLen (l.rotate n)).trans (rotLengthValue l n))) h
    have hr:(l.reverse.rotate d).length≤i:=Eq.mpr (congrArg (fun z=>z≤i) ((rotLengthValue l.reverse d).trans (rotRevLen l))) h
    rw [rotOptNone _ _ hl,rotOptNone _ _ hr]

theorem rotReverseOther {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (rev:RotReverseIndex) (l:List α) (n:Nat) :
    l.reverse.rotate n=(l.rotate (l.length-n%l.length)).reverse := by
  have e:=rotReverseValue small red wrap rev l.reverse n
  rw [rotRevLen,rotRevInv] at e
  exact (rotRevInv (l.reverse.rotate n)).symm.trans (congrArg List.reverse e)

theorem rotIsReverse {α:Type u} (small:RotSmall) (red:RotReduce) (wrap:RotWrap) (rev:RotReverseIndex) {l r:List α} (h:l.IsRotated r) : l.reverse.IsRotated r.reverse := by
  obtain ⟨n,e⟩:=h
  exact ⟨l.length-n%l.length,(rotReverseValue small red wrap rev l n).symm.trans (congrArg List.reverse e)⟩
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
    (inj:∀ i j (hi:i<l.length) (hj:j<l.length),l.get ⟨i,hi⟩=l.get ⟨j,hj⟩ → i=j) : l.Nodup := by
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
abbrev VecLenUnique := ∀ n m,NLe n m → NLe m n → n=m
abbrev VecOutside := ∀ n i,(NLt i n → False) → NLe n i
abbrev VecShift := ∀ n i,NLt i n → NLt (i+1) (n+1)
abbrev VecUnshift := ∀ n i,NLt (i+1) (n+1) → NLt i n
abbrev VecSingle := ∀ i,NLt i 1 → i=0
abbrev VecZero := ∀ n,NLt 0 (n+1)
abbrev VecPositive := ∀ n i,NLt i n → NLt 0 n
abbrev VecComplement := ∀ n i j,i+j+1=n → NLt j n
abbrev VecAppendLeft := ∀ n m i,NLt i n → NLt i (n+m)
abbrev VecAppendRight := ∀ n m i,NLt i m → NLt (n+i) (n+m)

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

def vecMap {α:Type u} {β:Type v} {n:Nat} (f:α → β) (a:Vect α n) : Vect β n := ⟨a.val.map f,(rotMapLen f a.val).trans a.property⟩
def vecReplicate {α:Type u} (n:Nat) (a:α) : Vect α n := ⟨List.replicate n a,rotRepLen a n⟩
def vecMapTwo {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (f:α → β → γ) (a:Vect α n) (b:Vect β n) : Vect γ n :=
  ⟨List.zipWith f a.val b.val,(rotZipLen f a.val b.val (a.property.trans b.property.symm)).trans a.property⟩

theorem vecMapGet {α:Type u} {β:Type v} {n:Nat} (law:VecLenUnique) (f:α → β) (a:Vect α n) (i:Fin n) :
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

theorem vecMapTwoGet {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (law:VecLenUnique) (f:α → β → γ) (a:Vect α n) (b:Vect β n) (i:Fin n) :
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

theorem vecMapHeadValue {α:Type u} {β:Type v} {n:Nat} (len:VecLenUnique) (zero:VecZero) (v:Vect α (n+1)) (f:α → β) :
    (vecMap f v).head=f v.head := by
  rw [←vecHeadValue zero (vecMap f v),vecMapGet len,vecHeadValue zero v]

theorem vecMapTailValue {α:Type u} {β:Type v} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (v:Vect α (n+1)) (f:α → β) :
    (vecMap f v).tail=vecMap f v.tail := by
  apply vecExt outside
  intro i
  rw [vecTailGetValue shift,vecMapGet len,vecMapGet len,vecTailGetValue shift]

theorem vecMapIdValue {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (v:Vect α n) : vecMap id v=v := by
  apply vecExt outside
  intro i
  exact vecMapGet len id v i

theorem vecMapListValue {α:Type u} {β:Type v} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (v:Vect α n) (f:α → β) :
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
universe u v w

def vecOfFn {α:Type u} : ∀ {n:Nat}, (Fin n → α) → Vect α n
  | 0,_=>List.Vector.nil
  | n+1,f=>List.Vector.cons (f (vecZeroIdx n)) (vecOfFn (fun i=>f i.succ))

theorem vecFoldLoopSucc {α:Type u} {n:Nat} (f:Fin (n+1) → α → α) (i:Nat) (hi:i+1≤n+1) (x:α) :
    Fin.foldr.loop (n+1) f (i+1) hi x=f (vecZeroIdx n) (Fin.foldr.loop n (fun j=>f j.succ) i (Nat.le_of_succ_le_succ hi) x) := by
  induction i generalizing x with
  | zero=>rfl
  | succ i ih=>
    exact ih (Nat.le_of_lt hi) (f ⟨i+1,hi⟩ x)

theorem vecOfFnList {α:Type u} (n:Nat) (f:Fin n → α) : (vecOfFn f).toList=List.ofFn f := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have h:List.ofFn f=f (vecZeroIdx n)::List.ofFn (fun i:Fin n=>f i.succ) :=
      vecFoldLoopSucc (fun i x=>f i::x) n (Nat.le_refl _) []
    change (List.Vector.cons (f (vecZeroIdx n)) (vecOfFn (fun i:Fin n=>f i.succ))).val=List.ofFn f
    rw [vecConsValue,h]
    exact congrArg (List.cons (f (vecZeroIdx n))) (ih (fun i=>f i.succ))

theorem vecOfFnGetValue {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n → α) (i:Fin n) : (vecOfFn f).get i=f i := by
  induction n with
  | zero=>exact False.elim (Nat.not_lt_zero _ i.isLt)
  | succ n ih=>
    obtain ⟨j,jh⟩:=i
    cases j with
    | zero=>
      exact vecConsHeadValue zero (f (vecZeroIdx n)) (vecOfFn (fun i:Fin n=>f i.succ))
    | succ j=>
      have hj:j<n:=(nLtIff _ _).mp (unshift n j ((nLtIff _ _).mpr jh))
      let k:Fin n:=⟨j,hj⟩
      change (List.Vector.cons (f (vecZeroIdx n)) (vecOfFn (fun i:Fin n=>f i.succ))).get k.succ=f k.succ
      exact (vecConsSuccValue shift _ _ k).trans (ih (fun i=>f i.succ) k)

theorem vecOfFnInverse {α:Type u} {n:Nat} (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (v:Vect α n) :
    vecOfFn (fun i=>v.get i)=v :=
  vecExt outside _ _ (vecOfFnGetValue shift unshift zero n (fun i=>v.get i))

theorem vecOfFnTail {α:Type u} {n:Nat} (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:Fin (n+1) → α) :
    (vecOfFn f).tail=vecOfFn (fun i:Fin n=>f i.succ) := by
  apply vecExt outside
  intro i
  exact (vecTailGetValue shift (vecOfFn f) i).trans ((vecOfFnGetValue shift unshift zero (n+1) f i.succ).trans (vecOfFnGetValue shift unshift zero n (fun i=>f i.succ) i).symm)

theorem vecOfFnHead {α:Type u} {n:Nat} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:Fin (n+1) → α) :
    (vecOfFn f).head=f (vecZeroIdx n) :=
  (vecHeadValue zero _).symm.trans (vecOfFnGetValue shift unshift zero _ _ _)

theorem vecTailListValue {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (v:Vect α n) :
    v.tail.toList=v.toList.tail := by
  apply rotExtOpt
  intro i
  cases n with
  | zero=>
    have h:=vecEmptyValue outside v
    rw [h,vecEmptyValue outside v.tail]
    cases i <;> rfl
  | succ n=>
    by_cases hi:i<n
    · have hi':i+1<n+1:=(nLtIff _ _).mp (shift n i ((nLtIff _ _).mpr hi))
      change v.tail.val.rotGetOpt i=v.val.tail.rotGetOpt i
      rw [vecOptChecked len v.tail i hi]
      have he: v.get ⟨i+1,hi'⟩=v.tail.get ⟨i,hi⟩:=(vecTailGetValue shift v ⟨i,hi⟩).symm
      rw [←he,←vecOptChecked len v (i+1) hi']
      cases v with
      | mk l h=>cases l with | nil=>exact False.elim (Nat.noConfusion h) | cons a l=>rfl
    · have hn:n≤i:=(nLeIff _ _).mp (outside n i (fun p=>hi ((nLtIff _ _).mp p)))
      have h1:v.tail.val.length≤i:=(vecLenValue len v.tail).symm ▸ hn
      have h2:v.toList.tail.length≤i:=by
        cases v with
        | mk l h=>cases l with | nil=>exact False.elim (Nat.noConfusion h) | cons a l=>exact (Nat.succ.inj h).symm ▸ hn
      exact (rotOptNone _ _ h1).trans (rotOptNone _ _ h2).symm

def vecReverse {α:Type u} {n:Nat} (v:Vect α n) : Vect α n := ⟨v.toList.reverse,(rotRevLen _).trans v.property⟩

theorem vecReverseInv {α:Type u} {n:Nat} (outside:VecOutside) (v:Vect α n) : vecReverse (vecReverse v)=v := by
  apply vecExt outside
  intro i
  exact vecGetTransport _ _ (rotRevInv v.val) i

theorem vecReverseHead {α:Type u} {n:Nat} (len:VecLenUnique) (zero:VecZero) (comp:VecComplement) (v:Vect α (n+1)) :
    (vecReverse v).head=v.last := by
  rw [←vecHeadValue zero]
  have eq:0+n+1=v.val.length:=(congrArg Nat.succ (Nat.zero_add n)).trans (vecLenValue len v).symm
  have hn:n<n+1:=(nLtIff _ _).mp (comp (n+1) 0 n (congrArg Nat.succ (Nat.zero_add n)))
  change (vecReverse v).get ⟨0,(nLtIff _ _).mp (zero n)⟩=v.get ⟨n,hn⟩
  apply Option.some.inj
  rw [←vecOptChecked len (vecReverse v) 0 ((nLtIff _ _).mp (zero n))]
  change v.val.reverse.rotGetOpt 0=some (v.get ⟨n,hn⟩)
  rw [rotRevGet v.val 0 n eq,vecOptChecked len v n hn]

theorem vecMapTwoNil {α:Type u} {β:Type v} {γ:Type w} (outside:VecOutside) (f:α → β → γ) : vecMapTwo f List.Vector.nil List.Vector.nil=List.Vector.nil :=
  vecExt outside _ _ (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))

theorem vecMapTwoCons {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (v:Vect α n) (b:β) (r:Vect β n) (f:α → β → γ) :
    vecMapTwo f (List.Vector.cons a v) (List.Vector.cons b r)=List.Vector.cons (f a b) (vecMapTwo f v r) := by
  apply vecExt outside
  intro i
  obtain ⟨j,jh⟩:=i
  cases j with
  | zero=>
    rw [vecMapTwoGet len]
    exact (congrArg (fun x=>f x ((List.Vector.cons b r).get (vecZeroIdx n))) (vecConsHeadValue zero a v)).trans ((congrArg (f a) (vecConsHeadValue zero b r)).trans (vecConsHeadValue zero (f a b) (vecMapTwo f v r)).symm)
  | succ j=>
    let k:Fin n:=⟨j,(nLtIff _ _).mp (unshift n j ((nLtIff _ _).mpr jh))⟩
    change (vecMapTwo f (List.Vector.cons a v) (List.Vector.cons b r)).get k.succ=(List.Vector.cons (f a b) (vecMapTwo f v r)).get k.succ
    rw [vecMapTwoGet len,vecConsSuccValue shift a v,vecConsSuccValue shift b r,vecConsSuccValue shift (f a b),vecMapTwoGet len]

theorem vecRepSucc {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) :
    vecReplicate (n+1) a=List.Vector.cons a (vecReplicate n a) := by
  apply vecExt outside
  intro i
  obtain ⟨j,jh⟩:=i
  cases j with
  | zero=>exact (vecRepGet len a (vecZeroIdx n)).trans (vecConsHeadValue zero a (vecReplicate n a)).symm
  | succ j=>
    let k:Fin n:=⟨j,(nLtIff _ _).mp (unshift n j ((nLtIff _ _).mpr jh))⟩
    exact (vecRepGet len a k.succ).trans ((vecConsSuccValue shift a (vecReplicate n a) k).trans (vecRepGet len a k)).symm
theorem vecListOfFnGet {α:Type u} (unshift:VecUnshift) (n:Nat) (f:Fin n → α) (i:Nat) (hi:i<n) :
    (List.ofFn f).rotGetOpt i=some (f ⟨i,hi⟩) := by
  induction n generalizing i with
  | zero=>exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih=>
    have h:List.ofFn f=f (vecZeroIdx n)::List.ofFn (fun i:Fin n=>f i.succ) := vecFoldLoopSucc (fun i x=>f i::x) n (Nat.le_refl _) []
    rw [h]
    cases i with
    | zero=>rfl
    | succ i=>
      have hj:i<n:=(nLtIff _ _).mp (unshift n i ((nLtIff _ _).mpr hi))
      exact ih (fun j=>f j.succ) i hj

theorem vecOfFnListPA {α:Type u} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n → α) :
    (vecOfFn f).toList=List.ofFn f := by
  apply rotExtOpt
  intro i
  by_cases hi:i<n
  · change (vecOfFn f).val.rotGetOpt i=(List.ofFn f).rotGetOpt i
    rw [vecOptChecked len _ i hi,vecOfFnGetValue shift unshift zero,vecListOfFnGet unshift n f i hi]
  · have hn:n≤i:=(nLeIff _ _).mp (outside n i (fun h=>hi ((nLtIff _ _).mp h)))
    have h1:(vecOfFn f).val.length≤i:=(vecLenValue len _).symm ▸ hn
    have h2:(List.ofFn f).length≤i:=(congrArg List.length (vecOfFnList n f)) ▸ h1
    exact (rotOptNone _ _ h1).trans (rotOptNone _ _ h2).symm

theorem vecLastDefPA {α:Type u} {n:Nat} (len:VecLenUnique) (comp:VecComplement) (v:Vect α (n+1)) :
    v.last=v.get (Fin.last n) := by
  have hn:n<n+1:=(nLtIff _ _).mp (comp (n+1) 0 n (congrArg Nat.succ (Nat.zero_add n)))
  change v.get ⟨n,hn⟩=v.get ⟨n,hn⟩
  apply Option.some.inj
  exact (vecOptChecked len v n hn).symm.trans (vecOptChecked len v n hn)

theorem vecReverseListPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (comp:VecComplement) (v:Vect α n) :
    (vecReverse v).toList=v.toList.reverse := by
  apply rotExtOpt
  intro i
  by_cases hi:i<n
  · let j:=n-(i+1)
    have e:i+j+1=n:=rotCompWitness i n hi
    have hj:j<n:=(nLtIff _ _).mp (comp n i j e)
    have e':i+j+1=v.val.length:=e.trans (vecLenValue len v).symm
    have h1:(vecReverse v).val.rotGetOpt i=v.val.rotGetOpt j:=rotRevGet v.val i j e'
    have h2:=vecOptChecked len v j hj
    change (vecReverse v).val.rotGetOpt i=v.val.reverse.rotGetOpt i
    exact (h1.trans h2).trans ((rotRevGet v.val i j e').trans h2).symm
  · have hn:n≤i:=(nLeIff _ _).mp (outside n i (fun h=>hi ((nLtIff _ _).mp h)))
    have h1:(vecReverse v).val.length≤i:=(vecLenValue len _).symm ▸ hn
    have h2:v.val.reverse.length≤i:=((rotRevLen v.val).trans (vecLenValue len v)).symm ▸ hn
    exact (rotOptNone _ _ h1).trans (rotOptNone _ _ h2).symm
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v

theorem vecTailConsValue {α:Type u} {n:Nat} (outside:VecOutside) (shift:VecShift) (a:α) (v:Vect α n) :
    (List.Vector.cons a v).tail=v := by
  apply vecExt outside
  intro i
  exact (vecTailGetValue shift (List.Vector.cons a v) i).trans (vecConsSuccValue shift a v i)

theorem vecHeadConsValue {α:Type u} {n:Nat} (zero:VecZero) (a:α) (v:Vect α n) :
    (List.Vector.cons a v).head=a :=
  (vecHeadValue zero _).symm.trans (vecConsHeadValue zero a v)

theorem vecMapNilValue {α:Type u} {β:Type v} (outside:VecOutside) (f:α → β) : vecMap f List.Vector.nil=List.Vector.nil :=
  vecExt outside _ _ (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))

theorem vecMapConsValue {α:Type u} {β:Type v} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α → β) (a:α) (v:Vect α n) :
    vecMap f (List.Vector.cons a v)=List.Vector.cons (f a) (vecMap f v) := by
  apply vecExt outside
  intro i
  obtain ⟨j,jh⟩:=i
  cases j with
  | zero=>
    rw [vecMapGet len]
    exact (congrArg f (vecConsHeadValue zero a v)).trans (vecConsHeadValue zero (f a) (vecMap f v)).symm
  | succ j=>
    let k:Fin n:=⟨j,(nLtIff _ _).mp (unshift n j ((nLtIff _ _).mpr jh))⟩
    change (vecMap f (List.Vector.cons a v)).get k.succ=(List.Vector.cons (f a) (vecMap f v)).get k.succ
    rw [vecMapGet len,vecConsSuccValue shift,vecConsSuccValue shift,vecMapGet len]

theorem vecToListMkValue {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (l:List α) (h:l.length=n) :
    (show Vect α n from ⟨l,h⟩).toList=l := by
  let v:Vect α n:=⟨l,h⟩
  apply rotExtOpt
  intro i
  by_cases hi:i<n
  · change v.val.rotGetOpt i=l.rotGetOpt i
    exact (vecOptChecked len v i hi).trans (rotGetSome l i (h.symm ▸ hi)).symm
  · have hn:n≤i:=(nLeIff _ _).mp (outside n i (fun e=>hi ((nLtIff _ _).mp e)))
    exact (rotOptNone _ _ ((vecLenValue len v).symm ▸ hn)).trans (rotOptNone l i (h.symm ▸ hn)).symm

theorem rotTakeAllOfLe {α:Type u} (l:List α) (n:Nat) (h:l.length≤n) : l.take n=l := by
  induction l generalizing n with
  | nil=>cases n <;> rfl
  | cons a l ih=>cases n with
    | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n=>exact congrArg (List.cons a) (ih n (Nat.le_of_succ_le_succ h))

theorem vecMinRight {x y:Nat} (h:y≤x) : min x y=y := by
  by_cases g:x≤y
  · exact (Nat.min_eq_left g).trans (Nat.le_antisymm g h)
  · exact if_neg g

theorem vecTakeLen {α:Type u} (l:List α) (i:Nat) : (l.take i).length=min i l.length := by
  by_cases h:i≤l.length
  · rw [Nat.min_eq_left h]
    exact rotTakeLen l i h
  · have h':l.length≤i:=Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [vecMinRight h',rotTakeAllOfLe l i h']

def vecAppend {α:Type u} {n m:Nat} (v:Vect α n) (r:Vect α m) : Vect α (n+m) :=
  ⟨v.val++r.val,(rotAppendLen _ _).trans ((congrArg (fun z=>z+r.val.length) v.property).trans (congrArg (n+·) r.property))⟩
def vecDrop {α:Type u} {n:Nat} (i:Nat) (v:Vect α n) : Vect α (n-i) :=
  ⟨v.val.drop i,(rotDropLen _ _).trans (congrArg (·-i) v.property)⟩
def vecTake {α:Type u} {n:Nat} (i:Nat) (v:Vect α n) : Vect α (min i n) :=
  ⟨v.val.take i,(vecTakeLen _ _).trans (congrArg (min i) v.property)⟩

theorem vecAppendGetLeft {α:Type u} {n m:Nat} (len:VecLenUnique) (left:VecAppendLeft) (v:Vect α n) (r:Vect α m) (i:Fin n) :
    (vecAppend v r).get ⟨i.val,(nLtIff _ _).mp (left n m i.val ((nLtIff _ _).mpr i.isLt))⟩=v.get i := by
  have hi:i.val<n+m:=(nLtIff _ _).mp (left n m i.val ((nLtIff _ _).mpr i.isLt))
  apply Option.some.inj
  rw [←vecOptChecked len (vecAppend v r) i.val hi,←vecOptChecked len v i.val i.isLt]
  exact rotGetAppendLeft v.val r.val i.val ((vecLenValue len v).symm ▸ i.isLt)

theorem vecAppendGetRight {α:Type u} {n m:Nat} (len:VecLenUnique) (right:VecAppendRight) (v:Vect α n) (r:Vect α m) (i:Fin m) :
    (vecAppend v r).get ⟨n+i.val,(nLtIff _ _).mp (right n m i.val ((nLtIff _ _).mpr i.isLt))⟩=r.get i := by
  have hi:n+i.val<n+m:=(nLtIff _ _).mp (right n m i.val ((nLtIff _ _).mpr i.isLt))
  apply Option.some.inj
  rw [←vecOptChecked len (vecAppend v r) _ hi,←vecOptChecked len r i.val i.isLt]
  change (v.val++r.val).rotGetOpt (n+i.val)=r.val.rotGetOpt i.val
  exact (congrArg (v.val++r.val).rotGetOpt (congrArg (·+i.val) (vecLenValue len v).symm)).trans (rotGetAppendAt v.val r.val i.val)

theorem vecAppendListPA {α:Type u} {n m:Nat} (len:VecLenUnique) (outside:VecOutside) (left:VecAppendLeft) (right:VecAppendRight) (v:Vect α n) (r:Vect α m) :
    (vecAppend v r).toList=v.toList++r.toList := by
  apply rotExtOpt
  intro i
  change (vecAppend v r).val.rotGetOpt i=(v.val++r.val).rotGetOpt i
  by_cases h:i<n
  · have hi:i<n+m:=(nLtIff _ _).mp (left n m i ((nLtIff _ _).mpr h))
    rw [vecOptChecked len _ i hi,vecAppendGetLeft len left v r ⟨i,h⟩,←vecOptChecked len v i h]
    exact (rotGetAppendLeft v.val r.val i ((vecLenValue len v).symm ▸ h)).symm
  · have hn:n≤i:=(nLeIff _ _).mp (outside n i (fun e=>h ((nLtIff _ _).mp e)))
    let j:=i-n
    have ej:n+j=i:=addSub hn
    by_cases hj:j<m
    · have hi:n+j<n+m:=(nLtIff _ _).mp (right n m j ((nLtIff _ _).mpr hj))
      have e:v.val.length+j=i:=(congrArg (·+j) (vecLenValue len v)).trans ej
      calc
        _=(vecAppend v r).val.rotGetOpt (n+j) := congrArg (vecAppend v r).val.rotGetOpt ej.symm
        _=some ((vecAppend v r).get ⟨n+j,hi⟩) := vecOptChecked len _ _ hi
        _=some (r.get ⟨j,hj⟩) := congrArg some (vecAppendGetRight len right v r ⟨j,hj⟩)
        _=r.val.rotGetOpt j := (vecOptChecked len r j hj).symm
        _=(v.val++r.val).rotGetOpt (v.val.length+j) := (rotGetAppendAt _ _ _).symm
        _=(v.val++r.val).rotGetOpt i := congrArg (v.val++r.val).rotGetOpt e
    · have hm:m≤j:=(nLeIff _ _).mp (outside m j (fun e=>hj ((nLtIff _ _).mp e)))
      have hi:n+m≤i:=ej ▸ Nat.add_le_add_left hm n
      have h1:(vecAppend v r).val.length≤i:=(vecLenValue len _).symm ▸ hi
      exact (rotOptNone _ _ h1).trans (rotOptNone _ _ h1).symm

theorem vecDropIndex (n d i:Nat) (hi:i<n-d) : d+i<n := by
  have hd:d≤n:=by
    apply Nat.le_of_not_gt
    intro h
    have e:n-d=0:=subZero (Nat.le_of_lt h)
    exact Nat.not_lt_zero _ (e ▸ hi)
  exact (addSub hd) ▸ Nat.add_lt_add_left hi d

theorem vecDropGetValue {α:Type u} {n:Nat} (len:VecLenUnique) (right:VecAppendRight) (d:Nat) (v:Vect α n) (i:Fin (n-d)) :
    (vecDrop d v).get i=v.get ⟨d+i.val,vecDropIndex n d i.val i.isLt⟩ := by
  have hd:d≤n:=by
    apply Nat.le_of_not_gt
    intro h
    have e:n-d=0:=subZero (Nat.le_of_lt h)
    exact Nat.not_lt_zero i.val (e ▸ i.isLt)
  have h0:d+i.val<d+(n-d):=(nLtIff _ _).mp (right d (n-d) i.val ((nLtIff _ _).mpr i.isLt))
  have hi:d+i.val<n:=Eq.mp (congrArg (fun z => d+i.val<z) (addSub hd)) h0
  apply Option.some.inj
  rw [←vecOptChecked len (vecDrop d v) i.val i.isLt,←vecOptChecked len v (d+i.val) hi]
  exact rotGetDrop v.val d i.val

theorem vecDropListPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (right:VecAppendRight) (d:Nat) (v:Vect α n) :
    (vecDrop d v).toList=v.toList.drop d := by
  apply rotExtOpt
  intro i
  by_cases hi:i<n-d
  · change (vecDrop d v).val.rotGetOpt i=(v.val.drop d).rotGetOpt i
    rw [vecOptChecked len (vecDrop d v) i hi,vecDropGetValue len right d v ⟨i,hi⟩,←vecOptChecked len v (d+i) (vecDropIndex n d i hi),rotGetDrop]
  · have h:n-d≤i:=(nLeIff _ _).mp (outside _ _ (fun e=>hi ((nLtIff _ _).mp e)))
    have he:(vecDrop d v).val.length≤i:=(vecLenValue len _).symm ▸ h
    exact (rotOptNone _ _ he).trans (rotOptNone _ _ he).symm

theorem vecTakeBound (n d i:Nat) (hi:i<min d n) : i<n ∧ i<d := by
  by_cases h:d≤n
  · have a:i<d:=(Nat.min_eq_left h) ▸ hi
    exact ⟨Nat.lt_of_lt_of_le a h,a⟩
  · have h':n≤d:=Nat.le_of_lt (Nat.lt_of_not_ge h)
    have a:i<n:=(vecMinRight h') ▸ hi
    exact ⟨a,Nat.lt_of_lt_of_le a h'⟩

theorem vecTakeGetValue {α:Type u} {n:Nat} (len:VecLenUnique) (d:Nat) (v:Vect α n) (i:Fin (min d n)) :
    (vecTake d v).get i=v.get ⟨i.val,(vecTakeBound n d i.val i.isLt).1⟩ := by
  apply Option.some.inj
  rw [←vecOptChecked len (vecTake d v) i.val i.isLt,←vecOptChecked len v i.val (vecTakeBound n d i.val i.isLt).1]
  exact rotGetTake v.val d i.val (vecTakeBound n d i.val i.isLt).2

theorem vecTakeListPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (d:Nat) (v:Vect α n) :
    (vecTake d v).toList=v.toList.take d := by
  apply rotExtOpt
  intro i
  by_cases hi:i<min d n
  · change (vecTake d v).val.rotGetOpt i=(v.val.take d).rotGetOpt i
    rw [vecOptChecked len (vecTake d v) i hi,vecTakeGetValue len d v ⟨i,hi⟩,←vecOptChecked len v i (vecTakeBound n d i hi).1,rotGetTake v.val d i (vecTakeBound n d i hi).2]
  · have h:min d n≤i:=(nLeIff _ _).mp (outside _ _ (fun e=>hi ((nLtIff _ _).mp e)))
    have he:(vecTake d v).val.length≤i:=(vecLenValue len _).symm ▸ h
    exact (rotOptNone _ _ he).trans (rotOptNone _ _ he).symm

theorem vecAppendNilValue {α:Type u} {n:Nat} (outside:VecOutside) (v:Vect α n) : vecAppend v List.Vector.nil=v :=
  vecToListInjective outside _ _ (rotAppendNil v.val)

theorem vecAppendConsZero {α:Type u} {n m:Nat} (len:VecLenUnique) (zero:VecZero) (left:VecAppendLeft) (a:α) (v:Vect α n) (r:Vect α m) :
    (vecAppend (List.Vector.cons a v) r).get ⟨0,(nLtIff _ _).mp (left (n+1) m 0 (zero n))⟩=a := by
  apply Option.some.inj
  rw [←vecOptChecked len]
  cases v;rfl

theorem vecAppendConsSucc {α:Type u} {n m:Nat} (len:VecLenUnique) (shift:VecShift) (a:α) (v:Vect α n) (r:Vect α m) (i:Fin (n+m)) (hi:i.val+1<(n+1)+m) :
    (vecAppend (List.Vector.cons a v) r).get ⟨i.val+1,hi⟩=(vecAppend v r).get i := by
  have h':i.val+1<(n+m)+1:=(nLtIff _ _).mp (shift (n+m) i.val ((nLtIff _ _).mpr i.isLt))
  have h2:i.val+1<(n+1)+m:=(Nat.succ_add n m).symm ▸ h'
  change (vecAppend (List.Vector.cons a v) r).get ⟨i.val+1,h2⟩=(vecAppend v r).get ⟨i.val,i.isLt⟩
  apply Option.some.inj
  rw [←vecOptChecked len,←vecOptChecked len]
  cases v
  rfl
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u
theorem rotInsertLen {α:Type u} (l:List α) (i:Nat) (a:α) (hi:i≤l.length) :
    (l.insertIdx i a).length=l.length+1 := by
  induction l generalizing i with
  | nil=>cases i with
    | zero=>rfl
    | succ i=>exact False.elim (Nat.not_succ_le_zero _ hi)
  | cons b l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg Nat.succ (ih i (Nat.le_of_succ_le_succ hi))
theorem rotEraseLenSucc {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : (l.eraseIdx i).length+1=l.length := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg Nat.succ (ih i (Nat.lt_of_succ_lt_succ hi))
theorem rotEraseLen {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : (l.eraseIdx i).length=l.length-1 :=
  congrArg (·-1) (rotEraseLenSucc l i hi)
def vecInsert {α:Type u} {n:Nat} (a:α) (i:Fin (n+1)) (v:Vect α n) : Vect α (n+1) :=
  ⟨v.val.insertIdx i.val a,(rotInsertLen v.val i.val a (v.property.symm ▸ Nat.le_of_lt_succ i.isLt)).trans (congrArg Nat.succ v.property)⟩
def vecErase {α:Type u} {n:Nat} (i:Fin n) (v:Vect α n) : Vect α (n-1) :=
  ⟨v.val.eraseIdx i.val,(rotEraseLen v.val i.val (v.property.symm ▸ i.isLt)).trans (congrArg (·-1) v.property)⟩
theorem vecInsertListPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (a:α) (i:Fin (n+1)) (v:Vect α n) :
    (vecInsert a i v).val=v.val.insertIdx i.val a := by
  apply rotExtOpt
  intro j
  by_cases hj:j<n+1
  · exact (vecOptChecked len _ j hj).trans (rotGetSome _ _ ((vecLenValue len (vecInsert a i v)).symm ▸ hj)).symm
  · have hh:n+1≤j:=(nLeIff _ _).mp (outside _ _ (fun h=>hj ((nLtIff _ _).mp h)))
    have he:(vecInsert a i v).val.length≤j:=(vecLenValue len _).symm ▸ hh
    exact (rotOptNone _ _ he).trans (rotOptNone _ _ he).symm
theorem vecEraseListPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (i:Fin n) (v:Vect α n) :
    (vecErase i v).val=v.val.eraseIdx i.val := by
  apply rotExtOpt
  intro j
  by_cases hj:j<n-1
  · exact (vecOptChecked len _ j hj).trans (rotGetSome _ _ ((vecLenValue len (vecErase i v)).symm ▸ hj)).symm
  · have hh:n-1≤j:=(nLeIff _ _).mp (outside _ _ (fun h=>hj ((nLtIff _ _).mp h)))
    have he:(vecErase i v).val.length≤j:=(vecLenValue len _).symm ▸ hh
    exact (rotOptNone _ _ he).trans (rotOptNone _ _ he).symm
theorem rotEraseInsertSelf {α:Type u} (l:List α) (i:Nat) (a:α) (hi:i≤l.length) :
    (l.insertIdx i a).eraseIdx i=l := by
  induction l generalizing i with
  | nil=>cases i with
    | zero=>rfl
    | succ i=>exact False.elim (Nat.not_succ_le_zero _ hi)
  | cons b l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons b) (ih i (Nat.le_of_succ_le_succ hi))
theorem vecEraseInsertSelfPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (a:α) (v:Vect α n) (i:Fin (n+1)) :
    vecErase i (vecInsert a i v)=v :=
  vecToListInjective outside _ _ (rotEraseInsertSelf v.val i.val a ((vecLenValue len v).symm ▸ Nat.le_of_lt_succ i.isLt))
theorem rotInsertComm {α:Type u} (l:List α) (i j:Nat) (a b:α) (h:i≤j) (hj:j≤l.length) :
    (l.insertIdx i a).insertIdx (j+1) b=(l.insertIdx j b).insertIdx i a := by
  induction l generalizing i j with
  | nil=>
    cases j with
    | zero=>cases i with
      | zero=>rfl
      | succ i=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ j=>exact False.elim (Nat.not_succ_le_zero _ hj)
  | cons c l ih=>cases i with
    | zero=>rfl
    | succ i=>cases j with
      | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
      | succ j=>exact congrArg (List.cons c) (ih i j (Nat.le_of_succ_le_succ h) (Nat.le_of_succ_le_succ hj))
theorem vecInsertCommPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (a b:α) (i j:Fin (n+1)) (h:i≤j) (v:Vect α n) :
    vecInsert b j.succ (vecInsert a i v)=vecInsert a (Fin.castSucc i) (vecInsert b j v) :=
  vecToListInjective outside _ _ (rotInsertComm v.val i.val j.val a b h ((vecLenValue len v).symm ▸ Nat.le_of_lt_succ j.isLt))
theorem rotEraseInsertGE {α:Type u} (l:List α) (i j:Nat) (a:α) (h:j≤i) (hi:i<l.length) :
    (l.insertIdx j a).eraseIdx (i+1)=(l.eraseIdx i).insertIdx j a := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons b l ih=>cases j with
    | zero=>rfl
    | succ j=>cases i with
      | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
      | succ i=>exact congrArg (List.cons b) (ih i j (Nat.le_of_succ_le_succ h) (Nat.lt_of_succ_lt_succ hi))
theorem rotEraseInsertLT {α:Type u} (l:List α) (i j:Nat) (a:α) (h:i<j) (hj:j≤l.length) :
    (l.insertIdx j a).eraseIdx i=(l.eraseIdx i).insertIdx (j-1) a := by
  induction l generalizing i j with
  | nil=>exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le h hj))
  | cons b l ih=>cases j with
    | zero=>exact False.elim (Nat.not_lt_zero _ h)
    | succ j=>cases i with
      | zero=>rfl
      | succ i=>
        cases j with
        | zero=>exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h))
        | succ j=>exact congrArg (List.cons b) (ih i (j+1) (Nat.lt_of_succ_lt_succ h) (Nat.le_of_succ_le_succ hj))
theorem vecPredBound (n j:Nat) (hj:j<n+1) (hp:0<j) : j-1<n := by
  cases j with
  | zero=>exact False.elim (Nat.not_lt_zero _ hp)
  | succ j=>exact Nat.lt_of_succ_lt_succ hj
def vecPredAbove {n:Nat} (p:Fin n) (i:Fin (n+1)) : Fin n :=
  if h:p.castSucc<i then ⟨i.val-1,vecPredBound n i.val i.isLt (Nat.lt_of_le_of_lt (Nat.zero_le _) h)⟩
  else ⟨i.val,Nat.lt_of_le_of_lt (Nat.le_of_not_gt h) p.isLt⟩
theorem vecEraseInsertApartPA {α:Type u} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (a:α) (v:Vect α (n+1)) (i:Fin (n+1)) (j:Fin (n+2)) :
    vecErase (j.succAbove i) (vecInsert a j v)=vecInsert a (vecPredAbove i j) (vecErase i v) := by
  apply vecToListInjective outside
  change (v.val.insertIdx j.val a).eraseIdx (j.succAbove i).val=(v.val.eraseIdx i.val).insertIdx (vecPredAbove i j).val a
  unfold Fin.succAbove vecPredAbove
  by_cases h:i.castSucc<j
  · rw [if_pos h,dif_pos h]
    exact rotEraseInsertLT v.val i.val j.val a h ((vecLenValue len v).symm ▸ Nat.le_of_lt_succ j.isLt)
  · rw [if_neg h,dif_neg h]
    exact rotEraseInsertGE v.val i.val j.val a (Nat.le_of_not_gt h) ((vecLenValue len v).symm ▸ i.isLt)
theorem vecZeroSubsingleton {α:Type u} (outside:VecOutside) : Subsingleton (Vect α 0) :=
  ⟨fun a b=>vecExt outside a b (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))⟩
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
def sortInsertPos {α:Type u} (r:α → α → Prop) [DecidableRel r] (a:α) : List α → Nat
  | []=>0
  | b::l=>if r a b then 0 else sortInsertPos r a l+1
theorem sortInsertPosBound {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] (a:α) (l:List α) :
    sortInsertPos r a l≤l.length := by
  induction l with
  | nil=>exact Nat.le_of_lt_succ ((nLtIff _ _).mp (zero 0))
  | cons b l ih=>
    change (if r a b then 0 else sortInsertPos r a l+1)≤l.length+1
    by_cases h:r a b
    · rw [if_pos h]
      exact Nat.le_of_lt_succ ((nLtIff _ _).mp (zero (l.length+1)))
    · rw [if_neg h]
      exact Nat.le_of_lt_succ ((nLtIff _ _).mp (shift (l.length+1) (sortInsertPos r a l) ((nLtIff _ _).mpr (Nat.lt_succ_of_le ih))))
theorem sortInsertAt {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] (a:α) (l:List α) :
    List.orderedInsert r a l=l.insertIdx (sortInsertPos r a l) a := by
  induction l with
  | nil=>
    have e:sortInsertPos r a ([]:List α)=0:=Nat.le_antisymm (sortInsertPosBound shift zero r a []) (Nat.zero_le _)
    rw [e];rfl
  | cons b l ih=>
    change (if r a b then a::b::l else b::List.orderedInsert r a l)=(b::l).insertIdx (if r a b then 0 else sortInsertPos r a l+1) a
    by_cases h:r a b
    · rw [if_pos h,if_pos h]
      rfl
    · rw [if_neg h,if_neg h]
      exact congrArg (List.cons b) ih
theorem sortInsertLenPA {α:Type u} (len:VecLenUnique) (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] (a:α) (l:List α) :
    (List.orderedInsert r a l).length=l.length+1 := by
  rw [sortInsertAt shift zero r a l]
  have h:=rotInsertLen l (sortInsertPos r a l) a (sortInsertPosBound shift zero r a l)
  exact len _ _ ((nLeIff _ _).mpr (Nat.le_of_eq h)) ((nLeIff _ _).mpr (Nat.le_of_eq h.symm))
theorem sortNativeInsertPerm {α:Type u} (a:α) (l:List α) (i:Nat) (hi:i≤l.length) : List.Perm (l.insertIdx i a) (a::l) := by
  induction l generalizing i with
  | nil=>cases i with
    | zero=>exact List.Perm.refl _
    | succ i=>exact False.elim (Nat.not_succ_le_zero _ hi)
  | cons b l ih=>cases i with
    | zero=>exact List.Perm.refl _
    | succ i=>exact (List.Perm.cons b (ih i (Nat.le_of_succ_le_succ hi))).trans (List.Perm.swap a b l)
theorem sortInsertPermPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] (a:α) (l:List α) :
    List.Perm (List.orderedInsert r a l) (a::l) := by
  rw [sortInsertAt shift zero r a l]
  exact sortNativeInsertPerm a l _ (sortInsertPosBound shift zero r a l)
theorem sortConsMemIff {α:Type u} (a b:α) (l:List α) : a∈b::l↔a=b∨a∈l := by
  constructor
  · intro h
    cases h with
    | head=>exact Or.inl rfl
    | tail _ h=>exact Or.inr h
  · intro h
    cases h with
    | inl e=>cases e;exact List.Mem.head _
    | inr h=>exact List.Mem.tail _ h
theorem sortInsertMemPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] (a b:α) (l:List α) :
    a∈List.orderedInsert r b l↔a=b∨a∈l :=
  let h:=sortInsertPermPA shift zero r b l
  (Iff.intro (rotPermMem h) (rotPermMem h.symm)).trans (sortConsMemIff a b l)
theorem sortPermPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] (l:List α) :
    List.Perm (List.insertionSort r l) l := by
  induction l with
  | nil=>exact List.Perm.nil
  | cons a l ih=>exact (sortInsertPermPA shift zero r a (List.insertionSort r l)).trans (List.Perm.cons a ih)
theorem sortMemPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] (a:α) (l:List α) :
    a∈List.insertionSort r l↔a∈l :=
  let h:=sortPermPA shift zero r l
  ⟨rotPermMem h,rotPermMem h.symm⟩
theorem sortLenPA {α:Type u} (len:VecLenUnique) (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] (l:List α) :
    (List.insertionSort r l).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact (sortInsertLenPA len shift zero r a (List.insertionSort r l)).trans (congrArg Nat.succ ih)
theorem sortConsForallPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] (a:α) (l:List α) (h:∀ b∈l,r a b) :
    List.insertionSort r (a::l)=a::List.insertionSort r l := by
  have h':∀ b∈List.insertionSort r l,r a b:=fun b hb=>h b ((sortMemPA shift zero r b l).mp hb)
  change List.orderedInsert r a (List.insertionSort r l)=_
  generalize he:List.insertionSort r l=q at h' ⊢
  cases q with
  | nil=>rfl
  | cons b l=>
    change (if r a b then a::b::l else b::List.orderedInsert r a l)=_
    exact if_pos (h' b (List.Mem.head _))
theorem sortNativeInsertSublist {α:Type u} (a:α) (l:List α) (i:Nat) (hi:i≤l.length) : List.Sublist l (l.insertIdx i a) := by
  induction l generalizing i with
  | nil=>cases i with
    | zero=>exact List.Sublist.cons _ List.Sublist.slnil
    | succ i=>exact False.elim (Nat.not_succ_le_zero _ hi)
  | cons b l ih=>cases i with
    | zero=>exact List.Sublist.cons _ (List.Sublist.refl _)
    | succ i=>exact List.Sublist.cons_cons b (ih i (Nat.le_of_succ_le_succ hi))
theorem sortInsertSublistPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] (a:α) (l:List α) :
    List.Sublist l (List.orderedInsert r a l) := by
  rw [sortInsertAt shift zero r a l]
  exact sortNativeInsertSublist a l _ (sortInsertPosBound shift zero r a l)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
theorem sortInsertNilPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] (a:α) :
    List.orderedInsert r a []=[a] :=
  (sortInsertAt shift zero r a []).trans rfl
theorem sortInsertConsPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] (a b:α) (l:List α) :
    List.orderedInsert r a (b::l)=if r a b then a::b::l else b::List.orderedInsert r a l := by
  rw [sortInsertAt shift zero r a (b::l)]
  by_cases h:r a b
  · rw [if_pos h]
    change (b::l).insertIdx (if r a b then 0 else sortInsertPos r a l+1) a=_
    rw [if_pos h];rfl
  · rw [if_neg h]
    change (b::l).insertIdx (if r a b then 0 else sortInsertPos r a l+1) a=_
    rw [if_neg h]
    exact congrArg (List.cons b) (sortInsertAt shift zero r a l).symm
theorem sortSortNilPA {α:Type u} (len:VecLenUnique) (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] :
    List.insertionSort r ([]:List α)=[] := by
  have h:=sortLenPA len shift zero r ([]:List α)
  generalize e:List.insertionSort r ([]:List α)=l at h ⊢
  cases l with
  | nil=>rfl
  | cons a l=>exact False.elim (Nat.noConfusion h)
theorem sortSortConsPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] (a:α) (l:List α) :
    List.insertionSort r (a::l)=List.orderedInsert r a (List.insertionSort r l) :=
  let h:=sortInsertAt shift zero r a (List.insertionSort r l)
  h.trans h.symm
theorem sortNativeInsertMap {α:Type u} {β:Type v} (f:α → β) (a:α) (l:List α) (i:Nat) (hi:i≤l.length) :
    (l.insertIdx i a).map f=(l.map f).insertIdx i (f a) := by
  induction l generalizing i with
  | nil=>cases i with
    | zero=>rfl
    | succ i=>exact False.elim (Nat.not_succ_le_zero _ hi)
  | cons b l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons (f b)) (ih i (Nat.le_of_succ_le_succ hi))
theorem sortInsertMapPosition {α:Type u} {β:Type v} (r:α → α → Prop) [DecidableRel r] (s:β → β → Prop) [DecidableRel s]
    (f:α → β) (l:List α) (x:α) (h:∀ a∈l,r x a↔s (f x) (f a)) :
    sortInsertPos r x l=sortInsertPos s (f x) (l.map f) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (if r x a then 0 else sortInsertPos r x l+1)=(if s (f x) (f a) then 0 else sortInsertPos s (f x) (l.map f)+1)
    by_cases hr:r x a
    · rw [if_pos hr,if_pos ((h a (List.Mem.head _)).mp hr)]
    · rw [if_neg hr,if_neg (fun hs=>hr ((h a (List.Mem.head _)).mpr hs))]
      exact congrArg Nat.succ (ih (fun b hb=>h b (List.Mem.tail _ hb)))
theorem sortInsertMapPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] (s:β → β → Prop) [DecidableRel s]
    (f:α → β) (l:List α) (x:α) (h:∀ a∈l,r x a↔s (f x) (f a)) :
    (List.orderedInsert r x l).map f=List.orderedInsert s (f x) (l.map f) := by
  rw [sortInsertAt shift zero r x l,sortInsertAt shift zero s (f x) (l.map f)]
  exact (sortNativeInsertMap f x l _ (sortInsertPosBound shift zero r x l)).trans
    (congrArg (fun k=>(l.map f).insertIdx k (f x)) (sortInsertMapPosition r s f l x h))
theorem sortMapPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] (s:β → β → Prop) [DecidableRel s]
    (f:α → β) (l:List α) (h:∀ a∈l,∀ b∈l,r a b↔s (f a) (f b)) :
    (List.insertionSort r l).map f=List.insertionSort s (l.map f) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (List.orderedInsert r a (List.insertionSort r l)).map f=List.orderedInsert s (f a) (List.insertionSort s (l.map f))
    have he:=sortInsertMapPA shift zero r s f (List.insertionSort r l) a
      (fun b hb=>h a (List.Mem.head _) b (List.Mem.tail _ ((sortMemPA shift zero r b l).mp hb)))
    exact he.trans (congrArg (List.orderedInsert s (f a)) (ih (fun b hb c hc=>h b (List.Mem.tail _ hb) c (List.Mem.tail _ hc))))
theorem sortDecideFalse (p:Prop) [d:Decidable p] (h:¬p) : @decide p d=false := by
  cases d with
  | isTrue hp=>exact False.elim (h hp)
  | isFalse hp=>rfl
theorem sortDecideTrue (p:Prop) [d:Decidable p] (h:p) : @decide p d=true := by
  cases d with
  | isTrue hp=>rfl
  | isFalse hp=>exact False.elim (hp h)
theorem sortInsertTakePos {α:Type u} (r:α → α → Prop) [DecidableRel r] (a:α) (l:List α) :
    l.takeWhile (fun b=>decide (¬ r a b))=l.take (sortInsertPos r a l) := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    change (match decide (¬r a b) with | true=>b::l.takeWhile (fun b=>decide (¬r a b)) | false=>[])=(b::l).take (if r a b then 0 else sortInsertPos r a l+1)
    by_cases h:r a b
    · rw [if_pos h]
      have hd:decide (¬r a b)=false:=sortDecideFalse _ (fun hn=>hn h)
      rw [hd];rfl
    · rw [if_neg h]
      have hd:decide (¬r a b)=true:=sortDecideTrue _ h
      rw [hd]
      exact congrArg (List.cons b) ih
theorem sortInsertDropPos {α:Type u} (r:α → α → Prop) [DecidableRel r] (a:α) (l:List α) :
    l.dropWhile (fun b=>decide (¬r a b))=l.drop (sortInsertPos r a l) := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    change (match decide (¬r a b) with | true=>l.dropWhile (fun b=>decide (¬r a b)) | false=>b::l)=(b::l).drop (if r a b then 0 else sortInsertPos r a l+1)
    by_cases h:r a b
    · rw [if_pos h]
      have hd:decide (¬r a b)=false:=sortDecideFalse _ (fun hn=>hn h)
      rw [hd];rfl
    · rw [if_neg h]
      have hd:decide (¬r a b)=true:=sortDecideTrue _ h
      rw [hd];exact ih
theorem sortNativeInsertSplit {α:Type u} (a:α) (l:List α) (i:Nat) (hi:i≤l.length) :
    l.insertIdx i a=l.take i++a::l.drop i := by
  induction l generalizing i with
  | nil=>cases i with
    | zero=>rfl
    | succ i=>exact False.elim (Nat.not_succ_le_zero _ hi)
  | cons b l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons b) (ih i (Nat.le_of_succ_le_succ hi))
theorem sortInsertTakeDropPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] (a:α) (l:List α) :
    List.orderedInsert r a l=(l.takeWhile fun b=>decide (¬r a b))++a::(l.dropWhile fun b=>decide (¬r a b)) := by
  rw [sortInsertAt shift zero r a l,sortInsertTakePos,sortInsertDropPos]
  exact sortNativeInsertSplit a l _ (sortInsertPosBound shift zero r a l)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u
def sortTally {α:Type u} (p:α → Bool) : List α → Nat
  | []=>0
  | a::l=>(if p a then 1 else 0)+sortTally p l
theorem sortCountGo {α:Type u} (p:α → Bool) (l:List α) (k:Nat) :
    List.countP.go p l k=sortTally p l+k := by
  induction l generalizing k with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>
    change (bif p a then List.countP.go p l (k+1) else List.countP.go p l k)=((if p a then 1 else 0)+sortTally p l)+k
    cases e:p a
    · change List.countP.go p l k=(0+sortTally p l)+k
      rw [Nat.zero_add]
      exact ih k
    · change List.countP.go p l (k+1)=(1+sortTally p l)+k
      calc
        _=sortTally p l+(k+1):=ih _
        _=(sortTally p l+k)+1:=(Nat.add_assoc _ _ _).symm
        _=1+(sortTally p l+k):=Nat.add_comm _ _
        _=_:=(Nat.add_assoc _ _ _).symm
theorem sortCountPTally {α:Type u} (p:α → Bool) (l:List α) :
    l.countP p=sortTally p l :=
  (sortCountGo p l 0).trans (Nat.add_zero _)
theorem sortCountStep {α:Type u} [BEq α] (a b:α) (l:List α) :
    List.count a (b::l)=(if b==a then 1 else 0)+List.count a l :=
  (sortCountPTally (fun x=>x==a) (b::l)).trans (congrArg (Nat.add (if b==a then 1 else 0)) (sortCountPTally (fun x=>x==a) l).symm)
theorem sortTallyPerm {α:Type u} (p:α → Bool) {l r:List α} (h:List.Perm l r) : sortTally p l=sortTally p r := by
  induction h with
  | nil=>rfl
  | cons a h ih=>exact congrArg (Nat.add (if p a then 1 else 0)) ih
  | swap a b l=>
    change (if p b then 1 else 0)+((if p a then 1 else 0)+sortTally p l)=(if p a then 1 else 0)+((if p b then 1 else 0)+sortTally p l)
    exact Nat.add_left_comm _ _ _
  | trans h₁ h₂ ih₁ ih₂=>exact ih₁.trans ih₂
theorem sortCountPerm {α:Type u} [BEq α] (a:α) {l r:List α} (h:List.Perm l r) : List.count a l=List.count a r :=
  (sortCountPTally (fun x=>x==a) l).trans ((sortTallyPerm _ h).trans (sortCountPTally (fun x=>x==a) r).symm)
theorem sortInsertCountPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] [DecidableEq α] (l:List α) (a b:α) :
    List.count a (List.orderedInsert r b l)=List.count a l+if b=a then 1 else 0 := by
  calc
    _=List.count a (b::l):=sortCountPerm a (sortInsertPermPA shift zero r b l)
    _=(if b==a then 1 else 0)+List.count a l:=sortCountStep a b l
    _=List.count a l+(if b==a then 1 else 0):=Nat.add_comm _ _
    _=_:=by
      change List.count a l+(if decide (b=a) then 1 else 0)=_
      by_cases h:b=a
      · rw [sortDecideTrue _ h,if_pos h];rfl
      · rw [sortDecideFalse _ h,if_neg h];rfl
theorem sortPairwiseEqPA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] (l:List α) (h:List.Pairwise r l) :
    List.insertionSort r l=l := by
  induction h with
  | nil=>rfl
  | @cons a l hhead htail ih=>exact (sortConsForallPA shift zero r a l hhead).trans (congrArg (List.cons a) ih)
theorem sortInsertPairwisePA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r]
    (a:α) (l:List α) (h:List.Pairwise r l) : List.Pairwise r (List.orderedInsert r a l) := by
  induction h with
  | nil=>
    rw [sortInsertNilPA shift zero]
    exact List.Pairwise.cons (fun b hb=>False.elim (nomatch hb)) List.Pairwise.nil
  | @cons b l hhead htail ih=>
    rw [sortInsertConsPA shift zero]
    by_cases hr:r a b
    · rw [if_pos hr]
      exact List.Pairwise.cons (fun x hx=>by
        cases hx with
        | head=>exact hr
        | tail _ hx=>exact trans_of r hr (hhead x hx)) (List.Pairwise.cons hhead htail)
    · rw [if_neg hr]
      apply List.Pairwise.cons _ ih
      intro x hx
      cases (sortInsertMemPA shift zero r x a l).mp hx with
      | inl e=>
        cases e
        cases total_of r a b with
        | inl h=>exact False.elim (hr h)
        | inr h=>exact h
      | inr h=>exact hhead x h
theorem sortPairwisePA {α:Type u} (shift:VecShift) (zero:VecZero) (r:α → α → Prop) [DecidableRel r] [Std.Total r] [IsTrans α r] (l:List α) :
    List.Pairwise r (List.insertionSort r l) := by
  induction l with
  | nil=>exact List.Pairwise.nil
  | cons a l ih=>exact sortInsertPairwisePA shift zero r a (List.insertionSort r l) ih
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u
abbrev SortStrict := ∀ i j:Nat,NLe i j → (i=j → False) → NLt i j
abbrev SortLEShift := ∀ i j:Nat,NLe i j → NLe (i+1) (j+1)
abbrev SortLEUnshift := ∀ i j:Nat,NLe (i+1) (j+1) → NLe i j
abbrev SortTrans := ∀ i j k:Nat,NLt i j → NLt j k → NLt i k
abbrev SortReverseOrder := ∀ n i j x y:Nat,i+x+1=n → j+y+1=n → NLt i j → NLt y x
theorem sortPairIndexPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (r:α → α → Prop) (l:List α) :
    List.Pairwise r l↔∀ (i j:Fin l.length),i.val<j.val → r (l.get i) (l.get j) := by
  constructor
  · intro h
    induction h with
    | nil=>intro i j h;exact False.elim (Nat.not_lt_zero _ i.isLt)
    | @cons a l hhead htail ih=>
      intro i j hij
      obtain ⟨i,hi⟩:=i
      obtain ⟨j,hj⟩:=j
      cases i with
      | zero=>cases j with
        | zero=>exact False.elim (Nat.lt_irrefl _ hij)
        | succ j=>
          have hj':j<l.length:=(nLtIff _ _).mp (unshift l.length j ((nLtIff _ _).mpr hj))
          exact hhead _ (rotGetMem l j hj')
      | succ i=>cases j with
        | zero=>exact False.elim (Nat.not_lt_zero _ hij)
        | succ j=>
          have hi':i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))
          have hj':j<l.length:=(nLtIff _ _).mp (unshift l.length j ((nLtIff _ _).mpr hj))
          have hij':i<j:=(nLtIff _ _).mp (unshift j i ((nLtIff _ _).mpr hij))
          exact ih ⟨i,hi'⟩ ⟨j,hj'⟩ hij'
  · intro h
    induction l with
    | nil=>exact List.Pairwise.nil
    | cons a l ih=>
      apply List.Pairwise.cons
      · intro b hb
        obtain ⟨j,hj,e⟩:=rotMemGet hb
        have hj':j+1<l.length+1:=(nLtIff _ _).mp (shift l.length j ((nLtIff _ _).mpr hj))
        have h0:0<l.length+1:=(nLtIff _ _).mp (zero l.length)
        have h' := h ⟨0,h0⟩ ⟨j+1,hj'⟩ ((nLtIff _ _).mp (zero j))
        change r a (l.get ⟨j,hj⟩) at h'
        exact e ▸ h'
      · apply ih
        intro i j hij
        have hi':i.val+1<l.length+1:=(nLtIff _ _).mp (shift l.length i.val ((nLtIff _ _).mpr i.isLt))
        have hj':j.val+1<l.length+1:=(nLtIff _ _).mp (shift l.length j.val ((nLtIff _ _).mpr j.isLt))
        have h':i.val+1<j.val+1:=(nLtIff _ _).mp (shift j.val i.val ((nLtIff _ _).mpr hij))
        exact h ⟨i.val+1,hi'⟩ ⟨j.val+1,hj'⟩ h'
theorem sortWeakIndexPA {α:Type u} (strict:SortStrict) (r:α → α → Prop) (refl:∀ a,r a a) (l:List α) :
    (∀ (i j:Fin l.length),i.val≤j.val → r (l.get i) (l.get j))↔(∀ (i j:Fin l.length),i.val<j.val → r (l.get i) (l.get j)) := by
  constructor
  · intro h i j hij
    exact h i j (Nat.le_of_lt hij)
  · intro h i j hij
    by_cases eq:i.val=j.val
    · have e:i=j:=Fin.eq_of_val_eq eq
      cases e
      exact refl _
    · exact h i j ((nLtIff _ _).mp (strict i.val j.val ((nLeIff _ _).mpr hij) eq))
def sortLECF {α:Type u} [Preorder α] (l:List α) : Prop := ∀ i j:Fin l.length,i.val≤j.val → l.get i≤l.get j
def sortGECF {α:Type u} [Preorder α] (l:List α) : Prop := ∀ i j:Fin l.length,i.val≤j.val → l.get j≤l.get i
def sortLTCF {α:Type u} [Preorder α] (l:List α) : Prop := ∀ i j:Fin l.length,i.val<j.val → l.get i<l.get j
def sortGTCF {α:Type u} [Preorder α] (l:List α) : Prop := ∀ i j:Fin l.length,i.val<j.val → l.get j<l.get i
theorem sortLEPairPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List α) :
    sortLECF l↔List.Pairwise (·≤·) l :=
  (sortWeakIndexPA strict (·≤·) le_refl l).trans (sortPairIndexPA shift unshift zero (·≤·) l).symm
theorem sortGEPairPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List α) :
    sortGECF l↔List.Pairwise (·≥·) l :=
  (sortWeakIndexPA strict (·≥·) le_refl l).trans (sortPairIndexPA shift unshift zero (·≥·) l).symm
theorem sortLTPairPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    sortLTCF l↔List.Pairwise (·<·) l :=
  (sortPairIndexPA shift unshift zero (·<·) l).symm
theorem sortGTPairPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    sortGTCF l↔List.Pairwise (·>·) l :=
  (sortPairIndexPA shift unshift zero (·>·) l).symm
theorem sortLEGetElemPA {α:Type u} [Preorder α] (strict:SortStrict) (l:List α) :
    sortLECF l↔∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},i≤j → l.get ⟨i,hi⟩≤l.get ⟨j,hj⟩ := by
  have h:=sortWeakIndexPA strict (·≤·) le_refl l
  exact ⟨fun p i j hi hj le=>h.mpr (h.mp p) ⟨i,hi⟩ ⟨j,hj⟩ le,fun p i j le=>h.mpr (h.mp (fun a b e=>p e)) i j le⟩
theorem sortGEGetElemPA {α:Type u} [Preorder α] (strict:SortStrict) (l:List α) :
    sortGECF l↔∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},j≤i → l.get ⟨i,hi⟩≤l.get ⟨j,hj⟩ := by
  have h:=sortWeakIndexPA strict (·≥·) le_refl l
  exact ⟨fun p i j hi hj le=>h.mpr (h.mp p) ⟨j,hj⟩ ⟨i,hi⟩ le,fun p i j le=>h.mpr (h.mp (fun a b e=>p e)) i j le⟩
theorem sortLTGetElemPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    sortLTCF l↔∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},i<j → l.get ⟨i,hi⟩<l.get ⟨j,hj⟩ := by
  have h:=sortPairIndexPA shift unshift zero (·<·) l
  exact ⟨fun p i j hi hj lt=>h.mp (h.mpr p) ⟨i,hi⟩ ⟨j,hj⟩ lt,fun p i j lt=>h.mp (h.mpr (fun a b e=>p e)) i j lt⟩
theorem sortGTGetElemPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    sortGTCF l↔∀ {i j:Nat} {hi:i<l.length} {hj:j<l.length},j<i → l.get ⟨i,hi⟩<l.get ⟨j,hj⟩ := by
  have h:=sortPairIndexPA shift unshift zero (·>·) l
  exact ⟨fun p i j hi hj lt=>h.mp (h.mpr p) ⟨j,hj⟩ ⟨i,hi⟩ lt,fun p i j lt=>h.mp (h.mpr (fun a b e=>p e)) i j lt⟩
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u
theorem sortLTWeakPA {α:Type u} [Preorder α] (strict:SortStrict) (l:List α) (h:sortLTCF l) : sortLECF l :=
  (sortWeakIndexPA strict (·≤·) le_refl l).mpr (fun i j hlt=>le_of_lt (h i j hlt))
theorem sortGTWeakPA {α:Type u} [Preorder α] (strict:SortStrict) (l:List α) (h:sortGTCF l) : sortGECF l :=
  (sortWeakIndexPA strict (·≥·) le_refl l).mpr (fun i j hlt=>le_of_lt (h i j hlt))
theorem sortLTNodupPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (h:sortLTCF l) :
    l.Nodup := by
  apply (sortPairIndexPA shift unshift zero (·≠·) l).mpr
  intro i j hlt he
  have hs:=h i j hlt
  rw [he] at hs
  exact lt_irrefl _ hs
theorem sortGTNodupPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (h:sortGTCF l) :
    l.Nodup := by
  apply (sortPairIndexPA shift unshift zero (·≠·) l).mpr
  intro i j hlt he
  have hs:=h i j hlt
  rw [he] at hs
  exact lt_irrefl _ hs
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v
theorem sortPairChainPA {α:Type u} (r:α → α → Prop) (trans:∀ a b c,r a b → r b c → r a c) (l:List α) :
    List.Pairwise r l↔List.IsChain r l := by
  constructor
  · intro h
    induction h with
    | nil=>exact List.IsChain.nil
    | @cons a l hhead htail ih=>
      cases l with
      | nil=>exact List.IsChain.singleton a
      | cons b l=>exact List.IsChain.cons_cons (hhead b (List.Mem.head _)) ih
  · intro h
    induction h with
    | nil=>exact List.Pairwise.nil
    | singleton a=>exact List.Pairwise.cons (fun b hb=>False.elim (nomatch hb)) List.Pairwise.nil
    | @cons_cons a b l hab hchain ih=>
      apply List.Pairwise.cons _ ih
      intro c hc
      cases hc with
      | head=>exact hab
      | tail _ hc=>
        cases ih with
        | cons hhead htail=>exact trans a b c hab (hhead c hc)
theorem sortReverseGetCF {α:Type u} (l:List α) (i j:Nat) (hi:i<l.reverse.length) (hj:j<l.length) (e:i+j+1=l.length) :
    l.reverse.get ⟨i,hi⟩=l.get ⟨j,hj⟩ :=
  Option.some.inj ((rotGetSome l.reverse i hi).symm.trans ((rotRevGet l i j e).trans (rotGetSome l j hj)))
theorem sortReversePairTo {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (rev:SortReverseOrder)
    (r:α → α → Prop) (l:List α) (h:List.Pairwise r l.reverse) : List.Pairwise (fun a b=>r b a) l := by
  apply (sortPairIndexPA shift unshift zero _ l).mpr
  intro i j hij
  let x:=l.length-(j.val+1)
  let y:=l.length-(i.val+1)
  have ex:j.val+x+1=l.length:=rotCompWitness j.val l.length j.isLt
  have ey:i.val+y+1=l.length:=rotCompWitness i.val l.length i.isLt
  have hx:x<l.reverse.length:=(rotRevLen l).symm ▸ (nLtIff _ _).mp (comp l.length j.val x ex)
  have hy:y<l.reverse.length:=(rotRevLen l).symm ▸ (nLtIff _ _).mp (comp l.length i.val y ey)
  have hxy:x<y:=(nLtIff _ _).mp (rev l.length i.val j.val y x ey ex ((nLtIff _ _).mpr hij))
  have hrel:=(sortPairIndexPA shift unshift zero r l.reverse).mp h ⟨x,hx⟩ ⟨y,hy⟩ hxy
  have e1:=sortReverseGetCF l x j.val hx j.isLt ((congrArg Nat.succ (Nat.add_comm x j.val)).trans ex)
  have e2:=sortReverseGetCF l y i.val hy i.isLt ((congrArg Nat.succ (Nat.add_comm y i.val)).trans ey)
  exact e1 ▸ e2 ▸ hrel
theorem sortReversePairPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (rev:SortReverseOrder)
    (r:α → α → Prop) (l:List α) : List.Pairwise r l.reverse↔List.Pairwise (fun a b=>r b a) l := by
  constructor
  · exact sortReversePairTo shift unshift zero comp rev r l
  · intro h
    have h':List.Pairwise (fun a b=>r b a) l.reverse.reverse:=(rotRevInv l).symm ▸ h
    exact sortReversePairTo shift unshift zero comp rev (fun a b=>r b a) l.reverse h'
theorem sortMapGetCF {α:Type u} {β:Type v} (f:α → β) (l:List α) (i:Nat) (hi:i<l.length) (hi':i<(l.map f).length) :
    (l.map f).get ⟨i,hi'⟩=f (l.get ⟨i,hi⟩) := by
  apply Option.some.inj
  rw [←rotGetSome (l.map f) i hi',rotMapGet,rotGetSome l i hi]
  rfl
theorem sortPairMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (r:α → α → Prop) (s:β → β → Prop) (f:α → β) (l:List α) (h:∀ a b,s (f a) (f b)↔r a b) :
    List.Pairwise s (l.map f)↔List.Pairwise r l := by
  constructor
  · intro hp
    apply (sortPairIndexPA shift unshift zero r l).mpr
    intro i j hij
    have hi:i.val<(l.map f).length:=(rotMapLen f l).symm ▸ i.isLt
    have hj:j.val<(l.map f).length:=(rotMapLen f l).symm ▸ j.isLt
    have hp':=(sortPairIndexPA shift unshift zero s (l.map f)).mp hp ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij
    have ei:=sortMapGetCF f l i.val i.isLt hi
    have ej:=sortMapGetCF f l j.val j.isLt hj
    exact (h (l.get i) (l.get j)).mp (ei ▸ ej ▸ hp')
  · intro hp
    apply (sortPairIndexPA shift unshift zero s (l.map f)).mpr
    intro i j hij
    have hi:i.val<l.length:=(rotMapLen f l) ▸ i.isLt
    have hj:j.val<l.length:=(rotMapLen f l) ▸ j.isLt
    have hp':=(sortPairIndexPA shift unshift zero r l).mp hp ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij
    have ei:=sortMapGetCF f l i.val hi i.isLt
    have ej:=sortMapGetCF f l j.val hj j.isLt
    exact ei.symm ▸ ej.symm ▸ (h (l.get ⟨i.val,hi⟩) (l.get ⟨j.val,hj⟩)).mpr hp'
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u
theorem sortLEChainPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List α) :
    sortLECF l↔List.IsChain (·≤·) l :=
  (sortLEPairPA shift unshift zero strict l).trans (sortPairChainPA (·≤·) (fun _ _ _ h1 h2=>le_trans h1 h2) l)
theorem sortLEReversePA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (rev:SortReverseOrder) (l:List α) :
    sortLECF l.reverse↔sortGECF l :=
  (sortLEPairPA shift unshift zero strict l.reverse).trans ((sortReversePairPA shift unshift zero comp rev (·≤·) l).trans (sortGEPairPA shift unshift zero strict l).symm)
theorem sortLEMapIdPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List α) :
    sortLECF (l.map (fun x:α=>x))↔sortLECF l :=
  (sortLEPairPA shift unshift zero strict _).trans ((sortPairMapPA shift unshift zero (·≤·) (·≤·) (fun x:α=>x) l (fun _ _=>Iff.rfl)).trans (sortLEPairPA shift unshift zero strict l).symm)
theorem sortGEChainPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List α) :
    sortGECF l↔List.IsChain (·≥·) l :=
  (sortGEPairPA shift unshift zero strict l).trans (sortPairChainPA (·≥·) (fun _ _ _ h1 h2=>le_trans h2 h1) l)
theorem sortGEReversePA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (comp:VecComplement) (rev:SortReverseOrder) (l:List α) :
    sortGECF l.reverse↔sortLECF l :=
  (sortGEPairPA shift unshift zero strict l.reverse).trans ((sortReversePairPA shift unshift zero comp rev (·≥·) l).trans (sortLEPairPA shift unshift zero strict l).symm)
theorem sortGEMapIdPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List α) :
    sortGECF (l.map (fun x:α=>x))↔sortGECF l :=
  (sortGEPairPA shift unshift zero strict _).trans ((sortPairMapPA shift unshift zero (·≥·) (·≥·) (fun x:α=>x) l (fun _ _=>Iff.rfl)).trans (sortGEPairPA shift unshift zero strict l).symm)
theorem sortLTChainPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    sortLTCF l↔List.IsChain (·<·) l :=
  (sortLTPairPA shift unshift zero l).trans (sortPairChainPA (·<·) (fun _ _ _ h1 h2=>lt_trans h1 h2) l)
theorem sortLTReversePA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (rev:SortReverseOrder) (l:List α) :
    sortLTCF l.reverse↔sortGTCF l :=
  (sortLTPairPA shift unshift zero l.reverse).trans ((sortReversePairPA shift unshift zero comp rev (·<·) l).trans (sortGTPairPA shift unshift zero l).symm)
theorem sortLTMapIdPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    sortLTCF (l.map (fun x:α=>x))↔sortLTCF l :=
  (sortLTPairPA shift unshift zero _).trans ((sortPairMapPA shift unshift zero (·<·) (·<·) (fun x:α=>x) l (fun _ _=>Iff.rfl)).trans (sortLTPairPA shift unshift zero l).symm)
theorem sortGTChainPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    sortGTCF l↔List.IsChain (·>·) l :=
  (sortGTPairPA shift unshift zero l).trans (sortPairChainPA (·>·) (fun _ _ _ h1 h2=>lt_trans h2 h1) l)
theorem sortGTReversePA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (comp:VecComplement) (rev:SortReverseOrder) (l:List α) :
    sortGTCF l.reverse↔sortLTCF l :=
  (sortGTPairPA shift unshift zero l.reverse).trans ((sortReversePairPA shift unshift zero comp rev (·>·) l).trans (sortLTPairPA shift unshift zero l).symm)
theorem sortGTMapIdPA {α:Type u} [Preorder α] (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    sortGTCF (l.map (fun x:α=>x))↔sortGTCF l :=
  (sortGTPairPA shift unshift zero _).trans ((sortPairMapPA shift unshift zero (·>·) (·>·) (fun x:α=>x) l (fun _ _=>Iff.rfl)).trans (sortGTPairPA shift unshift zero l).symm)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u
theorem sortOfFnLengthPA {α:Type u} (len:VecLenUnique) (n:Nat) (f:Fin n → α) : (List.ofFn f).length=n :=
  (congrArg List.length (vecOfFnList n f)).symm.trans (vecLenValue len (vecOfFn f))
theorem sortOfFnGetPA {α:Type u} (unshift:VecUnshift) (n:Nat) (f:Fin n → α) (i:Nat) (h1:i<(List.ofFn f).length) (h2:i<n) :
    (List.ofFn f).get ⟨i,h1⟩=f ⟨i,h2⟩ :=
  Option.some.inj ((rotGetSome _ i h1).symm.trans (vecListOfFnGet unshift n f i h2))
theorem sortOfFnIndexPA {α:Type u} (len:VecLenUnique) (unshift:VecUnshift) (n:Nat) (f:Fin n → α) (q:Nat → Nat → Prop) (r:α → α → Prop) :
    (∀ i j:Fin (List.ofFn f).length,q i.val j.val → r ((List.ofFn f).get i) ((List.ofFn f).get j))↔
      (∀ i j:Fin n,q i.val j.val → r (f i) (f j)) := by
  have hlen:=sortOfFnLengthPA len n f
  constructor
  · intro h i j hij
    have hi:i.val<(List.ofFn f).length:=Eq.mp (congrArg (fun z=>i.val<z) hlen.symm) i.isLt
    have hj:j.val<(List.ofFn f).length:=Eq.mp (congrArg (fun z=>j.val<z) hlen.symm) j.isLt
    have h':=h ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij
    have ei:=sortOfFnGetPA unshift n f i.val hi i.isLt
    have ej:=sortOfFnGetPA unshift n f j.val hj j.isLt
    exact ei ▸ ej ▸ h'
  · intro h i j hij
    have hi:i.val<n:=Eq.mp (congrArg (fun z=>i.val<z) hlen) i.isLt
    have hj:j.val<n:=Eq.mp (congrArg (fun z=>j.val<z) hlen) j.isLt
    have h':=h ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij
    have ei:=sortOfFnGetPA unshift n f i.val i.isLt hi
    have ej:=sortOfFnGetPA unshift n f j.val j.isLt hj
    exact ei.symm ▸ ej.symm ▸ h'
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem scopeExact_LE_chain_iff : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLECF l↔List.IsChain (·≤·) l := by
  intro α l inst
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact sortLEChainPA shift unshift zero strict l

theorem scopeExact_LE_chain : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLECF l → List.IsChain (·≤·) l := by
  intro α l inst h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact (sortLEChainPA shift unshift zero strict l).mp h

theorem scopeExact_LE_of_chain : ∀ {α:Type u} {l:List α} [Preorder α],List.IsChain (·≤·) l → Peanlib.ScopeListSum.sortLECF l := by
  intro α l inst h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact (sortLEChainPA shift unshift zero strict l).mpr h

theorem scopeExact_LE_reverse_iff : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLECF l.reverse↔Peanlib.ScopeListSum.sortGECF l := by
  intro α l inst
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  have comp : VecComplement := by
    intro n i j e bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro comp _
    exact comp n i j e bad
  have rev : SortReverseOrder := by
    intro n i j x y hx hy hlt bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rev
    exact rev n i j x y hx hy hlt bad
  exact sortLEReversePA shift unshift zero strict comp rev l

theorem scopeExact_LE_of_reverse : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLECF l.reverse → Peanlib.ScopeListSum.sortGECF l := by
  intro α l inst h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  have comp : VecComplement := by
    intro n i j e bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro comp _
    exact comp n i j e bad
  have rev : SortReverseOrder := by
    intro n i j x y hx hy hlt bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rev
    exact rev n i j x y hx hy hlt bad
  exact (sortLEReversePA shift unshift zero strict comp rev l).mp h

theorem scopeExact_GE_reverse : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGECF l → Peanlib.ScopeListSum.sortLECF l.reverse := by
  intro α l inst h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  have comp : VecComplement := by
    intro n i j e bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro comp _
    exact comp n i j e bad
  have rev : SortReverseOrder := by
    intro n i j x y hx hy hlt bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rev
    exact rev n i j x y hx hy hlt bad
  exact (sortLEReversePA shift unshift zero strict comp rev l).mpr h

theorem scopeExact_LE_ofDual_iff : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortLECF (l.map (fun x:α=>x))↔Peanlib.ScopeListSum.sortLECF l := by
  intro α inst l
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact sortLEMapIdPA shift unshift zero strict l

theorem scopeExact_LE_ofDual : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortLECF (l.map (fun x:α=>x)) → Peanlib.ScopeListSum.sortLECF l := by
  intro α inst l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact (sortLEMapIdPA shift unshift zero strict l).mp h

theorem scopeExact_GE_from_ofDual : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortLECF l → Peanlib.ScopeListSum.sortLECF (l.map (fun x:α=>x)) := by
  intro α inst l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact (sortLEMapIdPA shift unshift zero strict l).mpr h

theorem scopeExact_LE_toDual_iff : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortGECF (l.map (fun x:α=>x))↔Peanlib.ScopeListSum.sortGECF l := by
  intro α inst l
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact sortGEMapIdPA shift unshift zero strict l

theorem scopeExact_LE_toDual : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortGECF (l.map (fun x:α=>x)) → Peanlib.ScopeListSum.sortGECF l := by
  intro α inst l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact (sortGEMapIdPA shift unshift zero strict l).mp h

theorem scopeExact_GE_from_toDual : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortGECF l → Peanlib.ScopeListSum.sortGECF (l.map (fun x:α=>x)) := by
  intro α inst l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact (sortGEMapIdPA shift unshift zero strict l).mpr h

theorem scopeExact_LE_ofFn_iff : ∀ {α:Type u} [Preorder α] {n:Nat} {f:Fin n → α},Peanlib.ScopeListSum.sortLECF (List.ofFn f)↔(∀ i j:Fin n,i.val≤j.val → f i≤f j) := by
  intro α inst n f
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
  exact sortOfFnIndexPA len unshift n f (·≤·) (·≤·)

theorem scopeExact_LE_ofFn_mono : ∀ {α:Type u} [Preorder α] {n:Nat} {f:Fin n → α},Peanlib.ScopeListSum.sortLECF (List.ofFn f) → (∀ i j:Fin n,i.val≤j.val → f i≤f j) := by
  intro α inst n f h
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
  exact (sortOfFnIndexPA len unshift n f (·≤·) (·≤·)).mp h

theorem scopeExact_GE_chain_iff : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGECF l↔List.IsChain (·≥·) l := by
  intro α l inst
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact sortGEChainPA shift unshift zero strict l

theorem scopeExact_GE_chain : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGECF l → List.IsChain (·≥·) l := by
  intro α l inst h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact (sortGEChainPA shift unshift zero strict l).mp h

theorem scopeExact_GE_of_chain : ∀ {α:Type u} {l:List α} [Preorder α],List.IsChain (·≥·) l → Peanlib.ScopeListSum.sortGECF l := by
  intro α l inst h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact (sortGEChainPA shift unshift zero strict l).mpr h

theorem scopeExact_GE_reverse_iff : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGECF l.reverse↔Peanlib.ScopeListSum.sortLECF l := by
  intro α l inst
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  have comp : VecComplement := by
    intro n i j e bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro comp _
    exact comp n i j e bad
  have rev : SortReverseOrder := by
    intro n i j x y hx hy hlt bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rev
    exact rev n i j x y hx hy hlt bad
  exact sortGEReversePA shift unshift zero strict comp rev l

theorem scopeExact_GE_of_reverse : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGECF l.reverse → Peanlib.ScopeListSum.sortLECF l := by
  intro α l inst h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  have comp : VecComplement := by
    intro n i j e bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro comp _
    exact comp n i j e bad
  have rev : SortReverseOrder := by
    intro n i j x y hx hy hlt bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rev
    exact rev n i j x y hx hy hlt bad
  exact (sortGEReversePA shift unshift zero strict comp rev l).mp h

theorem scopeExact_LE_reverse : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLECF l → Peanlib.ScopeListSum.sortGECF l.reverse := by
  intro α l inst h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  have comp : VecComplement := by
    intro n i j e bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro comp _
    exact comp n i j e bad
  have rev : SortReverseOrder := by
    intro n i j x y hx hy hlt bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rev
    exact rev n i j x y hx hy hlt bad
  exact (sortGEReversePA shift unshift zero strict comp rev l).mpr h

theorem scopeExact_GE_ofDual_iff : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortGECF (l.map (fun x:α=>x))↔Peanlib.ScopeListSum.sortGECF l := by
  intro α inst l
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact sortGEMapIdPA shift unshift zero strict l

theorem scopeExact_GE_ofDual : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortGECF (l.map (fun x:α=>x)) → Peanlib.ScopeListSum.sortGECF l := by
  intro α inst l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact (sortGEMapIdPA shift unshift zero strict l).mp h

theorem scopeExact_LE_from_ofDual : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortGECF l → Peanlib.ScopeListSum.sortGECF (l.map (fun x:α=>x)) := by
  intro α inst l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact (sortGEMapIdPA shift unshift zero strict l).mpr h

theorem scopeExact_GE_toDual_iff : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortLECF (l.map (fun x:α=>x))↔Peanlib.ScopeListSum.sortLECF l := by
  intro α inst l
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact sortLEMapIdPA shift unshift zero strict l

theorem scopeExact_GE_toDual : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortLECF (l.map (fun x:α=>x)) → Peanlib.ScopeListSum.sortLECF l := by
  intro α inst l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact (sortLEMapIdPA shift unshift zero strict l).mp h

theorem scopeExact_LE_from_toDual : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortLECF l → Peanlib.ScopeListSum.sortLECF (l.map (fun x:α=>x)) := by
  intro α inst l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have strict : SortStrict := by
    intro i j h neq bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro strict _
    exact strict i j h neq bad
  exact (sortLEMapIdPA shift unshift zero strict l).mpr h

theorem scopeExact_GE_ofFn_iff : ∀ {α:Type u} [Preorder α] {n:Nat} {f:Fin n → α},Peanlib.ScopeListSum.sortGECF (List.ofFn f)↔(∀ i j:Fin n,i.val≤j.val → f i≥f j) := by
  intro α inst n f
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
  exact sortOfFnIndexPA len unshift n f (·≤·) (·≥·)

theorem scopeExact_GE_ofFn_mono : ∀ {α:Type u} [Preorder α] {n:Nat} {f:Fin n → α},Peanlib.ScopeListSum.sortGECF (List.ofFn f) → (∀ i j:Fin n,i.val≤j.val → f i≥f j) := by
  intro α inst n f h
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
  exact (sortOfFnIndexPA len unshift n f (·≤·) (·≥·)).mp h

theorem scopeExact_LT_chain_iff : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLTCF l↔List.IsChain (·<·) l := by
  intro α l inst
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact sortLTChainPA shift unshift zero l

theorem scopeExact_LT_chain : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLTCF l → List.IsChain (·<·) l := by
  intro α l inst h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact (sortLTChainPA shift unshift zero l).mp h

theorem scopeExact_LT_of_chain : ∀ {α:Type u} {l:List α} [Preorder α],List.IsChain (·<·) l → Peanlib.ScopeListSum.sortLTCF l := by
  intro α l inst h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact (sortLTChainPA shift unshift zero l).mpr h

theorem scopeExact_LT_reverse_iff : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLTCF l.reverse↔Peanlib.ScopeListSum.sortGTCF l := by
  intro α l inst
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have comp : VecComplement := by
    intro n i j e bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro comp _
    exact comp n i j e bad
  have rev : SortReverseOrder := by
    intro n i j x y hx hy hlt bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rev
    exact rev n i j x y hx hy hlt bad
  exact sortLTReversePA shift unshift zero comp rev l

theorem scopeExact_LT_of_reverse : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLTCF l.reverse → Peanlib.ScopeListSum.sortGTCF l := by
  intro α l inst h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have comp : VecComplement := by
    intro n i j e bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro comp _
    exact comp n i j e bad
  have rev : SortReverseOrder := by
    intro n i j x y hx hy hlt bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rev
    exact rev n i j x y hx hy hlt bad
  exact (sortLTReversePA shift unshift zero comp rev l).mp h

theorem scopeExact_GT_reverse : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGTCF l → Peanlib.ScopeListSum.sortLTCF l.reverse := by
  intro α l inst h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have comp : VecComplement := by
    intro n i j e bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro comp _
    exact comp n i j e bad
  have rev : SortReverseOrder := by
    intro n i j x y hx hy hlt bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rev
    exact rev n i j x y hx hy hlt bad
  exact (sortLTReversePA shift unshift zero comp rev l).mpr h

theorem scopeExact_LT_ofDual_iff : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortLTCF (l.map (fun x:α=>x))↔Peanlib.ScopeListSum.sortLTCF l := by
  intro α inst l
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact sortLTMapIdPA shift unshift zero l

theorem scopeExact_LT_ofDual : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortLTCF (l.map (fun x:α=>x)) → Peanlib.ScopeListSum.sortLTCF l := by
  intro α inst l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact (sortLTMapIdPA shift unshift zero l).mp h

theorem scopeExact_GT_from_ofDual : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortLTCF l → Peanlib.ScopeListSum.sortLTCF (l.map (fun x:α=>x)) := by
  intro α inst l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact (sortLTMapIdPA shift unshift zero l).mpr h

theorem scopeExact_LT_toDual_iff : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortGTCF (l.map (fun x:α=>x))↔Peanlib.ScopeListSum.sortGTCF l := by
  intro α inst l
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact sortGTMapIdPA shift unshift zero l

theorem scopeExact_LT_toDual : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortGTCF (l.map (fun x:α=>x)) → Peanlib.ScopeListSum.sortGTCF l := by
  intro α inst l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact (sortGTMapIdPA shift unshift zero l).mp h

theorem scopeExact_GT_from_toDual : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortGTCF l → Peanlib.ScopeListSum.sortGTCF (l.map (fun x:α=>x)) := by
  intro α inst l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact (sortGTMapIdPA shift unshift zero l).mpr h

theorem scopeExact_LT_ofFn_iff : ∀ {α:Type u} [Preorder α] {n:Nat} {f:Fin n → α},Peanlib.ScopeListSum.sortLTCF (List.ofFn f)↔(∀ i j:Fin n,i.val<j.val → f i<f j) := by
  intro α inst n f
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
  exact sortOfFnIndexPA len unshift n f (·<·) (·<·)

theorem scopeExact_LT_ofFn_mono : ∀ {α:Type u} [Preorder α] {n:Nat} {f:Fin n → α},Peanlib.ScopeListSum.sortLTCF (List.ofFn f) → (∀ i j:Fin n,i.val<j.val → f i<f j) := by
  intro α inst n f h
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
  exact (sortOfFnIndexPA len unshift n f (·<·) (·<·)).mp h

theorem scopeExact_GT_chain_iff : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGTCF l↔List.IsChain (·>·) l := by
  intro α l inst
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact sortGTChainPA shift unshift zero l

theorem scopeExact_GT_chain : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGTCF l → List.IsChain (·>·) l := by
  intro α l inst h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact (sortGTChainPA shift unshift zero l).mp h

theorem scopeExact_GT_of_chain : ∀ {α:Type u} {l:List α} [Preorder α],List.IsChain (·>·) l → Peanlib.ScopeListSum.sortGTCF l := by
  intro α l inst h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact (sortGTChainPA shift unshift zero l).mpr h

theorem scopeExact_GT_reverse_iff : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGTCF l.reverse↔Peanlib.ScopeListSum.sortLTCF l := by
  intro α l inst
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have comp : VecComplement := by
    intro n i j e bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro comp _
    exact comp n i j e bad
  have rev : SortReverseOrder := by
    intro n i j x y hx hy hlt bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rev
    exact rev n i j x y hx hy hlt bad
  exact sortGTReversePA shift unshift zero comp rev l

theorem scopeExact_GT_of_reverse : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortGTCF l.reverse → Peanlib.ScopeListSum.sortLTCF l := by
  intro α l inst h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have comp : VecComplement := by
    intro n i j e bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro comp _
    exact comp n i j e bad
  have rev : SortReverseOrder := by
    intro n i j x y hx hy hlt bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rev
    exact rev n i j x y hx hy hlt bad
  exact (sortGTReversePA shift unshift zero comp rev l).mp h

theorem scopeExact_LT_reverse : ∀ {α:Type u} {l:List α} [Preorder α],Peanlib.ScopeListSum.sortLTCF l → Peanlib.ScopeListSum.sortGTCF l.reverse := by
  intro α l inst h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  have comp : VecComplement := by
    intro n i j e bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro comp _
    exact comp n i j e bad
  have rev : SortReverseOrder := by
    intro n i j x y hx hy hlt bad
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rev
    exact rev n i j x y hx hy hlt bad
  exact (sortGTReversePA shift unshift zero comp rev l).mpr h

theorem scopeExact_GT_ofDual_iff : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortGTCF (l.map (fun x:α=>x))↔Peanlib.ScopeListSum.sortGTCF l := by
  intro α inst l
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact sortGTMapIdPA shift unshift zero l

theorem scopeExact_GT_ofDual : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortGTCF (l.map (fun x:α=>x)) → Peanlib.ScopeListSum.sortGTCF l := by
  intro α inst l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact (sortGTMapIdPA shift unshift zero l).mp h

theorem scopeExact_LT_from_ofDual : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortGTCF l → Peanlib.ScopeListSum.sortGTCF (l.map (fun x:α=>x)) := by
  intro α inst l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact (sortGTMapIdPA shift unshift zero l).mpr h

theorem scopeExact_GT_toDual_iff : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortGTCF (l.map (fun x:α=>x))↔Peanlib.ScopeListSum.sortGTCF l := by
  intro α inst l
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact sortGTMapIdPA shift unshift zero l

theorem scopeExact_GT_toDual : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortGTCF (l.map (fun x:α=>x)) → Peanlib.ScopeListSum.sortGTCF l := by
  intro α inst l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact (sortGTMapIdPA shift unshift zero l).mp h

theorem scopeExact_LT_from_toDual : ∀ {α:Type u} [Preorder α] {l:List α},Peanlib.ScopeListSum.sortGTCF l → Peanlib.ScopeListSum.sortGTCF (l.map (fun x:α=>x)) := by
  intro α inst l h
  have shift : VecShift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro shift _
    exact shift n i h bad
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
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
    intro zero _
    exact zero n bad
  exact (sortGTMapIdPA shift unshift zero l).mpr h

theorem scopeExact_GT_ofFn_iff : ∀ {α:Type u} [Preorder α] {n:Nat} {f:Fin n → α},Peanlib.ScopeListSum.sortGTCF (List.ofFn f)↔(∀ i j:Fin n,i.val<j.val → f i>f j) := by
  intro α inst n f
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
  exact sortOfFnIndexPA len unshift n f (·<·) (·>·)

theorem scopeExact_GT_ofFn_mono : ∀ {α:Type u} [Preorder α] {n:Nat} {f:Fin n → α},Peanlib.ScopeListSum.sortGTCF (List.ofFn f) → (∀ i j:Fin n,i.val<j.val → f i>f j) := by
  intro α inst n f h
  have len : VecLenUnique := by
    intro n m h1 h2
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro len _
    exact bad (len n m h1 h2)
  have unshift : VecUnshift := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro unshift _
    exact unshift n i h bad
  exact (sortOfFnIndexPA len unshift n f (·<·) (·>·)).mp h

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_LE_chain_iff
#print axioms Peanlib.ScopeListSum.scopeExact_LE_chain
#print axioms Peanlib.ScopeListSum.scopeExact_LE_of_chain
#print axioms Peanlib.ScopeListSum.scopeExact_LE_reverse_iff
#print axioms Peanlib.ScopeListSum.scopeExact_LE_of_reverse
#print axioms Peanlib.ScopeListSum.scopeExact_GE_reverse
#print axioms Peanlib.ScopeListSum.scopeExact_LE_ofDual_iff
#print axioms Peanlib.ScopeListSum.scopeExact_LE_ofDual
#print axioms Peanlib.ScopeListSum.scopeExact_GE_from_ofDual
#print axioms Peanlib.ScopeListSum.scopeExact_LE_toDual_iff
#print axioms Peanlib.ScopeListSum.scopeExact_LE_toDual
#print axioms Peanlib.ScopeListSum.scopeExact_GE_from_toDual
#print axioms Peanlib.ScopeListSum.scopeExact_LE_ofFn_iff
#print axioms Peanlib.ScopeListSum.scopeExact_LE_ofFn_mono
#print axioms Peanlib.ScopeListSum.scopeExact_GE_chain_iff
#print axioms Peanlib.ScopeListSum.scopeExact_GE_chain
#print axioms Peanlib.ScopeListSum.scopeExact_GE_of_chain
#print axioms Peanlib.ScopeListSum.scopeExact_GE_reverse_iff
#print axioms Peanlib.ScopeListSum.scopeExact_GE_of_reverse
#print axioms Peanlib.ScopeListSum.scopeExact_LE_reverse
#print axioms Peanlib.ScopeListSum.scopeExact_GE_ofDual_iff
#print axioms Peanlib.ScopeListSum.scopeExact_GE_ofDual
#print axioms Peanlib.ScopeListSum.scopeExact_LE_from_ofDual
#print axioms Peanlib.ScopeListSum.scopeExact_GE_toDual_iff
#print axioms Peanlib.ScopeListSum.scopeExact_GE_toDual
#print axioms Peanlib.ScopeListSum.scopeExact_LE_from_toDual
#print axioms Peanlib.ScopeListSum.scopeExact_GE_ofFn_iff
#print axioms Peanlib.ScopeListSum.scopeExact_GE_ofFn_mono
#print axioms Peanlib.ScopeListSum.scopeExact_LT_chain_iff
#print axioms Peanlib.ScopeListSum.scopeExact_LT_chain
#print axioms Peanlib.ScopeListSum.scopeExact_LT_of_chain
#print axioms Peanlib.ScopeListSum.scopeExact_LT_reverse_iff
#print axioms Peanlib.ScopeListSum.scopeExact_LT_of_reverse
#print axioms Peanlib.ScopeListSum.scopeExact_GT_reverse
#print axioms Peanlib.ScopeListSum.scopeExact_LT_ofDual_iff
#print axioms Peanlib.ScopeListSum.scopeExact_LT_ofDual
#print axioms Peanlib.ScopeListSum.scopeExact_GT_from_ofDual
#print axioms Peanlib.ScopeListSum.scopeExact_LT_toDual_iff
#print axioms Peanlib.ScopeListSum.scopeExact_LT_toDual
#print axioms Peanlib.ScopeListSum.scopeExact_GT_from_toDual
#print axioms Peanlib.ScopeListSum.scopeExact_LT_ofFn_iff
#print axioms Peanlib.ScopeListSum.scopeExact_LT_ofFn_mono
#print axioms Peanlib.ScopeListSum.scopeExact_GT_chain_iff
#print axioms Peanlib.ScopeListSum.scopeExact_GT_chain
#print axioms Peanlib.ScopeListSum.scopeExact_GT_of_chain
#print axioms Peanlib.ScopeListSum.scopeExact_GT_reverse_iff
#print axioms Peanlib.ScopeListSum.scopeExact_GT_of_reverse
#print axioms Peanlib.ScopeListSum.scopeExact_LT_reverse
#print axioms Peanlib.ScopeListSum.scopeExact_GT_ofDual_iff
#print axioms Peanlib.ScopeListSum.scopeExact_GT_ofDual
#print axioms Peanlib.ScopeListSum.scopeExact_LT_from_ofDual
#print axioms Peanlib.ScopeListSum.scopeExact_GT_toDual_iff
#print axioms Peanlib.ScopeListSum.scopeExact_GT_toDual
#print axioms Peanlib.ScopeListSum.scopeExact_LT_from_toDual
#print axioms Peanlib.ScopeListSum.scopeExact_GT_ofFn_iff
#print axioms Peanlib.ScopeListSum.scopeExact_GT_ofFn_mono

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedLE_iff_isChain
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_chain_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_LE_chain_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLE.isChain
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_chain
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
#print axioms Peanlib.ScopeListSum.scopeExact_LE_chain

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.IsChain.sortedLE
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_of_chain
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
#print axioms Peanlib.ScopeListSum.scopeExact_LE_of_chain

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedLE_reverse
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_reverse_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_LE_reverse_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLE.of_reverse
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_of_reverse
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
#print axioms Peanlib.ScopeListSum.scopeExact_LE_of_reverse

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGE.reverse
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_reverse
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
#print axioms Peanlib.ScopeListSum.scopeExact_GE_reverse

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedLE_map_ofDual
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_ofDual_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_LE_ofDual_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLE.map_ofDual
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_ofDual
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
#print axioms Peanlib.ScopeListSum.scopeExact_LE_ofDual

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGE.of_map_ofDual
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_from_ofDual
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
#print axioms Peanlib.ScopeListSum.scopeExact_GE_from_ofDual

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedLE_map_toDual
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_toDual_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_LE_toDual_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLE.map_toDual
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_toDual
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
#print axioms Peanlib.ScopeListSum.scopeExact_LE_toDual

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGE.of_map_toDual
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_from_toDual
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
#print axioms Peanlib.ScopeListSum.scopeExact_GE_from_toDual

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedLE_ofFn_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_ofFn_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_LE_ofFn_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLE.monotone
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_ofFn_mono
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
#print axioms Peanlib.ScopeListSum.scopeExact_LE_ofFn_mono

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedGE_iff_isChain
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_chain_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_GE_chain_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGE.isChain
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_chain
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
#print axioms Peanlib.ScopeListSum.scopeExact_GE_chain

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.IsChain.sortedGE
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_of_chain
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
#print axioms Peanlib.ScopeListSum.scopeExact_GE_of_chain

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedGE_reverse
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_reverse_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_GE_reverse_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGE.of_reverse
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_of_reverse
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
#print axioms Peanlib.ScopeListSum.scopeExact_GE_of_reverse

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLE.reverse
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_reverse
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
#print axioms Peanlib.ScopeListSum.scopeExact_LE_reverse

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedGE_map_ofDual
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_ofDual_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_GE_ofDual_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGE.map_ofDual
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_ofDual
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
#print axioms Peanlib.ScopeListSum.scopeExact_GE_ofDual

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLE.of_map_ofDual
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_from_ofDual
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
#print axioms Peanlib.ScopeListSum.scopeExact_LE_from_ofDual

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedGE_map_toDual
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_toDual_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_GE_toDual_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGE.map_toDual
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_toDual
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
#print axioms Peanlib.ScopeListSum.scopeExact_GE_toDual

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLE.of_map_toDual
  let proof := `Peanlib.ScopeListSum.scopeExact_LE_from_toDual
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
#print axioms Peanlib.ScopeListSum.scopeExact_LE_from_toDual

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedGE_ofFn_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_ofFn_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_GE_ofFn_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGE.antitone
  let proof := `Peanlib.ScopeListSum.scopeExact_GE_ofFn_mono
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
#print axioms Peanlib.ScopeListSum.scopeExact_GE_ofFn_mono

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedLT_iff_isChain
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_chain_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_LT_chain_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLT.isChain
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_chain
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
#print axioms Peanlib.ScopeListSum.scopeExact_LT_chain

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.IsChain.sortedLT
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_of_chain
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
#print axioms Peanlib.ScopeListSum.scopeExact_LT_of_chain

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedLT_reverse
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_reverse_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_LT_reverse_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLT.of_reverse
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_of_reverse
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
#print axioms Peanlib.ScopeListSum.scopeExact_LT_of_reverse

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGT.reverse
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_reverse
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
#print axioms Peanlib.ScopeListSum.scopeExact_GT_reverse

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedLT_map_ofDual
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_ofDual_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_LT_ofDual_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLT.map_ofDual
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_ofDual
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
#print axioms Peanlib.ScopeListSum.scopeExact_LT_ofDual

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGT.of_map_ofDual
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_from_ofDual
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
#print axioms Peanlib.ScopeListSum.scopeExact_GT_from_ofDual

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedLT_map_toDual
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_toDual_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_LT_toDual_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLT.map_toDual
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_toDual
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
#print axioms Peanlib.ScopeListSum.scopeExact_LT_toDual

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGT.of_map_toDual
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_from_toDual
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
#print axioms Peanlib.ScopeListSum.scopeExact_GT_from_toDual

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedLT_ofFn_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_ofFn_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_LT_ofFn_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLT.strictMono
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_ofFn_mono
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
#print axioms Peanlib.ScopeListSum.scopeExact_LT_ofFn_mono

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedGT_iff_isChain
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_chain_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_GT_chain_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGT.isChain
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_chain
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
#print axioms Peanlib.ScopeListSum.scopeExact_GT_chain

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.IsChain.sortedGT
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_of_chain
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
#print axioms Peanlib.ScopeListSum.scopeExact_GT_of_chain

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedGT_reverse
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_reverse_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_GT_reverse_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGT.of_reverse
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_of_reverse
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
#print axioms Peanlib.ScopeListSum.scopeExact_GT_of_reverse

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLT.reverse
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_reverse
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
#print axioms Peanlib.ScopeListSum.scopeExact_LT_reverse

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedGT_map_ofDual
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_ofDual_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_GT_ofDual_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGT.map_ofDual
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_ofDual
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
#print axioms Peanlib.ScopeListSum.scopeExact_GT_ofDual

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLT.of_map_ofDual
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_from_ofDual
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
#print axioms Peanlib.ScopeListSum.scopeExact_LT_from_ofDual

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedGT_map_toDual
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_toDual_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_GT_toDual_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGT.map_toDual
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_toDual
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
#print axioms Peanlib.ScopeListSum.scopeExact_GT_toDual

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedLT.of_map_toDual
  let proof := `Peanlib.ScopeListSum.scopeExact_LT_from_toDual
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
#print axioms Peanlib.ScopeListSum.scopeExact_LT_from_toDual

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.sortedGT_ofFn_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_ofFn_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_GT_ofFn_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.SortedGT.strictAnti
  let proof := `Peanlib.ScopeListSum.scopeExact_GT_ofFn_mono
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
#print axioms Peanlib.ScopeListSum.scopeExact_GT_ofFn_mono
