import Lean.Util.CollectAxioms
import Mathlib.Data.Vector.MapLemmas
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
abbrev RotReverseIndex := ∀ m n r d i j li lj x,RGraphPA n m r→r+d=m→i+li+1=m→j+lj+1=m→RGraphPA (i+d) m j→RGraphPA (li+n) m x→x=lj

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
universe u v w

def vecOfFn {α:Type u} : ∀ {n:Nat}, (Fin n→α)→Vect α n
  | 0,_=>List.Vector.nil
  | n+1,f=>List.Vector.cons (f (vecZeroIdx n)) (vecOfFn (fun i=>f i.succ))

theorem vecFoldLoopSucc {α:Type u} {n:Nat} (f:Fin (n+1)→α→α) (i:Nat) (hi:i+1≤n+1) (x:α) :
    Fin.foldr.loop (n+1) f (i+1) hi x=f (vecZeroIdx n) (Fin.foldr.loop n (fun j=>f j.succ) i (Nat.le_of_succ_le_succ hi) x) := by
  induction i generalizing x with
  | zero=>rfl
  | succ i ih=>
    exact ih (Nat.le_of_lt hi) (f ⟨i+1,hi⟩ x)

theorem vecOfFnList {α:Type u} (n:Nat) (f:Fin n→α) : (vecOfFn f).toList=List.ofFn f := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have h:List.ofFn f=f (vecZeroIdx n)::List.ofFn (fun i:Fin n=>f i.succ) :=
      vecFoldLoopSucc (fun i x=>f i::x) n (Nat.le_refl _) []
    change (List.Vector.cons (f (vecZeroIdx n)) (vecOfFn (fun i:Fin n=>f i.succ))).val=List.ofFn f
    rw [vecConsValue,h]
    exact congrArg (List.cons (f (vecZeroIdx n))) (ih (fun i=>f i.succ))

theorem vecOfFnGetValue {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n→α) (i:Fin n) : (vecOfFn f).get i=f i := by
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

theorem vecOfFnTail {α:Type u} {n:Nat} (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:Fin (n+1)→α) :
    (vecOfFn f).tail=vecOfFn (fun i:Fin n=>f i.succ) := by
  apply vecExt outside
  intro i
  exact (vecTailGetValue shift (vecOfFn f) i).trans ((vecOfFnGetValue shift unshift zero (n+1) f i.succ).trans (vecOfFnGetValue shift unshift zero n (fun i=>f i.succ) i).symm)

theorem vecOfFnHead {α:Type u} {n:Nat} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:Fin (n+1)→α) :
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

theorem vecMapTwoNil {α:Type u} {β:Type v} {γ:Type w} (outside:VecOutside) (f:α→β→γ) : vecMapTwo f List.Vector.nil List.Vector.nil=List.Vector.nil :=
  vecExt outside _ _ (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))

theorem vecMapTwoCons {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a:α) (v:Vect α n) (b:β) (r:Vect β n) (f:α→β→γ) :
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
theorem vecListOfFnGet {α:Type u} (unshift:VecUnshift) (n:Nat) (f:Fin n→α) (i:Nat) (hi:i<n) :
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

theorem vecOfFnListPA {α:Type u} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (f:Fin n→α) :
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

theorem vecMapNilValue {α:Type u} {β:Type v} (outside:VecOutside) (f:α→β) : vecMap f List.Vector.nil=List.Vector.nil :=
  vecExt outside _ _ (fun i=>False.elim (Nat.not_lt_zero _ i.isLt))

theorem vecMapConsValue {α:Type u} {β:Type v} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (a:α) (v:Vect α n) :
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
universe u v w z
theorem rotAccumLen {α:Type u} {β:Type v} {σ:Type w} (f:α→σ→σ×β) (l:List α) (s:σ) :
    (List.mapAccumr f l s).2.length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ ih
theorem rotAccumTwoLen {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} (f:α→β→σ→σ×γ) (x:List α) (y:List β) (s:σ) (h:x.length=y.length) :
    (List.mapAccumr₂ f x y s).2.length=x.length := by
  induction x generalizing y with
  | nil=>rfl
  | cons a l ih=>cases y with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons b r=>exact congrArg Nat.succ (ih r (Nat.succ.inj h))
def vecAccum {α:Type u} {β:Type v} {σ:Type w} {n:Nat} (f:α→σ→σ×β) (x:Vect α n) (s:σ) : σ×Vect β n :=
  let r:=List.mapAccumr f x.val s
  (r.1,⟨r.2,(rotAccumLen f x.val s).trans x.property⟩)
def vecAccumTwo {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (f:α→β→σ→σ×γ) (x:Vect α n) (y:Vect β n) (s:σ) : σ×Vect γ n :=
  let r:=List.mapAccumr₂ f x.val y.val s
  (r.1,⟨r.2,(rotAccumTwoLen f x.val y.val s (x.property.trans y.property.symm)).trans x.property⟩)
theorem vecAccumProdExt {α:Type u} {σ:Type v} {n:Nat} (outside:VecOutside) (r q:σ×Vect α n) (h:r.1=q.1) (e:r.2.toList=q.2.toList) : r=q := by
  cases r with
  | mk a x=>cases q with
    | mk b y=>change a=b at h;cases h;exact congrArg (Prod.mk a) (vecToListInjective outside x y e)
theorem vecAccumNilVal {α:Type u} {β:Type v} {σ:Type w} (outside:VecOutside) (f:α→σ→σ×β) (s:σ) :
    vecAccum f List.Vector.nil s=(s,List.Vector.nil) :=
  vecAccumProdExt outside _ _ rfl rfl
theorem vecAccumTwoNilVal {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} (outside:VecOutside) (f:α→β→σ→σ×γ) (s:σ) :
    vecAccumTwo f List.Vector.nil List.Vector.nil s=(s,List.Vector.nil) :=
  vecAccumProdExt outside _ _ rfl rfl
theorem vecAccumConsVal {α:Type u} {β:Type v} {σ:Type w} {n:Nat} (outside:VecOutside) (f:α→σ→σ×β) (x:α) (v:Vect α n) (s:σ) :
    vecAccum f (List.Vector.cons x v) s=let r:=vecAccum f v s;let q:=f x r.1;(q.1,List.Vector.cons q.2 r.2) :=
  vecAccumProdExt outside _ _ rfl rfl
theorem vecAccumTwoConsVal {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (outside:VecOutside) (f:α→β→σ→σ×γ) (x:α) (y:β) (v:Vect α n) (r:Vect β n) (s:σ) :
    vecAccumTwo f (List.Vector.cons x v) (List.Vector.cons y r) s=let q:=vecAccumTwo f v r s;let t:=f x y q.1;(t.1,List.Vector.cons t.2 q.2) :=
  vecAccumProdExt outside _ _ rfl rfl
def vecSnoc {α:Type u} {n:Nat} (xs:Vect α n) (x:α) : Vect α (n+1) := vecAppend xs (List.Vector.cons x List.Vector.nil)
theorem vecSnocConsVal {α:Type u} {n:Nat} (outside:VecOutside) (xs:Vect α n) (x y:α) :
    vecSnoc (List.Vector.cons x xs) y=List.Vector.cons x (vecSnoc xs y) :=
  vecToListInjective outside _ _ rfl
theorem vecSnocNilVal {α:Type u} (outside:VecOutside) (x:α) :
    vecSnoc List.Vector.nil x=List.Vector.cons x List.Vector.nil :=
  vecToListInjective outside _ _ rfl
theorem vecReverseConsVal {α:Type u} {n:Nat} (outside:VecOutside) (xs:Vect α n) (x:α) :
    vecReverse (List.Vector.cons x xs)=vecSnoc (vecReverse xs) x :=
  vecToListInjective outside _ _ (rotReverseCons x xs.val)
theorem vecReverseSnocVal {α:Type u} {n:Nat} (outside:VecOutside) (xs:Vect α n) (x:α) :
    vecReverse (vecSnoc xs x)=List.Vector.cons x (vecReverse xs) := by
  apply vecToListInjective outside
  change (xs.val++[x]).reverse=x::xs.val.reverse
  have e:(xs.val.reverse.reverse++[x]).reverse=x::xs.val.reverse := by
    rw [←rotReverseCons]
    exact rotRevInv (x::xs.val.reverse)
  rw [rotRevInv] at e
  exact e
theorem rotMapSnoc {α:Type u} {β:Type v} (f:α→β) (l:List α) (x:α) :
    (l++[x]).map f=l.map f++[f x] := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons (f a)) ih
theorem vecMapSnocVal {α:Type u} {β:Type v} {n:Nat} (outside:VecOutside) (xs:Vect α n) (x:α) (f:α→β) :
    vecMap f (vecSnoc xs x)=vecSnoc (vecMap f xs) (f x) :=
  vecToListInjective outside _ _ (rotMapSnoc f xs.val x)
theorem rotZipSnoc {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ) (l:List α) (r:List β) (x:α) (y:β) (h:l.length=r.length) :
    List.zipWith f (l++[x]) (r++[y])=List.zipWith f l r++[f x y] := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion h)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons b r=>exact congrArg (List.cons (f a b)) (ih r (Nat.succ.inj h))
theorem vecMapTwoSnocVal {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (x:α) (y:β) (f:α→β→γ) :
    vecMapTwo f (vecSnoc xs x) (vecSnoc ys y)=vecSnoc (vecMapTwo f xs ys) (f x y) :=
  vecToListInjective outside _ _ (rotZipSnoc f xs.val ys.val x y ((vecLenValue len xs).trans (vecLenValue len ys).symm))
theorem rotAccumSnoc {α:Type u} {β:Type v} {σ:Type w} (f:α→σ→σ×β) (l:List α) (x:α) (s:σ) :
    List.mapAccumr f (l++[x]) s=let q:=f x s;let r:=List.mapAccumr f l q.1;(r.1,r.2++[q.2]) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (let r:=List.mapAccumr f (l++[x]) s;let q:=f a r.1;(q.1,q.2::r.2))=_
    rw [ih]
    rfl
theorem rotAccumTwoSnoc {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} (f:α→β→σ→σ×γ) (l:List α) (r:List β) (x:α) (y:β) (s:σ) (h:l.length=r.length) :
    List.mapAccumr₂ f (l++[x]) (r++[y]) s=let q:=f x y s;let t:=List.mapAccumr₂ f l r q.1;(t.1,t.2++[q.2]) := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion h)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons b r=>
      change (let r:=List.mapAccumr₂ f (l++[x]) (r++[y]) s;let q:=f a b r.1;(q.1,q.2::r.2))=_
      rw [ih r (Nat.succ.inj h)]
      rfl
theorem vecAccumSnocVal {α:Type u} {β:Type v} {σ:Type w} {n:Nat} (outside:VecOutside) (xs:Vect α n) (x:α) (f:α→σ→σ×β) (s:σ) :
    vecAccum f (vecSnoc xs x) s=let q:=f x s;let r:=vecAccum f xs q.1;(r.1,vecSnoc r.2 q.2) := by
  have h:=rotAccumSnoc f xs.val x s
  have hf:=congrArg (fun (r:σ×List β)=>r.1) h
  have hs:=congrArg (fun (r:σ×List β)=>r.2) h
  exact vecAccumProdExt outside _ _ hf hs
theorem vecAccumTwoSnocVal {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (x:α) (y:β) (f:α→β→σ→σ×γ) (s:σ) :
    vecAccumTwo f (vecSnoc xs x) (vecSnoc ys y) s=let q:=f x y s;let r:=vecAccumTwo f xs ys q.1;(r.1,vecSnoc r.2 q.2) := by
  have h:=rotAccumTwoSnoc f xs.val ys.val x y s ((vecLenValue len xs).trans (vecLenValue len ys).symm)
  have hf:=congrArg (fun (r:σ×List γ)=>r.1) h
  have hs:=congrArg (fun (r:σ×List γ)=>r.2) h
  exact vecAccumProdExt outside _ _ hf hs
theorem rotRepSnoc {α:Type u} (n:Nat) (a:α) : List.replicate (n+1) a=List.replicate n a++[a] := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg (List.cons a) ih
theorem vecRepSnocVal {α:Type u} {n:Nat} (outside:VecOutside) (a:α) :
    vecReplicate (n+1) a=vecSnoc (vecReplicate n a) a :=
  vecToListInjective outside _ _ (rotRepSnoc n a)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v w z h j
theorem rotAccumFuseUnary {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h} (l:List α) (f₁:β→σ₁→σ₁×γ) (f₂:α→σ₂→σ₂×β) (s₁:σ₁) (s₂:σ₂) :
    List.mapAccumr (fun x s=>let r₂:=f₂ x s.2;let r₁:=f₁ r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) l (s₁,s₂)
    = let r₂:=List.mapAccumr f₂ l s₂;let r₁:=List.mapAccumr f₁ r₂.2 s₁;((r₁.1,r₂.1),r₁.2) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    simp only [List.mapAccumr]
    rw [ih]
theorem vecAccumFuseUnary {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h} {n:Nat} (outside:VecOutside) (xs:Vect α n) (f₁:β→σ₁→σ₁×γ) (f₂:α→σ₂→σ₂×β) (s₁:σ₁) (s₂:σ₂) :
    vecAccum f₁ (vecAccum f₂ xs s₂).2 s₁
    = let m:=vecAccum (fun x s=>let r₂:=f₂ x s.2;let r₁:=f₁ r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) xs (s₁,s₂);(m.1.1,m.2) := by
  have h:=rotAccumFuseUnary xs.val f₁ f₂ s₁ s₂
  have h1:=congrArg (fun r=>r.1.1) h.symm
  have h2:=congrArg (fun r=>r.2) h.symm
  exact vecAccumProdExt outside _ _ h1 h2
theorem rotAccumBeforeMap {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} (l:List α) (f₁:β→σ→σ×γ) (f₂:α→β) (s:σ) :
    List.mapAccumr f₁ (l.map f₂) s=List.mapAccumr (fun x t=>f₁ (f₂ x) t) l s := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    simp only [List.map_cons,List.mapAccumr]
    rw [ih]
theorem vecAccumBeforeMap {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (outside:VecOutside) (xs:Vect α n) (f₁:β→σ→σ×γ) (f₂:α→β) (s:σ) :
    vecAccum f₁ (vecMap f₂ xs) s=vecAccum (fun x t=>f₁ (f₂ x) t) xs s := by
  have h:=rotAccumBeforeMap xs.val f₁ f₂ s
  have h1:=congrArg Prod.fst h
  have h2:=congrArg Prod.snd h
  exact vecAccumProdExt outside _ _ h1 h2
theorem rotMapAfterAccum {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} (l:List α) (f₁:β→γ) (f₂:α→σ→σ×β) (s:σ) :
    (List.mapAccumr (fun x t=>let r:=f₂ x t;(r.1,f₁ r.2)) l s)=let r:=List.mapAccumr f₂ l s;(r.1,r.2.map f₁) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    simp only [List.mapAccumr,List.map_cons]
    rw [ih]
theorem vecMapAfterAccum {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (outside:VecOutside) (xs:Vect α n) (f₁:β→γ) (f₂:α→σ→σ×β) (s:σ) :
    vecMap f₁ (vecAccum f₂ xs s).2=(vecAccum (fun x t=>let r:=f₂ x t;(r.1,f₁ r.2)) xs s).2 :=
  vecToListInjective outside _ _ (congrArg Prod.snd (rotMapAfterAccum xs.val f₁ f₂ s).symm)

theorem rotAccumFuseLeft {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} (l:List α) (r:List β) (f₁:γ→β→σ₁→σ₁×ζ) (f₂:α→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) (he:l.length=r.length) :
    List.mapAccumr₂ (fun x y s=>let r₂:=f₂ x s.2;let r₁:=f₁ r₂.2 y s.1;((r₁.1,r₂.1),r₁.2)) l r (s₁,s₂)
    = let r₂:=List.mapAccumr f₂ l s₂;let r₁:=List.mapAccumr₂ f₁ r₂.2 r s₁;((r₁.1,r₂.1),r₁.2) := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr,List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he)]

theorem vecAccumFuseLeft {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (f₁:γ→β→σ₁→σ₁×ζ) (f₂:α→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) :
    vecAccumTwo f₁ (vecAccum f₂ xs s₂).2 ys s₁=let m:=vecAccumTwo (fun x y s=>let r₂:=f₂ x s.2;let r₁:=f₁ r₂.2 y s.1;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  have h:=rotAccumFuseLeft xs.val ys.val f₁ f₂ s₁ s₂ ((vecLenValue len xs).trans (vecLenValue len ys).symm)
  have h1:=congrArg (fun r=>r.1.1) h.symm
  have h2:=congrArg (fun r=>r.2) h.symm
  exact vecAccumProdExt outside _ _ h1 h2

theorem rotAccumFuseRight {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} (l:List α) (r:List β) (f₁:α→γ→σ₁→σ₁×ζ) (f₂:β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) (he:l.length=r.length) :
    List.mapAccumr₂ (fun x y s=>let r₂:=f₂ y s.2;let r₁:=f₁ x r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) l r (s₁,s₂)
    = let r₂:=List.mapAccumr f₂ r s₂;let r₁:=List.mapAccumr₂ f₁ l r₂.2 s₁;((r₁.1,r₂.1),r₁.2) := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr,List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he)]

theorem vecAccumFuseRight {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (f₁:α→γ→σ₁→σ₁×ζ) (f₂:β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) :
    vecAccumTwo f₁ xs (vecAccum f₂ ys s₂).2 s₁=let m:=vecAccumTwo (fun x y s=>let r₂:=f₂ y s.2;let r₁:=f₁ x r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  have h:=rotAccumFuseRight xs.val ys.val f₁ f₂ s₁ s₂ ((vecLenValue len xs).trans (vecLenValue len ys).symm)
  have h1:=congrArg (fun r=>r.1.1) h.symm
  have h2:=congrArg (fun r=>r.2) h.symm
  exact vecAccumProdExt outside _ _ h1 h2

theorem rotAccumFuseInnerTwo {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} (l:List α) (r:List β) (f₁:γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) (he:l.length=r.length) :
    List.mapAccumr₂ (fun x y s=>let r₂:=f₂ x y s.2;let r₁:=f₁ r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) l r (s₁,s₂)
    = let r₂:=List.mapAccumr₂ f₂ l r s₂;let r₁:=List.mapAccumr f₁ r₂.2 s₁;((r₁.1,r₂.1),r₁.2) := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr,List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he)]

theorem vecAccumFuseInnerTwo {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (f₁:γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) :
    vecAccum f₁ (vecAccumTwo f₂ xs ys s₂).2 s₁=let m:=vecAccumTwo (fun x y s=>let r₂:=f₂ x y s.2;let r₁:=f₁ r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  have h:=rotAccumFuseInnerTwo xs.val ys.val f₁ f₂ s₁ s₂ ((vecLenValue len xs).trans (vecLenValue len ys).symm)
  have h1:=congrArg (fun r=>r.1.1) h.symm
  have h2:=congrArg (fun r=>r.2) h.symm
  exact vecAccumProdExt outside _ _ h1 h2

theorem rotAccumFuseTwoLL {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} (l:List α) (r:List β) (f₁:γ→α→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) (he:l.length=r.length) :
    List.mapAccumr₂ (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ r₂.2 x s₁;((r₁.1,r₂.1),r₁.2)) l r (s₁,s₂)
    = let r₂:=List.mapAccumr₂ f₂ l r s₂;let r₁:=List.mapAccumr₂ f₁ r₂.2 l s₁;((r₁.1,r₂.1),r₁.2) := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he)]

theorem vecAccumFuseTwoLL {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (f₁:γ→α→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) :
    vecAccumTwo f₁ (vecAccumTwo f₂ xs ys s₂).2 xs s₁=let m:=vecAccumTwo (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ r₂.2 x s₁;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  have h:=rotAccumFuseTwoLL xs.val ys.val f₁ f₂ s₁ s₂ ((vecLenValue len xs).trans (vecLenValue len ys).symm)
  have h1:=congrArg (fun r=>r.1.1) h.symm
  have h2:=congrArg (fun r=>r.2) h.symm
  exact vecAccumProdExt outside _ _ h1 h2

theorem rotAccumFuseTwoLR {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} (l:List α) (r:List β) (f₁:γ→β→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) (he:l.length=r.length) :
    List.mapAccumr₂ (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ r₂.2 y s₁;((r₁.1,r₂.1),r₁.2)) l r (s₁,s₂)
    = let r₂:=List.mapAccumr₂ f₂ l r s₂;let r₁:=List.mapAccumr₂ f₁ r₂.2 r s₁;((r₁.1,r₂.1),r₁.2) := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he)]

theorem vecAccumFuseTwoLR {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (f₁:γ→β→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) :
    vecAccumTwo f₁ (vecAccumTwo f₂ xs ys s₂).2 ys s₁=let m:=vecAccumTwo (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ r₂.2 y s₁;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  have h:=rotAccumFuseTwoLR xs.val ys.val f₁ f₂ s₁ s₂ ((vecLenValue len xs).trans (vecLenValue len ys).symm)
  have h1:=congrArg (fun r=>r.1.1) h.symm
  have h2:=congrArg (fun r=>r.2) h.symm
  exact vecAccumProdExt outside _ _ h1 h2

theorem rotAccumFuseTwoRL {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} (l:List α) (r:List β) (f₁:α→γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) (he:l.length=r.length) :
    List.mapAccumr₂ (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ x r₂.2 s₁;((r₁.1,r₂.1),r₁.2)) l r (s₁,s₂)
    = let r₂:=List.mapAccumr₂ f₂ l r s₂;let r₁:=List.mapAccumr₂ f₁ l r₂.2 s₁;((r₁.1,r₂.1),r₁.2) := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he)]

theorem vecAccumFuseTwoRL {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (f₁:α→γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) :
    vecAccumTwo f₁ xs (vecAccumTwo f₂ xs ys s₂).2 s₁=let m:=vecAccumTwo (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ x r₂.2 s₁;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  have h:=rotAccumFuseTwoRL xs.val ys.val f₁ f₂ s₁ s₂ ((vecLenValue len xs).trans (vecLenValue len ys).symm)
  have h1:=congrArg (fun r=>r.1.1) h.symm
  have h2:=congrArg (fun r=>r.2) h.symm
  exact vecAccumProdExt outside _ _ h1 h2

theorem rotAccumFuseTwoRR {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} (l:List α) (r:List β) (f₁:β→γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) (he:l.length=r.length) :
    List.mapAccumr₂ (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ y r₂.2 s₁;((r₁.1,r₂.1),r₁.2)) l r (s₁,s₂)
    = let r₂:=List.mapAccumr₂ f₂ l r s₂;let r₁:=List.mapAccumr₂ f₁ r r₂.2 s₁;((r₁.1,r₂.1),r₁.2) := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he)]

theorem vecAccumFuseTwoRR {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (f₁:β→γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ) (s₁:σ₁) (s₂:σ₂) :
    vecAccumTwo f₁ ys (vecAccumTwo f₂ xs ys s₂).2 s₁=let m:=vecAccumTwo (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ y r₂.2 s₁;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  have h:=rotAccumFuseTwoRR xs.val ys.val f₁ f₂ s₁ s₂ ((vecLenValue len xs).trans (vecLenValue len ys).symm)
  have h1:=congrArg (fun r=>r.1.1) h.symm
  have h2:=congrArg (fun r=>r.2) h.symm
  exact vecAccumProdExt outside _ _ h1 h2
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
universe u v w z
theorem rotAccumTwoIgnoreLeft {α:Type u} {β:Type v} {γ:Type w} {σ:Type z}
    (l:List α) (r:List β) (f:α→β→σ→σ×γ) (g:β→σ→σ×γ) (s:σ) (he:l.length=r.length) (h:∀ a b s,f a b s=g b s) :
    List.mapAccumr₂ f l r s=List.mapAccumr g r s := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr,List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he),h]
theorem rotAccumTwoIgnoreRight {α:Type u} {β:Type v} {γ:Type w} {σ:Type z}
    (l:List α) (r:List β) (f:α→β→σ→σ×γ) (g:α→σ→σ×γ) (s:σ) (he:l.length=r.length) (h:∀ a b s,f a b s=g a s) :
    List.mapAccumr₂ f l r s=List.mapAccumr g l s := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion he)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion he)
    | cons b r=>
      simp only [List.mapAccumr,List.mapAccumr₂]
      rw [ih r (Nat.succ.inj he),h]
theorem vecAccumTwoIgnoreLeft {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (len:VecLenUnique) (outside:VecOutside)
    (xs:Vect α n) (ys:Vect β n) (f:α→β→σ→σ×γ) (g:β→σ→σ×γ) (s:σ) (h:∀ a b s,f a b s=g b s) :
    vecAccumTwo f xs ys s=vecAccum g ys s := by
  have e:=rotAccumTwoIgnoreLeft xs.val ys.val f g s ((vecLenValue len xs).trans (vecLenValue len ys).symm) h
  have h1:=congrArg Prod.fst e
  have h2:=congrArg Prod.snd e
  exact vecAccumProdExt outside _ _ h1 h2
theorem vecAccumTwoIgnoreRight {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (len:VecLenUnique) (outside:VecOutside)
    (xs:Vect α n) (ys:Vect β n) (f:α→β→σ→σ×γ) (g:α→σ→σ×γ) (s:σ) (h:∀ a b s,f a b s=g a s) :
    vecAccumTwo f xs ys s=vecAccum g xs s := by
  have e:=rotAccumTwoIgnoreRight xs.val ys.val f g s ((vecLenValue len xs).trans (vecLenValue len ys).symm) h
  have h1:=congrArg Prod.fst e
  have h2:=congrArg Prod.snd e
  exact vecAccumProdExt outside _ _ h1 h2
theorem rotAccumTwoSwap {α:Type u} {β:Type v} {γ:Type w} {σ:Type z}
    (l:List α) (r:List β) (f:α→β→σ→σ×γ) (g:β→α→σ→σ×γ) (s:σ) (h:∀ a b s,f a b s=g b a s) :
    List.mapAccumr₂ f l r s=List.mapAccumr₂ g r l s := by
  induction l generalizing r with
  | nil=>cases r <;> rfl
  | cons a l ih=>cases r with
    | nil=>rfl
    | cons b r=>
      simp only [List.mapAccumr₂]
      rw [ih r,h]
theorem vecAccumTwoSwap {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (outside:VecOutside)
    (xs:Vect α n) (ys:Vect β n) (f:α→β→σ→σ×γ) (g:β→α→σ→σ×γ) (s:σ) (h:∀ a b s,f a b s=g b a s) :
    vecAccumTwo f xs ys s=vecAccumTwo g ys xs s := by
  have e:=rotAccumTwoSwap xs.val ys.val f g s h
  have h1:=congrArg Prod.fst e
  have h2:=congrArg Prod.snd e
  exact vecAccumProdExt outside _ _ h1 h2
theorem vecMapTwoSwap {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (len:VecLenUnique) (outside:VecOutside)
    (xs:Vect α n) (ys:Vect β n) (f:α→β→γ) (g:β→α→γ) (h:∀ a b,f a b=g b a) :
    vecMapTwo f xs ys=vecMapTwo g ys xs := by
  apply vecExt outside;intro i
  rw [vecMapTwoGet len,vecMapTwoGet len]
  exact h _ _
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem scopeExact_fuse_unary : ∀ {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h} {n:Nat} {s₁:σ₁} {s₂:σ₂} (xs:List.Vector α n) (f₁:β→σ₁→σ₁×γ) (f₂:α→σ₂→σ₂×β),Peanlib.ScopeListSum.vecAccum f₁ (Peanlib.ScopeListSum.vecAccum f₂ xs s₂).2 s₁=let m:=Peanlib.ScopeListSum.vecAccum (fun x s=>let r₂:=f₂ x s.2;let r₁:=f₁ r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) xs (s₁,s₂);(m.1.1,m.2) := by
  intro α β γ σ₁ σ₂ n s₁ s₂ xs f₁ f₂
  have outside : VecOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro outside _
    exact outside n i h bad
  exact vecAccumFuseUnary outside xs f₁ f₂ s₁ s₂

theorem scopeExact_accum_before_map : ∀ {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (xs:List.Vector α n) (f₁:β→σ→σ×γ) {s:σ} (f₂:α→β),Peanlib.ScopeListSum.vecAccum f₁ (Peanlib.ScopeListSum.vecMap f₂ xs) s=Peanlib.ScopeListSum.vecAccum (fun x t=>f₁ (f₂ x) t) xs s := by
  intro α β γ σ n xs f₁ s f₂
  have outside : VecOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro outside _
    exact outside n i h bad
  exact vecAccumBeforeMap outside xs f₁ f₂ s

theorem scopeExact_map_after_accum : ∀ {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (xs:List.Vector α n) (f₂:α→σ→σ×β) {s:σ} (f₁:β→γ),Peanlib.ScopeListSum.vecMap f₁ (Peanlib.ScopeListSum.vecAccum f₂ xs s).2=(Peanlib.ScopeListSum.vecAccum (fun x t=>let r:=f₂ x t;(r.1,f₁ r.2)) xs s).2 := by
  intro α β γ σ n xs f₂ s f₁
  have outside : VecOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro outside _
    exact outside n i h bad
  exact vecMapAfterAccum outside xs f₁ f₂ s

theorem scopeExact_fuse_Left : ∀ {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} {s₁:σ₁} {s₂:σ₂} (xs:List.Vector α n) (ys:List.Vector β n) (f₁:γ→β→σ₁→σ₁×ζ) (f₂:α→σ₂→σ₂×γ),Peanlib.ScopeListSum.vecAccumTwo f₁ (Peanlib.ScopeListSum.vecAccum f₂ xs s₂).2 ys s₁=let m:=Peanlib.ScopeListSum.vecAccumTwo (fun x y s=>let r₂:=f₂ x s.2;let r₁:=f₁ r₂.2 y s.1;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  intro α β γ ζ σ₁ σ₂ n s₁ s₂ xs ys f₁ f₂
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
  exact vecAccumFuseLeft len outside xs ys f₁ f₂ s₁ s₂

theorem scopeExact_fuse_Right : ∀ {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} {s₁:σ₁} {s₂:σ₂} (xs:List.Vector α n) (ys:List.Vector β n) (f₁:α→γ→σ₁→σ₁×ζ) (f₂:β→σ₂→σ₂×γ),Peanlib.ScopeListSum.vecAccumTwo f₁ xs (Peanlib.ScopeListSum.vecAccum f₂ ys s₂).2 s₁=let m:=Peanlib.ScopeListSum.vecAccumTwo (fun x y s=>let r₂:=f₂ y s.2;let r₁:=f₁ x r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  intro α β γ ζ σ₁ σ₂ n s₁ s₂ xs ys f₁ f₂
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
  exact vecAccumFuseRight len outside xs ys f₁ f₂ s₁ s₂

theorem scopeExact_fuse_InnerTwo : ∀ {α:Type u} {β:Type v} {γ:Type w} {ζ:Type z} {σ₁:Type h} {σ₂:Type j} {n:Nat} {s₁:σ₁} {s₂:σ₂} (xs:List.Vector α n) (ys:List.Vector β n) (f₁:γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ),Peanlib.ScopeListSum.vecAccum f₁ (Peanlib.ScopeListSum.vecAccumTwo f₂ xs ys s₂).2 s₁=let m:=Peanlib.ScopeListSum.vecAccumTwo (fun x y s=>let r₂:=f₂ x y s.2;let r₁:=f₁ r₂.2 s.1;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  intro α β γ ζ σ₁ σ₂ n s₁ s₂ xs ys f₁ f₂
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
  exact vecAccumFuseInnerTwo len outside xs ys f₁ f₂ s₁ s₂

theorem scopeExact_fuse_TwoLL : ∀ {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h} {ζ:Type j} {n:Nat} {s₁:σ₁} {s₂:σ₂} (xs:List.Vector α n) (ys:List.Vector β n) (f₁:γ→α→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ),Peanlib.ScopeListSum.vecAccumTwo f₁ (Peanlib.ScopeListSum.vecAccumTwo f₂ xs ys s₂).2 xs s₁=let m:=Peanlib.ScopeListSum.vecAccumTwo (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ r₂.2 x s₁;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  intro α β γ σ₁ σ₂ ζ n s₁ s₂ xs ys f₁ f₂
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
  exact vecAccumFuseTwoLL len outside xs ys f₁ f₂ s₁ s₂

theorem scopeExact_fuse_TwoLR : ∀ {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h} {ζ:Type j} {n:Nat} {s₁:σ₁} {s₂:σ₂} (xs:List.Vector α n) (ys:List.Vector β n) (f₁:γ→β→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ),Peanlib.ScopeListSum.vecAccumTwo f₁ (Peanlib.ScopeListSum.vecAccumTwo f₂ xs ys s₂).2 ys s₁=let m:=Peanlib.ScopeListSum.vecAccumTwo (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ r₂.2 y s₁;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  intro α β γ σ₁ σ₂ ζ n s₁ s₂ xs ys f₁ f₂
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
  exact vecAccumFuseTwoLR len outside xs ys f₁ f₂ s₁ s₂

theorem scopeExact_fuse_TwoRL : ∀ {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h} {ζ:Type j} {n:Nat} {s₁:σ₁} {s₂:σ₂} (xs:List.Vector α n) (ys:List.Vector β n) (f₁:α→γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ),Peanlib.ScopeListSum.vecAccumTwo f₁ xs (Peanlib.ScopeListSum.vecAccumTwo f₂ xs ys s₂).2 s₁=let m:=Peanlib.ScopeListSum.vecAccumTwo (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ x r₂.2 s₁;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  intro α β γ σ₁ σ₂ ζ n s₁ s₂ xs ys f₁ f₂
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
  exact vecAccumFuseTwoRL len outside xs ys f₁ f₂ s₁ s₂

theorem scopeExact_fuse_TwoRR : ∀ {α:Type u} {β:Type v} {γ:Type w} {σ₁:Type z} {σ₂:Type h} {ζ:Type j} {n:Nat} {s₁:σ₁} {s₂:σ₂} (xs:List.Vector α n) (ys:List.Vector β n) (f₁:β→γ→σ₁→σ₁×ζ) (f₂:α→β→σ₂→σ₂×γ),Peanlib.ScopeListSum.vecAccumTwo f₁ ys (Peanlib.ScopeListSum.vecAccumTwo f₂ xs ys s₂).2 s₁=let m:=Peanlib.ScopeListSum.vecAccumTwo (fun x y (s₁,s₂)=>let r₂:=f₂ x y s₂;let r₁:=f₁ y r₂.2 s₁;((r₁.1,r₂.1),r₁.2)) xs ys (s₁,s₂);(m.1.1,m.2) := by
  intro α β γ σ₁ σ₂ ζ n s₁ s₂ xs ys f₁ f₂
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
  exact vecAccumFuseTwoRR len outside xs ys f₁ f₂ s₁ s₂

theorem scopeExact_ignore_left : ∀ {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} {s:σ} {xs:List.Vector α n} {ys:List.Vector β n} (f:α→β→σ→σ×γ) (g:β→σ→σ×γ),(∀ a b s,f a b s=g b s)→Peanlib.ScopeListSum.vecAccumTwo f xs ys s=Peanlib.ScopeListSum.vecAccum g ys s := by
  intro α β γ σ n s xs ys f g h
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
  exact vecAccumTwoIgnoreLeft len outside xs ys f g s h

theorem scopeExact_ignore_right : ∀ {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} {s:σ} {xs:List.Vector α n} {ys:List.Vector β n} (f:α→β→σ→σ×γ) (g:α→σ→σ×γ),(∀ a b s,f a b s=g a s)→Peanlib.ScopeListSum.vecAccumTwo f xs ys s=Peanlib.ScopeListSum.vecAccum g xs s := by
  intro α β γ σ n s xs ys f g h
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
  exact vecAccumTwoIgnoreRight len outside xs ys f g s h

theorem scopeExact_map2_comm : ∀ {α:Type u} {β:Type v} {n:Nat} (xs ys:List.Vector α n) (f:α→α→β),(∀ a b,f a b=f b a)→Peanlib.ScopeListSum.vecMapTwo f xs ys=Peanlib.ScopeListSum.vecMapTwo f ys xs := by
  intro α β n xs ys f h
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
  exact vecMapTwoSwap len outside xs ys f f h

theorem scopeExact_accum2_comm : ∀ {α:Type u} {β:Type v} {σ:Type w} {n:Nat} {s:σ} (xs ys:List.Vector α n) (f:α→α→σ→σ×β),(∀ a b s,f a b s=f b a s)→Peanlib.ScopeListSum.vecAccumTwo f xs ys s=Peanlib.ScopeListSum.vecAccumTwo f ys xs s := by
  intro α β σ n s xs ys f h
  have outside : VecOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro outside _
    exact outside n i h bad
  exact vecAccumTwoSwap outside xs ys f f s h

theorem scopeExact_map2_flip : ∀ {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (xs:List.Vector α n) (ys:List.Vector β n) (f:α→β→γ),Peanlib.ScopeListSum.vecMapTwo f xs ys=Peanlib.ScopeListSum.vecMapTwo (fun b a=>f a b) ys xs := by
  intro α β γ n xs ys f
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
  exact vecMapTwoSwap len outside xs ys f _ (fun _ _=>rfl)

theorem scopeExact_accum2_flip : ∀ {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} {s:σ} (xs:List.Vector α n) (ys:List.Vector β n) (f:α→β→σ→σ×γ),Peanlib.ScopeListSum.vecAccumTwo f xs ys s=Peanlib.ScopeListSum.vecAccumTwo (fun b a=>f a b) ys xs s := by
  intro α β γ σ n s xs ys f
  have outside : VecOutside := by
    intro n i h bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro outside _
    exact outside n i h bad
  exact vecAccumTwoSwap outside xs ys f _ s (fun _ _ _=>rfl)

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_fuse_unary
#print axioms Peanlib.ScopeListSum.scopeExact_accum_before_map
#print axioms Peanlib.ScopeListSum.scopeExact_map_after_accum
#print axioms Peanlib.ScopeListSum.scopeExact_fuse_Left
#print axioms Peanlib.ScopeListSum.scopeExact_fuse_Right
#print axioms Peanlib.ScopeListSum.scopeExact_fuse_InnerTwo
#print axioms Peanlib.ScopeListSum.scopeExact_fuse_TwoLL
#print axioms Peanlib.ScopeListSum.scopeExact_fuse_TwoLR
#print axioms Peanlib.ScopeListSum.scopeExact_fuse_TwoRL
#print axioms Peanlib.ScopeListSum.scopeExact_fuse_TwoRR
#print axioms Peanlib.ScopeListSum.scopeExact_ignore_left
#print axioms Peanlib.ScopeListSum.scopeExact_ignore_right
#print axioms Peanlib.ScopeListSum.scopeExact_map2_comm
#print axioms Peanlib.ScopeListSum.scopeExact_accum2_comm
#print axioms Peanlib.ScopeListSum.scopeExact_map2_flip
#print axioms Peanlib.ScopeListSum.scopeExact_accum2_flip

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.mapAccumr_mapAccumr
  let proof := `Peanlib.ScopeListSum.scopeExact_fuse_unary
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
#print axioms Peanlib.ScopeListSum.scopeExact_fuse_unary

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.mapAccumr_map
  let proof := `Peanlib.ScopeListSum.scopeExact_accum_before_map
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
#print axioms Peanlib.ScopeListSum.scopeExact_accum_before_map

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.map_mapAccumr
  let proof := `Peanlib.ScopeListSum.scopeExact_map_after_accum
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
#print axioms Peanlib.ScopeListSum.scopeExact_map_after_accum

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.mapAccumr₂_mapAccumr_left
  let proof := `Peanlib.ScopeListSum.scopeExact_fuse_Left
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
#print axioms Peanlib.ScopeListSum.scopeExact_fuse_Left

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.mapAccumr₂_mapAccumr_right
  let proof := `Peanlib.ScopeListSum.scopeExact_fuse_Right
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
#print axioms Peanlib.ScopeListSum.scopeExact_fuse_Right

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.mapAccumr_mapAccumr₂
  let proof := `Peanlib.ScopeListSum.scopeExact_fuse_InnerTwo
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
#print axioms Peanlib.ScopeListSum.scopeExact_fuse_InnerTwo

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.mapAccumr₂_mapAccumr₂_left_left
  let proof := `Peanlib.ScopeListSum.scopeExact_fuse_TwoLL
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
#print axioms Peanlib.ScopeListSum.scopeExact_fuse_TwoLL

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.mapAccumr₂_mapAccumr₂_left_right
  let proof := `Peanlib.ScopeListSum.scopeExact_fuse_TwoLR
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
#print axioms Peanlib.ScopeListSum.scopeExact_fuse_TwoLR

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.mapAccumr₂_mapAccumr₂_right_left
  let proof := `Peanlib.ScopeListSum.scopeExact_fuse_TwoRL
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
#print axioms Peanlib.ScopeListSum.scopeExact_fuse_TwoRL

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.mapAccumr₂_mapAccumr₂_right_right
  let proof := `Peanlib.ScopeListSum.scopeExact_fuse_TwoRR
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
#print axioms Peanlib.ScopeListSum.scopeExact_fuse_TwoRR

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.mapAccumr₂_unused_input_left
  let proof := `Peanlib.ScopeListSum.scopeExact_ignore_left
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
#print axioms Peanlib.ScopeListSum.scopeExact_ignore_left

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.mapAccumr₂_unused_input_right
  let proof := `Peanlib.ScopeListSum.scopeExact_ignore_right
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
#print axioms Peanlib.ScopeListSum.scopeExact_ignore_right

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.map₂_comm
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_comm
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_comm

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.mapAccumr₂_comm
  let proof := `Peanlib.ScopeListSum.scopeExact_accum2_comm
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
#print axioms Peanlib.ScopeListSum.scopeExact_accum2_comm

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.map₂_flip
  let proof := `Peanlib.ScopeListSum.scopeExact_map2_flip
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
#print axioms Peanlib.ScopeListSum.scopeExact_map2_flip

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.Vector.mapAccumr₂_flip
  let proof := `Peanlib.ScopeListSum.scopeExact_accum2_flip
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
#print axioms Peanlib.ScopeListSum.scopeExact_accum2_flip
