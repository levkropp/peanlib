import Lean.Util.CollectAxioms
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
theorem scopeExact_slow_eq : ∀ {α:Type u} (l:List α) (n:Nat),l.rotate n=l.rotate' n := by
  intro α l n
  have small : RotSmall := by
    intro n m r hr hl
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro small _
    exact bad (small n m r hr hl)
  have red : RotReduce := by
    intro i n m r x y hn hx hy
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro red _
    exact bad (red i n m r x y hn hx hy)
  have wrap : RotWrap := by
    intro m r d i j x hi hr ed ej hx
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro wrap _
    exact bad (wrap m r d i j x hi hr ed ej hx)
  have comp : RotCompose := by
    intro m i n j r x y hr hx hy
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
    intro comp _
    exact bad (comp m i n j r x y hr hx hy)
  exact rotSlowEq small red wrap comp l n

theorem scopeExact_fast_cons : ∀ {α:Type u} (l:List α) (a:α) (n:Nat),(a::l).rotate (n+1)=(l++[a]).rotate n := by
  intro α l a n
  have small : RotSmall := by
    intro n m r hr hl
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro small _
    exact bad (small n m r hr hl)
  have red : RotReduce := by
    intro i n m r x y hn hx hy
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro red _
    exact bad (red i n m r x y hn hx hy)
  have wrap : RotWrap := by
    intro m r d i j x hi hr ed ej hx
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro wrap _
    exact bad (wrap m r d i j x hi hr ed ej hx)
  have comp : RotCompose := by
    intro m i n j r x y hr hx hy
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
    intro comp _
    exact bad (comp m i n j r x y hr hx hy)
  rw [rotSlowEq small red wrap comp (a::l),rotSlowEq small red wrap comp (l++[a])]
  rfl

theorem scopeExact_slow_cons : ∀ {α:Type u} (l:List α) (a:α) (n:Nat),(a::l).rotate' n.succ=(l++[a]).rotate' n := by
  intro α l a n
  have small : RotSmall := by
    intro n m r hr hl
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro small _
    exact bad (small n m r hr hl)
  have red : RotReduce := by
    intro i n m r x y hn hx hy
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro red _
    exact bad (red i n m r x y hn hx hy)
  have wrap : RotWrap := by
    intro m r d i j x hi hr ed ej hx
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro wrap _
    exact bad (wrap m r d i j x hi hr ed ej hx)
  have comp : RotCompose := by
    intro m i n j r x y hr hx hy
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
    intro comp _
    exact bad (comp m i n j r x y hr hx hy)
  rw [←rotSlowEq small red wrap comp (a::l),←rotSlowEq small red wrap comp (l++[a])]
  change (a::l).rotate (n+1)=(l++[a]).rotate n
  rw [Nat.add_comm n 1,←rotComposeValue small red wrap comp,rotOneValue small]

theorem scopeExact_slow_comp : ∀ {α:Type u} (l:List α) (n m:Nat),(l.rotate' n).rotate' m=l.rotate' (n+m) := by
  intro α l n m
  have small : RotSmall := by
    intro n m r hr hl
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro small _
    exact bad (small n m r hr hl)
  have red : RotReduce := by
    intro i n m r x y hn hx hy
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro red _
    exact bad (red i n m r x y hn hx hy)
  have wrap : RotWrap := by
    intro m r d i j x hi hr ed ej hx
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro wrap _
    exact bad (wrap m r d i j x hi hr ed ej hx)
  have comp : RotCompose := by
    intro m i n j r x y hr hx hy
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
    intro comp _
    exact bad (comp m i n j r x y hr hx hy)
  rw [←rotSlowEq small red wrap comp l n,←rotSlowEq small red wrap comp (l.rotate n) m,←rotSlowEq small red wrap comp l (n+m)]
  exact rotComposeValue small red wrap comp l n m

theorem scopeExact_slow_mod : ∀ {α:Type u} (l:List α) (n:Nat),l.rotate' (n%l.length)=l.rotate' n := by
  intro α l n
  have small : RotSmall := by
    intro n m r hr hl
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro small _
    exact bad (small n m r hr hl)
  have red : RotReduce := by
    intro i n m r x y hn hx hy
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro red _
    exact bad (red i n m r x y hn hx hy)
  have wrap : RotWrap := by
    intro m r d i j x hi hr ed ej hx
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro wrap _
    exact bad (wrap m r d i j x hi hr ed ej hx)
  have comp : RotCompose := by
    intro m i n j r x y hr hx hy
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
    intro comp _
    exact bad (comp m i n j r x y hr hx hy)
  have idem : RotIdem := by
    intro n m r x hn hx
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro idem _
    exact bad (idem n m r x hn hx)
  rw [←rotSlowEq small red wrap comp l (n%l.length),←rotSlowEq small red wrap comp l n]
  exact rotModValue idem l n

theorem scopeExact_slow_len : ∀ {α:Type u} (l:List α) (n:Nat),(l.rotate' n).length=l.length := by
  intro α l n
  have small : RotSmall := by
    intro n m r hr hl
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro small _
    exact bad (small n m r hr hl)
  have red : RotReduce := by
    intro i n m r x y hn hx hy
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro red _
    exact bad (red i n m r x y hn hx hy)
  have wrap : RotWrap := by
    intro m r d i j x hi hr ed ej hx
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro wrap _
    exact bad (wrap m r d i j x hi hr ed ej hx)
  have comp : RotCompose := by
    intro m i n j r x y hr hx hy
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
    intro comp _
    exact bad (comp m i n j r x y hr hx hy)
  have part : RotPartition := by
    intro m r d h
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
    intro _ rest
    apply rest
    intro part _
    exact bad (part m r d h)
  rw [←rotSlowEq small red wrap comp]
  exact rotLengthPA part l n

theorem scopeExact_slow_length : ∀ {α:Type u} (l:List α),l.rotate' l.length=l := by
  intro α l
  have small : RotSmall := by
    intro n m r hr hl
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro small _
    exact bad (small n m r hr hl)
  have red : RotReduce := by
    intro i n m r x y hn hx hy
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro red _
    exact bad (red i n m r x y hn hx hy)
  have wrap : RotWrap := by
    intro m r d i j x hi hr ed ej hx
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro wrap _
    exact bad (wrap m r d i j x hi hr ed ej hx)
  have comp : RotCompose := by
    intro m i n j r x y hr hx hy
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
    intro comp _
    exact bad (comp m i n j r x y hr hx hy)
  have multiple : RotMultiple := by
    intro m k x h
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro multiple _
    exact bad (multiple m k x h)
  rw [←rotSlowEq small red wrap comp,←Nat.mul_one l.length]
  exact rotMultipleValue multiple l 1

theorem scopeExact_slow_multiple : ∀ {α:Type u} (l:List α) (n:Nat),l.rotate' (l.length*n)=l := by
  intro α l n
  have small : RotSmall := by
    intro n m r hr hl
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro small _
    exact bad (small n m r hr hl)
  have red : RotReduce := by
    intro i n m r x y hn hx hy
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro red _
    exact bad (red i n m r x y hn hx hy)
  have wrap : RotWrap := by
    intro m r d i j x hi hr ed ej hx
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro wrap _
    exact bad (wrap m r d i j x hi hr ed ej hx)
  have comp : RotCompose := by
    intro m i n j r x y hr hx hy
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
    intro comp _
    exact bad (comp m i n j r x y hr hx hy)
  have multiple : RotMultiple := by
    intro m k x h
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro multiple _
    exact bad (multiple m k x h)
  rw [←rotSlowEq small red wrap comp]
  exact rotMultipleValue multiple l n

theorem scopeExact_slow_zero : ∀ {α:Type u} (l:List α),l.rotate' 0=l := by
  intro α l
  have small : RotSmall := by
    intro n m r hr hl
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro small _
    exact bad (small n m r hr hl)
  have red : RotReduce := by
    intro i n m r x y hn hx hy
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro red _
    exact bad (red i n m r x y hn hx hy)
  have wrap : RotWrap := by
    intro m r d i j x hi hr ed ej hx
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro wrap _
    exact bad (wrap m r d i j x hi hr ed ej hx)
  have comp : RotCompose := by
    intro m i n j r x y hr hx hy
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
    intro comp _
    exact bad (comp m i n j r x y hr hx hy)
  rw [←rotSlowEq small red wrap comp]
  exact rotZeroValue small l

theorem scopeExact_slow_nil : ∀ {α:Type u} (n:Nat),([]:List α).rotate' n=[] := by
  intro α n
  have small : RotSmall := by
    intro n m r hr hl
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro small _
    exact bad (small n m r hr hl)
  have red : RotReduce := by
    intro i n m r x y hn hx hy
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro red _
    exact bad (red i n m r x y hn hx hy)
  have wrap : RotWrap := by
    intro m r d i j x hi hr ed ej hx
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro wrap _
    exact bad (wrap m r d i j x hi hr ed ej hx)
  have comp : RotCompose := by
    intro m i n j r x y hr hx hy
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
    intro comp _
    exact bad (comp m i n j r x y hr hx hy)
  rw [←rotSlowEq small red wrap comp]
  rfl

theorem scopeExact_fast_nil : ∀ {α:Type u} (n:Nat),([]:List α).rotate n=[] := by
  intro α n
  have small : RotSmall := by
    intro n m r hr hl
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro small _
    exact bad (small n m r hr hl)
  have red : RotReduce := by
    intro i n m r x y hn hx hy
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro red _
    exact bad (red i n m r x y hn hx hy)
  have wrap : RotWrap := by
    intro m r d i j x hi hr ed ej hx
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro wrap _
    exact bad (wrap m r d i j x hi hr ed ej hx)
  have comp : RotCompose := by
    intro m i n j r x y hr hx hy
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
    intro comp _
    exact bad (comp m i n j r x y hr hx hy)
  rw [rotSlowEq small red wrap comp]
  cases n <;> rfl

theorem scopeExact_full_drop : ∀ {α:Type u} {l:List α} {n:Nat},n≤l.length→l.rotate n=l.drop n++l.take n := by
  intro α l n h
  have small : RotSmall := by
    intro n m r hr hl
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro small _
    exact bad (small n m r hr hl)
  have multiple : RotMultiple := by
    intro m k x h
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro multiple _
    exact bad (multiple m k x h)
  exact rotFullDropTake small multiple l n h

theorem scopeExact_slow_drop : ∀ {α:Type u} {l:List α} {n:Nat},n≤l.length→l.rotate' n=l.drop n++l.take n := by
  intro α l n h
  have small : RotSmall := by
    intro n m r hr hl
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro small _
    exact bad (small n m r hr hl)
  have red : RotReduce := by
    intro i n m r x y hn hx hy
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro red _
    exact bad (red i n m r x y hn hx hy)
  have wrap : RotWrap := by
    intro m r d i j x hi hr ed ej hx
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro wrap _
    exact bad (wrap m r d i j x hi hr ed ej hx)
  have comp : RotCompose := by
    intro m i n j r x y hr hx hy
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
    intro comp _
    exact bad (comp m i n j r x y hr hx hy)
  have multiple : RotMultiple := by
    intro m k x h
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro multiple _
    exact bad (multiple m k x h)
  rw [←rotSlowEq small red wrap comp]
  exact rotFullDropTake small multiple l n h

theorem scopeExact_append : ∀ {α:Type u} (l r:List α),(l++r).rotate l.length=r++l := by
  intro α l r
  have small : RotSmall := by
    intro n m r hr hl
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro small _
    exact bad (small n m r hr hl)
  have multiple : RotMultiple := by
    intro m k x h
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro multiple _
    exact bad (multiple m k x h)
  exact rotAppendLength small multiple l r

theorem scopeExact_nil_eq : ∀ {α:Type u} {l:List α} {n:Nat},l.rotate n=[]↔l=[] := by
  intro α l n
  have part : RotPartition := by
    intro m r d h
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
    intro _ rest
    apply rest
    intro part _
    exact bad (part m r d h)
  exact rotNilIff part l n

theorem scopeExact_eq_nil : ∀ {α:Type u} {l:List α} {n:Nat},[]=l.rotate n↔[]=l := by
  intro α l n
  have part : RotPartition := by
    intro m r d h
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
    intro _ rest
    apply rest
    intro part _
    exact bad (part m r d h)
  exact ⟨fun h=>((rotNilIff part l n).mp h.symm).symm,fun h=>((rotNilIff part l n).mpr h.symm).symm⟩

theorem scopeExact_single : ∀ {α:Type u} (a:α) (n:Nat),[a].rotate n=[a] := by
  intro α a n
  have multiple : RotMultiple := by
    intro m k x h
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro multiple _
    exact bad (multiple m k x h)
  exact rotSingleton multiple a n

theorem scopeExact_single_iff : ∀ {α:Type u} {l:List α} {n:Nat} {a:α},l.rotate n=[a]↔l=[a] := by
  intro α l n a
  have small : RotSmall := by
    intro n m r hr hl
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro small _
    exact bad (small n m r hr hl)
  have red : RotReduce := by
    intro i n m r x y hn hx hy
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro red _
    exact bad (red i n m r x y hn hx hy)
  have wrap : RotWrap := by
    intro m r d i j x hi hr ed ej hx
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro wrap _
    exact bad (wrap m r d i j x hi hr ed ej hx)
  have comp : RotCompose := by
    intro m i n j r x y hr hx hy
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
    intro comp _
    exact bad (comp m i n j r x y hr hx hy)
  have inv : RotInverse := by
    intro m n r d x hr ed hx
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ inv
    exact bad (inv m n r d x hr ed hx)
  have multiple : RotMultiple := by
    intro m k x h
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro multiple _
    exact bad (multiple m k x h)
  exact rotSingleIff small red wrap comp inv multiple l a n

theorem scopeExact_single_iff2 : ∀ {α:Type u} {l:List α} {n:Nat} {a:α},[a]=l.rotate n↔[a]=l := by
  intro α l n a
  have small : RotSmall := by
    intro n m r hr hl
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro small _
    exact bad (small n m r hr hl)
  have red : RotReduce := by
    intro i n m r x y hn hx hy
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro red _
    exact bad (red i n m r x y hn hx hy)
  have wrap : RotWrap := by
    intro m r d i j x hi hr ed ej hx
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro wrap _
    exact bad (wrap m r d i j x hi hr ed ej hx)
  have comp : RotCompose := by
    intro m i n j r x y hr hx hy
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
    intro comp _
    exact bad (comp m i n j r x y hr hx hy)
  have inv : RotInverse := by
    intro m n r d x hr ed hx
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ inv
    exact bad (inv m n r d x hr ed hx)
  have multiple : RotMultiple := by
    intro m k x h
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
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro multiple _
    exact bad (multiple m k x h)
  exact ⟨fun h=>((rotSingleIff small red wrap comp inv multiple l a n).mp h.symm).symm,fun h=>((rotSingleIff small red wrap comp inv multiple l a n).mpr h.symm).symm⟩

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_slow_eq
#print axioms Peanlib.ScopeListSum.scopeExact_fast_cons
#print axioms Peanlib.ScopeListSum.scopeExact_slow_cons
#print axioms Peanlib.ScopeListSum.scopeExact_slow_comp
#print axioms Peanlib.ScopeListSum.scopeExact_slow_mod
#print axioms Peanlib.ScopeListSum.scopeExact_slow_len
#print axioms Peanlib.ScopeListSum.scopeExact_slow_length
#print axioms Peanlib.ScopeListSum.scopeExact_slow_multiple
#print axioms Peanlib.ScopeListSum.scopeExact_slow_zero
#print axioms Peanlib.ScopeListSum.scopeExact_slow_nil
#print axioms Peanlib.ScopeListSum.scopeExact_fast_nil
#print axioms Peanlib.ScopeListSum.scopeExact_full_drop
#print axioms Peanlib.ScopeListSum.scopeExact_slow_drop
#print axioms Peanlib.ScopeListSum.scopeExact_append
#print axioms Peanlib.ScopeListSum.scopeExact_nil_eq
#print axioms Peanlib.ScopeListSum.scopeExact_eq_nil
#print axioms Peanlib.ScopeListSum.scopeExact_single
#print axioms Peanlib.ScopeListSum.scopeExact_single_iff
#print axioms Peanlib.ScopeListSum.scopeExact_single_iff2

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.rotate_eq_rotate'
  let proof := `Peanlib.ScopeListSum.scopeExact_slow_eq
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
#print axioms Peanlib.ScopeListSum.scopeExact_slow_eq

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.rotate_cons_succ
  let proof := `Peanlib.ScopeListSum.scopeExact_fast_cons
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
#print axioms Peanlib.ScopeListSum.scopeExact_fast_cons

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.rotate'_cons_succ
  let proof := `Peanlib.ScopeListSum.scopeExact_slow_cons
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
#print axioms Peanlib.ScopeListSum.scopeExact_slow_cons

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.rotate'_rotate'
  let proof := `Peanlib.ScopeListSum.scopeExact_slow_comp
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
#print axioms Peanlib.ScopeListSum.scopeExact_slow_comp

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.rotate'_mod
  let proof := `Peanlib.ScopeListSum.scopeExact_slow_mod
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
#print axioms Peanlib.ScopeListSum.scopeExact_slow_mod

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.length_rotate'
  let proof := `Peanlib.ScopeListSum.scopeExact_slow_len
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
#print axioms Peanlib.ScopeListSum.scopeExact_slow_len

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.rotate'_length
  let proof := `Peanlib.ScopeListSum.scopeExact_slow_length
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
#print axioms Peanlib.ScopeListSum.scopeExact_slow_length

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.rotate'_length_mul
  let proof := `Peanlib.ScopeListSum.scopeExact_slow_multiple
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
#print axioms Peanlib.ScopeListSum.scopeExact_slow_multiple

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.rotate'_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_slow_zero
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
#print axioms Peanlib.ScopeListSum.scopeExact_slow_zero

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.rotate'_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_slow_nil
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
#print axioms Peanlib.ScopeListSum.scopeExact_slow_nil

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.rotate_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_fast_nil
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
#print axioms Peanlib.ScopeListSum.scopeExact_fast_nil

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.rotate_eq_drop_append_take
  let proof := `Peanlib.ScopeListSum.scopeExact_full_drop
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
#print axioms Peanlib.ScopeListSum.scopeExact_full_drop

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.rotate'_eq_drop_append_take
  let proof := `Peanlib.ScopeListSum.scopeExact_slow_drop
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
#print axioms Peanlib.ScopeListSum.scopeExact_slow_drop

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.rotate_append_length_eq
  let proof := `Peanlib.ScopeListSum.scopeExact_append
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
#print axioms Peanlib.ScopeListSum.scopeExact_append

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.rotate_eq_nil_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_nil_eq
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
#print axioms Peanlib.ScopeListSum.scopeExact_nil_eq

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.nil_eq_rotate_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_eq_nil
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
#print axioms Peanlib.ScopeListSum.scopeExact_eq_nil

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.rotate_singleton
  let proof := `Peanlib.ScopeListSum.scopeExact_single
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
#print axioms Peanlib.ScopeListSum.scopeExact_single

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.rotate_eq_singleton_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_single_iff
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
#print axioms Peanlib.ScopeListSum.scopeExact_single_iff

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `List.singleton_eq_rotate_iff
  let proof := `Peanlib.ScopeListSum.scopeExact_single_iff2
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
#print axioms Peanlib.ScopeListSum.scopeExact_single_iff2
