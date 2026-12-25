import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.ArithmeticFunction.Misc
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
set_option linter.unusedVariables false

abbrev QGraphPA (n m q : Nat) := NPair (m=0 → q=0) (NLt 0 m → NEx fun r=>NPair (NLt r m) (m*q+r=n))

abbrev DivPair := Nat × Nat

def pairEqDecision (a b : DivPair) : Decidable (a=b) :=
  match Nat.decEq a.1 b.1,Nat.decEq a.2 b.2 with
  | isTrue e1,isTrue e2 => isTrue (by cases a; cases b; cases e1; cases e2; rfl)
  | isFalse no,_ => isFalse (fun e=>no (congrArg Prod.fst e))
  | _,isFalse no => isFalse (fun e=>no (congrArg Prod.snd e))

def pairMemDecision (p : DivPair) : (l : List DivPair) → Decidable (p∈l)
  | [] => isFalse (fun h=>nomatch h)
  | a::l => match pairEqDecision p a,pairMemDecision p l with
    | isTrue he,_ => isTrue (Eq.mpr (congrArg (fun x=>x∈a::l) he) (List.Mem.head _))
    | _,isTrue hm => isTrue (List.Mem.tail a hm)
    | isFalse ne,isFalse nh => isFalse (fun h=>by cases h with
      | head => exact ne rfl
      | tail _ h => exact nh h)

def pairListEqDecision : (l r : List DivPair) → Decidable (l=r)
  | [],[] => isTrue rfl
  | [],_::_ => isFalse (fun h=>nomatch h)
  | _::_,[] => isFalse (fun h=>nomatch h)
  | a::l,b::r => match pairEqDecision a b,pairListEqDecision l r with
    | isTrue ha,isTrue hl => isTrue (congrArg₂ List.cons ha hl)
    | isFalse na,_ => isFalse (fun h=>na (List.cons.inj h).1)
    | _,isFalse nl => isFalse (fun h=>nl (List.cons.inj h).2)

abbrev DivPairStrictLaw := ∀ a b : Nat,NLe (a+1) b→NLt a b
abbrev DivPairBoundsLaw := ∀ n a b : Nat, n≠0 → a*b=n →
  NPair (NLt 0 a) (NPair (NLe a n) (NPair (QGraphPA n a b) (NLt 0 b)))
abbrev DivPairActiveLaw := ∀ n a : Nat, NLt 0 a → NLe a n → n≠0
abbrev DivPairReverseLaw := ∀ n a b c d : Nat,n≠0→NLt a c→a*b=n→c*d=n→NLt d b
abbrev DivPairSwapLaw := ∀ n a b : Nat,a*b=n→b*a=n

def divisorFilter (n : Nat) (l : List Nat) : List DivPair :=
  l.filterMap (fun x=>let y:=n/x; if x*y=n then some (x,y) else none)

def divisorPairList (n : Nat) : List DivPair := divisorFilter n (List.range' 1 n)

theorem divisorFilterStep (n a : Nat) (l : List Nat) :
    divisorFilter n (a::l)=(if a*(n/a)=n then (a,n/a)::divisorFilter n l else divisorFilter n l) := by
  unfold divisorFilter
  rw [List.filterMap_cons]
  by_cases h:a*(n/a)=n
  · rw [if_pos h,if_pos h]
  · rw [if_neg h,if_neg h]

theorem divisorRangeUpperEq (a k : Nat) : (a+1)+k=a+(k+1) :=
  (Nat.add_assoc a 1 k).trans (congrArg (a+·) (Nat.add_comm 1 k))

theorem divisorRangeMem (a k x : Nat) : x∈List.range' a k ↔ a≤x ∧ x<a+k := by
  induction k generalizing a with
  | zero =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (Nat.not_lt_of_ge h.1 (Eq.mp (congrArg (Nat.lt x) (Nat.add_zero a)) h.2))
  | succ k ih =>
    change x∈a::List.range' (a+1) k ↔ a≤x ∧ x<a+(k+1)
    constructor
    · intro hm
      cases hm with
      | head => exact ⟨Nat.le_refl _,Nat.add_lt_add_left (Nat.zero_lt_succ k) x⟩
      | tail _ hm =>
        have h := (ih (a+1)).mp hm
        exact ⟨Nat.le_trans (Nat.le_succ a) h.1,Eq.mp (congrArg (Nat.lt x) (divisorRangeUpperEq a k)) h.2⟩
    · intro h
      by_cases e:x=a
      · exact Eq.mpr (congrArg (fun t=>t∈a::List.range' (a+1) k) e) (List.Mem.head _)
      · exact List.Mem.tail a ((ih (a+1)).mpr ⟨Nat.lt_of_le_of_ne h.1 (fun h=>e h.symm),
          Eq.mpr (congrArg (Nat.lt x) (divisorRangeUpperEq a k)) h.2⟩)

theorem divisorFilterOrigin (n : Nat) (l : List Nat) (p : DivPair) (h : p∈divisorFilter n l) :
    ∃ a : Nat,a∈l ∧ p=(a,n/a) ∧ a*(n/a)=n := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rw [divisorFilterStep] at h
    by_cases e:a*(n/a)=n
    · rw [if_pos e] at h
      cases h with
      | head => exact ⟨a,List.Mem.head _,rfl,e⟩
      | tail _ hm =>
        obtain ⟨x,hx,eq,c⟩ := ih hm
        exact ⟨x,List.Mem.tail a hx,eq,c⟩
    · rw [if_neg e] at h
      obtain ⟨x,hx,eq,c⟩ := ih h
      exact ⟨x,List.Mem.tail a hx,eq,c⟩

theorem divisorFilterInsert (n : Nat) (l : List Nat) (a : Nat) (h:a∈l) (e:a*(n/a)=n) :
    (a,n/a)∈divisorFilter n l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [divisorFilterStep]
    by_cases ex:x*(n/x)=n
    · rw [if_pos ex]
      cases h with
      | head => exact List.Mem.head _
      | tail _ h => exact List.Mem.tail _ (ih h)
    · rw [if_neg ex]
      cases h with
      | head => exact False.elim (ex e)
      | tail _ h => exact ih h

theorem divisorBoundsPos (law : DivPairBoundsLaw) (n a b : Nat) (hn:n≠0) (e:a*b=n) : 0<a := by
  apply Decidable.byContradiction
  intro bad
  apply law n a b hn e
  intro ha rest
  exact bad ((nLtIff _ _).mp ha)

theorem divisorBoundsLe (law : DivPairBoundsLaw) (n a b : Nat) (hn:n≠0) (e:a*b=n) : a≤n := by
  apply Decidable.byContradiction
  intro bad
  apply law n a b hn e
  intro ha rest
  apply rest
  intro bound rest
  exact bad ((nLeIff _ _).mp bound)

theorem quotientFromGraph (n a b : Nat) (ha : 0<a) (q : QGraphPA n a b) : n/a=b := by
  apply Decidable.byContradiction
  intro bad
  apply q
  intro zero positive
  apply positive ((nLtIff _ _).mpr ha)
  intro r h
  apply h
  intro hr eq
  exact bad (splitUnique (Nat.mod_lt n ha) ((nLtIff _ _).mp hr) ((splitNat ha n).trans eq.symm)).1

theorem divisorBoundsQuot (law : DivPairBoundsLaw) (n a b : Nat) (hn:n≠0) (e:a*b=n) : n/a=b := by
  apply Decidable.byContradiction
  intro bad
  apply law n a b hn e
  intro ha rest
  apply rest
  intro bound rest
  apply rest
  intro q hb
  exact bad (quotientFromGraph n a b ((nLtIff _ _).mp ha) q)

theorem divisorPairFstOrigin (n : Nat) (l : List Nat) (p : DivPair) (h:p∈divisorFilter n l) : p.1∈l := by
  obtain ⟨a,hm,e,c⟩ := divisorFilterOrigin n l p h
  exact Eq.mpr (congrArg (fun t=>t.1∈l) e) hm

theorem divisorPairMembershipForward (active : DivPairActiveLaw) (n : Nat) (p : DivPair)
    (h:p∈divisorPairList n) : p.1*p.2=n ∧ n≠0 := by
  obtain ⟨a,hm,e,c⟩ := divisorFilterOrigin n (List.range' 1 n) p h
  have hb := (divisorRangeMem 1 n a).mp hm
  have al : a≤n := Nat.le_of_lt_succ (Eq.mp (congrArg (Nat.lt a) (Nat.add_comm 1 n)) hb.2)
  exact ⟨Eq.mpr (congrArg (fun t : DivPair=>t.1*t.2=n) e) c,
    active n a ((nLtIff _ _).mpr hb.1) ((nLeIff _ _).mpr al)⟩

theorem divisorPairMembershipBack (law : DivPairBoundsLaw) (n : Nat) (p : DivPair)
    (e:p.1*p.2=n) (hn:n≠0) : p∈divisorPairList n := by
  have pa := divisorBoundsPos law n p.1 p.2 hn e
  have al := divisorBoundsLe law n p.1 p.2 hn e
  have q := divisorBoundsQuot law n p.1 p.2 hn e
  have hm := (divisorRangeMem 1 n p.1).mpr ⟨pa,Eq.mpr (congrArg (Nat.lt p.1) (Nat.add_comm 1 n)) (Nat.lt_succ_of_le al)⟩
  have c : p.1*(n/p.1)=n := Eq.mpr (congrArg (fun t=>p.1*t=n) q) e
  have ins := divisorFilterInsert n (List.range' 1 n) p.1 hm c
  exact Eq.mp (congrArg (fun t=>t∈divisorPairList n) (congrArg (Prod.mk p.1) q)) ins

def allListRelDecision {α : Type} (R : α → α → Prop) (d : ∀ a b, Decidable (R a b))
    (a : α) : (l : List α) → Decidable (∀ b∈l,R a b)
  | [] => isTrue (fun b h=>nomatch h)
  | b::l => match d a b,allListRelDecision R d a l with
    | isTrue h,isTrue hs => isTrue (fun x hx=>by cases hx with
      | head => exact h
      | tail _ hx => exact hs x hx)
    | isFalse no,_ => isFalse (fun h=>no (h b (List.Mem.head _)))
    | _,isFalse no => isFalse (fun h=>no (fun x hx=>h x (List.Mem.tail b hx)))

def pairwiseRelDecision {α : Type} (R : α → α → Prop) (d : ∀ a b, Decidable (R a b)) :
    (l : List α) → Decidable (List.Pairwise R l)
  | [] => isTrue List.Pairwise.nil
  | a::l => match allListRelDecision R d a l,pairwiseRelDecision R d l with
    | isTrue h,isTrue hs => isTrue (List.Pairwise.cons h hs)
    | isFalse no,_ => isFalse (fun h=>by cases h with | cons h1 hs => exact no h1)
    | _,isFalse no => isFalse (fun h=>by cases h with | cons h1 hs => exact no hs)

theorem divisorRangeStrict (law : DivPairStrictLaw) (a k : Nat) :
    (List.range' a k).Pairwise (·<·) := by
  induction k generalizing a with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    apply List.Pairwise.cons
    · intro x hm
      exact (nLtIff _ _).mp (law a x ((nLeIff _ _).mpr ((divisorRangeMem (a+1) k x).mp hm).1))
    · exact ih _

theorem divisorFilterStrict (n : Nat) (l : List Nat) (h : l.Pairwise (·<·)) :
    (divisorFilter n l).Pairwise (fun p q=>p.1<q.1) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a l rel hs ih =>
    rw [divisorFilterStep]
    by_cases e : a*(n/a)=n
    · rw [if_pos e]
      exact List.Pairwise.cons (fun p hm=>rel p.1 (divisorPairFstOrigin n l p hm)) ih
    · rw [if_neg e]; exact ih

theorem divisorPairFirstStrict (law : DivPairStrictLaw) (n : Nat) :
    (divisorPairList n).Pairwise (fun p q=>p.1<q.1) :=
  divisorFilterStrict n (List.range' 1 n) (divisorRangeStrict law 1 n)

theorem pairwiseOnMembers {α : Type} {R S : α→α→Prop} {l : List α} (h : l.Pairwise R)
    (f : ∀ a b, a∈l→b∈l→R a b→S a b) : l.Pairwise S := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a l rel hs ih =>
    exact List.Pairwise.cons (fun b hb=>f a b (List.Mem.head _) (List.Mem.tail a hb) (rel b hb))
      (ih (fun x y hx hy hxy=>f x y (List.Mem.tail a hx) (List.Mem.tail a hy) hxy))

theorem divisorPairSecondStrict (strict : DivPairStrictLaw) (active : DivPairActiveLaw) (order : DivPairReverseLaw) (n : Nat) :
    (divisorPairList n).Pairwise (fun p q=>q.2<p.2) := by
  apply pairwiseOnMembers (divisorPairFirstStrict strict n)
  intro a b ha hb hab
  have p := divisorPairMembershipForward active n a ha
  have q := divisorPairMembershipForward active n b hb
  exact (nLtIff _ _).mp (order n a.1 a.2 b.1 b.2 p.2 ((nLtIff _ _).mpr hab) p.1 q.1)

theorem divisorPairNodup (strict : DivPairStrictLaw) (n : Nat) : (divisorPairList n).Nodup :=
  pairwiseOnMembers (divisorPairFirstStrict strict n) (fun a b _ _ h e=>Nat.ne_of_lt h (congrArg Prod.fst e))

theorem divisorPairSwapMem (bounds : DivPairBoundsLaw) (active : DivPairActiveLaw) (swapLaw : DivPairSwapLaw)
    (n : Nat) (p : DivPair) : p.swap∈divisorPairList n ↔ p∈divisorPairList n := by
  constructor
  · intro h
    have m := divisorPairMembershipForward active n p.swap h
    exact divisorPairMembershipBack bounds n p (swapLaw n p.2 p.1 m.1) m.2
  · intro h
    have m := divisorPairMembershipForward active n p h
    exact divisorPairMembershipBack bounds n p.swap (swapLaw n p.1 p.2 m.1) m.2

theorem divisorPairZero (active : DivPairActiveLaw) : divisorPairList 0=[] := by
  cases eq : divisorPairList 0 with
  | nil => rfl
  | cons p l =>
    have hm : p∈divisorPairList 0 := Eq.mpr (congrArg (fun r=>p∈r) eq) (List.Mem.head l)
    exact False.elim ((divisorPairMembershipForward active 0 p hm).2 rfl)

theorem divisorPairOne (q : QGraphPA 1 1 1) (e : 1*1=1) : divisorPairList 1=[(1,1)] := by
  have hq := quotientFromGraph 1 1 1 (Nat.zero_lt_succ _) q
  change divisorFilter 1 [1]=[(1,1)]
  rw [divisorFilterStep]
  have c : 1*(1/1)=1 := Eq.mpr (congrArg (fun t=>1*t=1) hq) e
  rw [if_pos c,hq]
  rfl

end Peanlib.ScopeListSum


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


def divisorNatList (n : Nat) : List Nat :=
  (List.range' 1 (n+1-1)).filter (fun d=>@decide (d∣n) (cleanDvdDec d n))

def properDivisorNatList (n : Nat) : List Nat :=
  (List.range' 1 (n-1)).filter (fun d=>@decide (d∣n) (cleanDvdDec d n))

def divisorSigma (k n : Nat) : Nat :=
  sumNat ((divisorNatList n).map (fun d=>Nat.pow d k))

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev DvdGraphPA (m n : Nat) := NEx fun q=>m*q=n
abbrev DivScalarBoundsLaw := ∀ n d : Nat,n≠0→DvdGraphPA d n→NPair (NLt 0 d) (NLe d n)
abbrev DivScalarActiveLaw := ∀ n d : Nat,NLt 0 d→NLe d n→n≠0
abbrev ProperQuotLaw := ∀ n d q : Nat,DvdGraphPA d n→NLt d n→QGraphPA n d q→NLt 1 q
abbrev ProperProdLaw := ∀ n d q : Nat,n≠0→d*q=n→NLt 1 q→NLt d n
abbrev DivSubsetProperLaw := ∀ n m d : Nat,n≠0→DvdGraphPA m n→m≠n→DvdGraphPA d m→
  NPair (DvdGraphPA d n) (NLt d n)
abbrev ProperOneLtLaw := ∀ n d : Nat,NLt 0 d→NLt d n→NLt 1 n
abbrev DivTransLaw := ∀ a b c : Nat,DvdGraphPA a b→DvdGraphPA b c→DvdGraphPA a c
abbrev OneDvdLaw := ∀ n : Nat,DvdGraphPA 1 n
abbrev SelfDvdLaw := ∀ n : Nat,DvdGraphPA n n
abbrev LtIrreflLaw := ∀ n : Nat,NLt n n→False

theorem divisorDvdGraph {d n : Nat} (h : d∣n) : DvdGraphPA d n := by
  intro no
  obtain ⟨q,e⟩ := h
  exact no q e.symm

theorem divisorDvdValue {d n : Nat} (h : DvdGraphPA d n) : d∣n := by
  let : Decidable (d∣n) := cleanDvdDec d n
  apply Decidable.byContradiction
  intro bad
  apply h
  intro q e
  exact bad ⟨q,e.symm⟩

theorem divisorQuotGraph (n m : Nat) : QGraphPA n m (n/m) := by
  intro reject
  apply reject
  · intro e; cases e; change Nat.div n 0 = 0; unfold Nat.div; rw [dif_neg (Nat.lt_irrefl 0)]
  · intro hp none
    have p := (nLtIff _ _).mp hp
    apply none (n%m)
    intro fail
    exact fail ((nLtIff _ _).mpr (Nat.mod_lt n p)) (splitNat p n)

def divNatFilter (n : Nat) (l : List Nat) : List Nat :=
  l.filter (fun d=>@decide (d∣n) (cleanDvdDec d n))

theorem divNatFilterStep (n a : Nat) (l : List Nat) :
    divNatFilter n (a::l)=(match @decide (a∣n) (cleanDvdDec a n) with
      | false => divNatFilter n l
      | true => a::divNatFilter n l) := by
  let : Decidable (a∣n) := cleanDvdDec a n
  by_cases h:a∣n
  · have e : @decide (a∣n) (cleanDvdDec a n)=true := decide_eq_true h
    calc
      divNatFilter n (a::l)=a::divNatFilter n l := List.filter_cons_of_pos e
      _ = _ := by rw [e]
  · have e : @decide (a∣n) (cleanDvdDec a n)=false := decide_eq_false h
    calc
      divNatFilter n (a::l)=divNatFilter n l := List.filter_cons_of_neg (fun ht=>Bool.noConfusion (e.symm.trans ht))
      _ = _ := by rw [e]

theorem divNatFilterMem (n : Nat) (l : List Nat) (d : Nat) :
    d∈divNatFilter n l ↔ d∈l ∧ d∣n := by
  induction l with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h.1
  | cons a l ih =>
    rw [divNatFilterStep]
    let : Decidable (a∣n) := cleanDvdDec a n
    by_cases ha : a∣n
    · rw [show @decide (a∣n) (cleanDvdDec a n)=true from decide_eq_true ha]
      constructor
      · intro h
        cases h with
        | head => exact ⟨List.Mem.head _,ha⟩
        | tail _ h =>
          have m := ih.mp h
          exact ⟨List.Mem.tail a m.1,m.2⟩
      · intro h
        have hd := h.2
        cases h.1 with
        | head => exact List.Mem.head _
        | tail _ h => exact List.Mem.tail a (ih.mpr ⟨h,hd⟩)
    · rw [show @decide (a∣n) (cleanDvdDec a n)=false from decide_eq_false ha]
      constructor
      · intro h
        have m := ih.mp h
        exact ⟨List.Mem.tail a m.1,m.2⟩
      · intro h
        have hd := h.2
        cases h.1 with
        | head => exact False.elim (ha hd)
        | tail _ h => exact ih.mpr ⟨h,hd⟩

theorem divNatPosBound {n d : Nat} (h:d∈divisorNatList n) : 0<d ∧ d≤n ∧ d∣n := by
  change d∈divNatFilter n (List.range' 1 n) at h
  have m := (divNatFilterMem n (List.range' 1 n) d).mp h
  have r := (divisorRangeMem 1 n d).mp m.1
  exact ⟨r.1,Nat.le_of_lt_succ (Eq.mp (congrArg (Nat.lt d) (Nat.add_comm 1 n)) r.2),m.2⟩

theorem properNatPosBound {n d : Nat} (h:d∈properDivisorNatList n) : 0<d ∧ d<n ∧ d∣n := by
  cases n with
  | zero => cases h
  | succ n =>
    change d∈divNatFilter n.succ (List.range' 1 n) at h
    have m := (divNatFilterMem n.succ (List.range' 1 n) d).mp h
    have r := (divisorRangeMem 1 n d).mp m.1
    exact ⟨r.1,Eq.mp (congrArg (Nat.lt d) (Nat.add_comm 1 n)) r.2,m.2⟩

theorem divScalarBoundsValue (law : DivScalarBoundsLaw) (n d : Nat) (hn:n≠0) (hd:d∣n) : 0<d ∧ d≤n := by
  constructor
  · apply Decidable.byContradiction
    intro bad
    apply law n d hn (divisorDvdGraph hd)
    intro h1 h2
    exact bad ((nLtIff _ _).mp h1)
  · apply Decidable.byContradiction
    intro bad
    apply law n d hn (divisorDvdGraph hd)
    intro h1 h2
    exact bad ((nLeIff _ _).mp h2)

theorem divScalarForward (active : DivScalarActiveLaw) (n d : Nat) (h:d∈divisorNatList n) : d∣n ∧ n≠0 := by
  have b := divNatPosBound h
  exact ⟨b.2.2,active n d ((nLtIff _ _).mpr b.1) ((nLeIff _ _).mpr b.2.1)⟩

theorem divScalarBackward (bound : DivScalarBoundsLaw) (n d : Nat) (hd:d∣n) (hn:n≠0) : d∈divisorNatList n := by
  have b := divScalarBoundsValue bound n d hn hd
  change d∈divNatFilter n (List.range' 1 n)
  exact (divNatFilterMem n _ d).mpr ⟨(divisorRangeMem 1 n d).mpr
    ⟨b.1,Eq.mpr (congrArg (Nat.lt d) (Nat.add_comm 1 n)) (Nat.lt_succ_of_le b.2)⟩,hd⟩

theorem properScalarForward (n d : Nat) (h:d∈properDivisorNatList n) : d∣n ∧ d<n :=
  ⟨(properNatPosBound h).2.2,(properNatPosBound h).2.1⟩

theorem properScalarBackward (bound : DivScalarBoundsLaw) (n d : Nat) (hd:d∣n) (hlt:d<n) : d∈properDivisorNatList n := by
  have b := divScalarBoundsValue bound n d (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le d) hlt)) hd
  cases n with
  | zero => exact False.elim (Nat.not_lt_zero _ hlt)
  | succ n =>
    change d∈divNatFilter n.succ (List.range' 1 n)
    exact (divNatFilterMem n.succ _ d).mpr ⟨(divisorRangeMem 1 n d).mpr
      ⟨b.1,Eq.mpr (congrArg (Nat.lt d) (Nat.add_comm 1 n)) hlt⟩,hd⟩

theorem divScalarOneMem (bound : DivScalarBoundsLaw) (one : OneDvdLaw) (n : Nat) (hn:n≠0) :
    1∈divisorNatList n := divScalarBackward bound n 1 (divisorDvdValue (one n)) hn

theorem divScalarSelfMem (bound : DivScalarBoundsLaw) (self : SelfDvdLaw) (n : Nat) (hn:n≠0) :
    n∈divisorNatList n := divScalarBackward bound n n (divisorDvdValue (self n)) hn

theorem properScalarOneMem (bound : DivScalarBoundsLaw) (one : OneDvdLaw) (n : Nat) (hn:1<n) :
    1∈properDivisorNatList n := properScalarBackward bound n 1 (divisorDvdValue (one n)) hn

theorem properScalarOneLt (law : ProperOneLtLaw) (n d : Nat) (h:d∈properDivisorNatList n) : 1<n :=
  (nLtIff _ _).mp (law n d ((nLtIff _ _).mpr (properNatPosBound h).1) ((nLtIff _ _).mpr (properNatPosBound h).2.1))

theorem properScalarOneLtQuot (law : ProperQuotLaw) (n d : Nat) (h:d∈properDivisorNatList n) : 1<n/d :=
  (nLtIff _ _).mp (law n d (n/d) (divisorDvdGraph (properScalarForward n d h).1)
    ((nLtIff _ _).mpr (properScalarForward n d h).2) (divisorQuotGraph n d))

theorem properScalarFactorEq (n d : Nat) (h:d∈properDivisorNatList n) : n=d*(n/d) := by
  have hb := properNatPosBound h
  exact (splitNat hb.1 n).symm.trans
    ((congrArg (d*(n/d)+·) ((dvdModClean d n).mp hb.2.2)).trans (Nat.add_zero _))

theorem divScalarSubset (bound : DivScalarBoundsLaw) (active : DivScalarActiveLaw) (transD : DivTransLaw)
    (n m : Nat) (hn:n≠0) (h:m∣n) : ∀ {d : Nat},d∈divisorNatList m→d∈divisorNatList n := by
  intro d hd
  exact divScalarBackward bound n d (divisorDvdValue (transD d m n (divisorDvdGraph (divScalarForward active m d hd).1) (divisorDvdGraph h))) hn

theorem divScalarSubsetProper (bound : DivScalarBoundsLaw) (active : DivScalarActiveLaw) (law : DivSubsetProperLaw)
    (n m : Nat) (hn:n≠0) (h:m∣n) (hne:m≠n) : ∀ {d : Nat},d∈divisorNatList m→d∈properDivisorNatList n := by
  intro d hd
  let : Decidable (d∈properDivisorNatList n) := by
    induction properDivisorNatList n with
    | nil => exact isFalse (fun h=>nomatch h)
    | cons a l ih => exact match Nat.decEq d a,ih with
      | isTrue e,_ => isTrue (Eq.mpr (congrArg (fun p=>p∈a::l) e) (List.Mem.head _))
      | _,isTrue h => isTrue (List.Mem.tail a h)
      | isFalse e,isFalse h => isFalse (fun m=>by cases m with
        | head => exact e rfl
        | tail _ hm => exact h hm)
  apply Decidable.byContradiction
  intro bad
  apply law n m d hn (divisorDvdGraph h) hne (divisorDvdGraph (divScalarForward active m d hd).1)
  intro dDvd dLt
  exact bad (properScalarBackward bound n d (divisorDvdValue dDvd) ((nLtIff _ _).mp dLt))

def divListMemDecision (d : Nat) : (l : List Nat) → Decidable (d∈l)
  | [] => isFalse (fun h=>nomatch h)
  | a::l => match Nat.decEq d a,divListMemDecision d l with
    | isTrue e,_ => isTrue (Eq.mpr (congrArg (fun p=>p∈a::l) e) (List.Mem.head _))
    | _,isTrue h => isTrue (List.Mem.tail a h)
    | isFalse e,isFalse h => isFalse (fun m=>by cases m with
      | head => exact e rfl
      | tail _ hm => exact h hm)

end Peanlib.ScopeListSum


namespace Peanlib.ScopeListSum

theorem firstCell {a b n : Nat} {f : Nat→Nat} (tf : Table a b (n+1) f) : Cell a b 0 (f 0) :=
  tf 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))

theorem lastCell {a b n : Nat} {f : Nat→Nat} (tf : Table a b (n+1) f) : Cell a b n (f n) :=
  tf n ((nLtIff _ _).mpr (Nat.lt_succ_self _))

abbrev PowerGraphPA (p n x : Nat) := NEx fun a => NEx fun c =>
  NPair (Cell a c 0 1) (NPair (∀ i y, NLt i n → Cell a c i y → Cell a c (i+1) (y*p)) (Cell a c n x))

theorem powGraphPA (app : AppendLaw) (p n : Nat) : PowerGraphPA p n (Nat.pow p n) := by
  intro no
  apply tableExists app (fun i=>Nat.pow p i) (n+1)
  intro a na
  apply na
  intro c tf
  apply no a
  intro nc
  apply nc c
  intro reject
  apply reject (firstCell tf)
  intro reject'
  have step : ∀ i x, NLt i n → Cell a c i x → Cell a c (i+1) (x*p) := by
    intro i x hi hx
    have il := (nLtIff _ _).mp hi
    have old := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
    have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
    exact Eq.mpr (congrArg (fun z=>Cell a c (i+1) (z*p)) (cellUnique hx (tf i old))) (tf (i+1) fresh)
  exact reject' step (lastCell tf)

theorem powerGraphValue (p n x : Nat) (h : PowerGraphPA p n x) : x=Nat.pow p n := by
  apply Decidable.byContradiction
  intro bad
  apply h
  intro a ex
  apply ex
  intro b cells
  apply cells
  intro first rest
  apply rest
  intro step last
  have atIndex : ∀ i, i≤n→Cell a b i (Nat.pow p i) := by
    intro i hi
    induction i with
    | zero => exact first
    | succ i ih =>
      exact step i _ ((nLtIff _ _).mpr hi) (ih (Nat.le_of_lt hi))
  exact bad (cellUnique last (atIndex n (Nat.le_refl n)))

abbrev SigmaPowerPosLaw := ∀ p : Nat, NLt 0 p → ∀ n x : Nat,PowerGraphPA p n x→NLt 0 x
abbrev SigmaPowerMonoLaw := ∀ p n m x y : Nat, NLt 0 p → NLe n m → PowerGraphPA p n x → PowerGraphPA p m y → NLe x y
abbrev SigmaPowerBaseLaw := ∀ p q : Nat,NLe p q→∀ n x y : Nat,PowerGraphPA p n x→PowerGraphPA q n y→NLe x y
abbrev SigmaPowerOneLaw := ∀ n : Nat,PowerGraphPA 1 n 1
abbrev SigmaPowerZeroLaw := ∀ p x : Nat, PowerGraphPA p 0 x→x=1
abbrev SigmaPowerExpOneLaw := ∀ p : Nat,PowerGraphPA p 1 p

abbrev FoldUpperLaw := ∀ a b L B e : Nat,Cell a b 0 0→Cell a b L e→
    (∀ i x y,NLt i L→Cell a b i x→Cell a b (i+1) y→NLe y (x+B))→NLe e (L*B)
abbrev FoldMonoLaw := ∀ a b c d L e f : Nat,Cell a b 0 0→Cell c d 0 0→Cell a b L e→Cell c d L f→
    (∀ i x y u v,NLt i L→Cell a b i x→Cell c d i y→Cell a b (i+1) u→Cell c d (i+1) v→NLe x y→NLe u v)→NLe e f
abbrev SumMemberLowerLaw := ∀ a b c d L e : Nat,Cell a b 0 0→Cell a b L e→
    (∀ i x y,NLt i L→Cell a b i x→Cell c d i y→Cell a b (i+1) (x+y))→
    ∀ j y,NLt j L→Cell c d j y→NLe y e

theorem sigmaFoldUpper (app : AppendLaw) (law : FoldUpperLaw) (op : Nat→Nat→Nat) (l : List Nat) (B : Nat)
    (h : ∀ i,i<l.length → op (foldScan op l 0 i) (readNat l i)≤foldScan op l 0 i+B) :
    foldScan op l 0 l.length≤l.length*B := by
  apply Decidable.byContradiction
  intro bad
  let f := foldScan op l 0
  apply tableExists app f (l.length+1)
  intro a no
  apply no
  intro b tf
  have step : ∀ i x y,NLt i l.length→Cell a b i x→Cell a b (i+1) y→NLe y (x+B) := by
    intro i x y hi hx hy
    have il := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
    have ey := cellUnique hy (tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ il)))
    exact Eq.mpr (congrArg₂ NLe ey (congrArg (·+B) ex)) ((nLeIff _ _).mpr (h i il))
  exact bad ((nLeIff _ _).mp (law a b l.length B _ (firstCell tf) (lastCell tf) step))

theorem sigmaSumUpper (app : AppendLaw) (law : FoldUpperLaw) (l : List Nat) (B : Nat)
    (h : ∀ x∈l,x≤B) : sumNat l≤l.length*B := by
  have p := sigmaFoldUpper app law Nat.add l B (fun i hi=>Nat.add_le_add_left (h (readNat l i) (readNatMem l i hi)) _)
  exact Eq.mp (congrArg (fun v=>v≤l.length*B) ((foldEndAdd l 0).trans (Nat.zero_add _))) p

theorem sigmaFoldMono (app : AppendLaw) (law : FoldMonoLaw) (f g : Nat→Nat→Nat) (l : List Nat)
    (h : ∀ i x y, i<l.length→x≤y→f x (readNat l i)≤g y (readNat l i)) :
    foldScan f l 0 l.length≤foldScan g l 0 l.length := by
  apply Decidable.byContradiction
  intro bad
  let F := foldScan f l 0
  let G := foldScan g l 0
  apply tableExists app F (l.length+1)
  intro a no
  apply no
  intro b tf
  apply tableExists app G (l.length+1)
  intro c no'
  apply no'
  intro d tg
  have step : ∀ i x y u v,NLt i l.length→Cell a b i x→Cell c d i y→Cell a b (i+1) u→Cell c d (i+1) v→NLe x y→NLe u v := by
    intro i x y u v hi hx hy hu hv le
    have il := (nLtIff _ _).mp hi
    have old := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
    have nxt := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
    have ex := cellUnique hx (tf i old)
    have ey := cellUnique hy (tg i old)
    have eu := cellUnique hu (tf (i+1) nxt)
    have ev := cellUnique hv (tg (i+1) nxt)
    have vLe : F i≤G i := Eq.mp (congrArg₂ Nat.le ex ey) ((nLeIff _ _).mp le)
    exact Eq.mpr (congrArg₂ NLe eu ev) ((nLeIff _ _).mpr (h i (F i) (G i) il vLe))
  exact bad ((nLeIff _ _).mp (law a b c d l.length _ _ (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step))

theorem sigmaIndexOfMem {l : List Nat} {p : Nat} (h:p∈l) : ∃ i,i<l.length ∧ readNat l i=p := by
  induction h with
  | head l => exact ⟨0,Nat.zero_lt_succ _,rfl⟩
  | tail a hm ih =>
    obtain ⟨i,hi,e⟩ := ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩

theorem sigmaSumMemberLower (app : AppendLaw) (law : SumMemberLowerLaw) (l : List Nat) {x : Nat} (h:x∈l) :
    x≤sumNat l := by
  apply Decidable.byContradiction
  intro bad
  obtain ⟨i,hi,ex⟩ := sigmaIndexOfMem h
  let f := foldScan Nat.add l 0
  let g := readNat l
  apply tableExists app f (l.length+1)
  intro a no
  apply no
  intro b tf
  apply tableExists app g (l.length+1)
  intro c no'
  apply no'
  intro d tg
  have step : ∀ i x y,NLt i l.length→Cell a b i x→Cell c d i y→Cell a b (i+1) (x+y) := by
    intro j x y hj hx hy
    have jl := (nLtIff _ _).mp hj
    have old := (nLtIff _ _).mpr (Nat.lt_trans jl (Nat.lt_succ_self _))
    have nxt := (nLtIff _ _).mpr (Nat.succ_lt_succ jl)
    have ex := cellUnique hx (tf j old)
    have ey := cellUnique hy (tg j old)
    exact Eq.mpr (congrArg (fun t=>Cell a b (j+1) t) (congrArg₂ Nat.add ex ey)) (tf (j+1) nxt)
  have memCell : Cell c d i x := Eq.mp (congrArg (fun t=>Cell c d i t) ex) (tg i ((nLtIff _ _).mpr (Nat.lt_trans hi (Nat.lt_succ_self _))))
  have low := (nLeIff _ _).mp (law a b c d l.length _ (firstCell tf) (lastCell tf) step i x ((nLtIff _ _).mpr hi) memCell)
  exact bad (Eq.mp (congrArg (Nat.le x) ((foldEndAdd l 0).trans (Nat.zero_add _))) low)

theorem sigmaMapOrigin (f : Nat→Nat) (l : List Nat) {x : Nat} (h : x∈l.map f) : ∃ d,d∈l ∧ x=f d := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | head => exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ h =>
      obtain ⟨d,hd,e⟩ := ih h
      exact ⟨d,List.Mem.tail a hd,e⟩

theorem sigmaMapMember (f : Nat→Nat) {l : List Nat} {d : Nat} (h:d∈l) : f d∈l.map f := by
  induction h with
  | head => exact List.Mem.head _
  | tail a h ih => exact List.Mem.tail (f a) ih

theorem sigmaMapLength (f : Nat→Nat) (l : List Nat) : (l.map f).length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

theorem sigmaRangeLength (a n : Nat) : (List.range' a n).length=n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (a+1))

theorem sigmaFilterLengthSum (p : Nat→Bool) (l : List Nat) :
    (l.filter p).length=sumNat (l.map (fun d=>if p d=true then 1 else 0)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h:p a=true
    · rw [List.filter_cons_of_pos h]
      change (l.filter p).length+1=(if p a=true then 1 else 0)+sumNat (l.map (fun d=>if p d=true then 1 else 0))
      rw [if_pos h]
      exact (congrArg (·+1) ih).trans (Nat.add_comm _ 1)
    · rw [List.filter_cons_of_neg h]
      change (l.filter p).length=(if p a=true then 1 else 0)+sumNat (l.map (fun d=>if p d=true then 1 else 0))
      rw [if_neg h]
      exact ih.trans (Nat.zero_add _).symm

theorem sigmaFilterLengthBound (app : AppendLaw) (law : FoldUpperLaw) (p : Nat→Bool) (l : List Nat) :
    (l.filter p).length≤l.length := by
  let f := fun d : Nat=>if p d=true then 1 else 0
  have h : ∀ x∈l.map f,x≤1 := by
    intro x hx
    obtain ⟨d,hd,e⟩ := sigmaMapOrigin f l hx
    apply Eq.mpr (congrArg (fun a : Nat=>a≤1) e)
    dsimp [f]
    by_cases h:p d=true
    · rw [if_pos h]
    · rw [if_neg h]; exact Nat.zero_le _
  have b := sigmaSumUpper app law (l.map f) 1 h
  exact Eq.mpr (congrArg (fun v=>v≤l.length) (sigmaFilterLengthSum p l))
    (Eq.mp (congrArg (Nat.le (sumNat (l.map f))) ((congrArg (·*1) (sigmaMapLength f l)).trans (Nat.mul_one _))) b)

theorem divisorCardBound (app : AppendLaw) (law : FoldUpperLaw) (n : Nat) : (divisorNatList n).length≤n := by
  have b := sigmaFilterLengthBound app law (fun d=>@decide (d∣n) (cleanDvdDec d n)) (List.range' 1 n)
  exact Eq.mp (congrArg (Nat.le (divisorNatList n).length) (sigmaRangeLength 1 n)) b

theorem sigmaFoldMapPowers (k : Nat) (l : List Nat) (v : Nat) :
    foldScan (fun a d=>a+Nat.pow d k) l v l.length=v+sumNat (l.map (fun d=>Nat.pow d k)) := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    exact (foldScanCons (fun w d=>w+Nat.pow d k) a l v l.length).trans
      ((ih (v+Nat.pow a k)).trans (Nat.add_assoc v (Nat.pow a k) (sumNat (l.map (fun d=>Nat.pow d k)))))

theorem sigmaPowerMono (app : AppendLaw) (law : SigmaPowerMonoLaw) (p k k' : Nat) (hp:0<p) (hk:k≤k') :
    Nat.pow p k≤Nat.pow p k' :=
  (nLeIff _ _).mp (law p k k' _ _ ((nLtIff _ _).mpr hp) ((nLeIff _ _).mpr hk) (powGraphPA app p k) (powGraphPA app p k'))

theorem sigmaPowerBaseMono (app : AppendLaw) (law : SigmaPowerBaseLaw) (p q k : Nat) (h:p≤q) :
    Nat.pow p k≤Nat.pow q k :=
  (nLeIff _ _).mp (law p q ((nLeIff _ _).mpr h) k _ _ (powGraphPA app p k) (powGraphPA app q k))

theorem sigmaPowerZeroValue (app : AppendLaw) (law : SigmaPowerZeroLaw) (p : Nat) : Nat.pow p 0=1 :=
  law p _ (powGraphPA app p 0)

theorem sigmaPowerOneValue (law : SigmaPowerExpOneLaw) (p : Nat) : Nat.pow p 1=p :=
  (powerGraphValue p 1 p (law p)).symm

theorem sigmaBaseOneValue (law : SigmaPowerOneLaw) (k : Nat) : Nat.pow 1 k=1 :=
  (powerGraphValue 1 k 1 (law k)).symm

theorem divisorSigmaMono (app : AppendLaw) (foldLaw : FoldMonoLaw) (powerLaw : SigmaPowerMonoLaw)
    (k k' n : Nat) (hk:k≤k') : divisorSigma k n≤divisorSigma k' n := by
  let l := divisorNatList n
  have bound := sigmaFoldMono app foldLaw (fun a d=>a+Nat.pow d k) (fun a d=>a+Nat.pow d k') l
    (fun i x y hi hxy=>Nat.add_le_add hxy (sigmaPowerMono app powerLaw (readNat l i) k k' (divNatPosBound (readNatMem l i hi)).1 hk))
  have e1 := (sigmaFoldMapPowers k l 0).trans (Nat.zero_add _)
  have e2 := (sigmaFoldMapPowers k' l 0).trans (Nat.zero_add _)
  exact Eq.mp (congrArg₂ Nat.le e1 e2) bound

theorem divisorSigmaUpper (app : AppendLaw) (foldLaw : FoldUpperLaw) (powerLaw : SigmaPowerBaseLaw)
    (k n : Nat) : divisorSigma k n≤Nat.pow n (k+1) := by
  let l := divisorNatList n
  let f := fun d : Nat=>Nat.pow d k
  have h : ∀ x∈l.map f,x≤Nat.pow n k := by
    intro x hx
    obtain ⟨d,hd,e⟩ := sigmaMapOrigin f l hx
    exact Eq.mpr (congrArg (fun t=>t≤Nat.pow n k) e) (sigmaPowerBaseMono app powerLaw d n k (divNatPosBound hd).2.1)
  have b := sigmaSumUpper app foldLaw (l.map f) (Nat.pow n k) h
  have p : (l.map f).length≤n := Eq.mpr (congrArg (fun t=>t≤n) (sigmaMapLength f l)) (divisorCardBound app foldLaw n)
  exact Nat.le_trans b (Eq.mp (congrArg (fun t=>(l.map f).length*Nat.pow n k≤t) (Nat.mul_comm n (Nat.pow n k)))
    (Nat.mul_le_mul_right (Nat.pow n k) p))

theorem divisorSigmaPos (app : AppendLaw) (sumLaw : SumMemberLowerLaw) (onePow : SigmaPowerOneLaw)
    (bound : DivScalarBoundsLaw) (one : OneDvdLaw) (k n : Nat) (hn:n≠0) : 0<divisorSigma k n := by
  have mem := divScalarOneMem bound one n hn
  have p := sigmaMapMember (fun d=>Nat.pow d k) mem
  have le := sigmaSumMemberLower app sumLaw _ p
  exact Eq.mp (congrArg (fun t=>0<t) (rfl : divisorSigma k n=divisorSigma k n))
    (Nat.lt_of_lt_of_le (Eq.mpr (congrArg (Nat.lt 0) (sigmaBaseOneValue onePow k)) (Nat.zero_lt_succ _)) le)

theorem sigmaMapZeroSum (app : AppendLaw) (law : SigmaPowerZeroLaw) (l : List Nat) :
    sumNat (l.map (fun d=>Nat.pow d 0))=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change Nat.pow a 0+sumNat (l.map (fun d=>Nat.pow d 0))=l.length+1
    exact (congrArg₂ Nat.add (sigmaPowerZeroValue app law a) ih).trans (Nat.add_comm 1 _)

theorem sigmaMapOneSum (law : SigmaPowerExpOneLaw) (l : List Nat) :
    sumNat (l.map (fun d=>Nat.pow d 1))=sumNat l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg₂ Nat.add (sigmaPowerOneValue law a) ih

theorem sigmaMapIdSum (l : List Nat) : sumNat (l.map id)=sumNat l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a+·) ih

def divisorPlainSum (n : Nat) : Nat := sumNat ((divisorNatList n).map id)
def properPlainSum (n : Nat) : Nat := sumNat ((properDivisorNatList n).map id)

theorem divisorListOne (one : OneDvdLaw) : divisorNatList 1=[1] := by
  change divNatFilter 1 [1]=[1]
  rw [divNatFilterStep]
  have eq : @decide ((1:Nat)∣1) (cleanDvdDec 1 1)=true := @decide_eq_true _ (cleanDvdDec 1 1) (divisorDvdValue (one 1))
  rw [eq]
  rfl

theorem divisorSigmaOne (one : OneDvdLaw) (powOne : SigmaPowerOneLaw) (k : Nat) : divisorSigma k 1=1 := by
  have e := congrArg (fun l : List Nat=>sumNat (l.map (fun d=>Nat.pow d k))) (divisorListOne one)
  exact e.trans ((Nat.add_zero _).trans (sigmaBaseOneValue powOne k))

theorem divisorSigmaTwoLower (app : AppendLaw) (foldLaw : FoldMonoLaw) (powerMono : SigmaPowerMonoLaw)
    (powerZero : SigmaPowerZeroLaw) (bound : DivScalarBoundsLaw) (one : OneDvdLaw) (self : SelfDvdLaw)
    (k n : Nat) (hn:1<n) : 2≤divisorSigma k n := by
  have hn0 := Nat.ne_of_gt (Nat.lt_trans (Nat.zero_lt_succ _) hn)
  have ha := divScalarOneMem bound one n hn0
  have hb := divScalarSelfMem bound self n hn0
  have len : 2≤(divisorNatList n).length := by
    cases e : divisorNatList n with
    | nil =>
      have h := Eq.mp (congrArg (fun l=>1∈l) e) ha
      cases h
    | cons a l =>
      cases l with
      | nil =>
        have ma := Eq.mp (congrArg (fun l=>1∈l) e) ha
        have mb := Eq.mp (congrArg (fun l=>n∈l) e) hb
        have ea : 1=a := by cases ma with
          | head => rfl
          | tail _ h => cases h
        have eb : n=a := by cases mb with
          | head => rfl
          | tail _ h => cases h
        exact False.elim (Nat.ne_of_gt hn (eb.trans ea.symm))
      | cons b l => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
  have mono := divisorSigmaMono app foldLaw powerMono 0 k n (Nat.zero_le _)
  exact Nat.le_trans (Eq.mpr (congrArg (Nat.le 2) (sigmaMapZeroSum app powerZero (divisorNatList n))) len) mono

end Peanlib.ScopeListSum


namespace Peanlib.ScopeListSum

theorem divisorRangeSnoc (a k : Nat) : List.range' a (k+1)=List.range' a k++[a+k] := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    change a::List.range' (a+1) (k+1)=(a::List.range' (a+1) k)++[a+(k+1)]
    exact congrArg (List.cons a) ((ih (a+1)).trans (congrArg (fun t=>List.range' (a+1) k++[t]) (divisorRangeUpperEq a k)))

theorem divNatFilterAppend (n : Nat) (l r : List Nat) : divNatFilter n (l++r)=divNatFilter n l++divNatFilter n r := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change divNatFilter n (a::(l++r))=divNatFilter n (a::l)++divNatFilter n r
    rw [divNatFilterStep,divNatFilterStep]
    let : Decidable (a∣n) := cleanDvdDec a n
    by_cases h:a∣n
    · have e : @decide (a∣n) (cleanDvdDec a n)=true := decide_eq_true h
      rw [e]
      exact congrArg (List.cons a) ih
    · have e : @decide (a∣n) (cleanDvdDec a n)=false := decide_eq_false h
      rw [e]
      exact ih

theorem divisorListProperAppend (self : SelfDvdLaw) (n : Nat) (hn:n≠0) :
    divisorNatList n=properDivisorNatList n++[n] := by
  cases n with
  | zero => exact False.elim (hn rfl)
  | succ n =>
    change divNatFilter n.succ (List.range' 1 (n+1))=divNatFilter n.succ (List.range' 1 n)++[n.succ]
    rw [divisorRangeSnoc,divNatFilterAppend]
    have e : 1+n=n.succ := Nat.add_comm 1 n
    have one : divNatFilter n.succ [n.succ]=[n.succ] := by
      rw [divNatFilterStep]
      have h : @decide (n.succ∣n.succ) (cleanDvdDec _ _)=true := @decide_eq_true _ (cleanDvdDec _ _) (divisorDvdValue (self n.succ))
      rw [h]
      rfl
    exact congrArg (divNatFilter n.succ (List.range' 1 n)++·) ((congrArg (fun x=>divNatFilter n.succ [x]) e).trans one)

theorem sigmaSumAppend (l r : List Nat) : sumNat (l++r)=sumNat l+sumNat r := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (congrArg (a+·) ih).trans (Nat.add_assoc _ _ _).symm

theorem divisorPlainSumProperAdd (self : SelfDvdLaw) (n : Nat) : divisorPlainSum n=properPlainSum n+n := by
  by_cases hn:n=0
  · subst n; rfl
  · exact (sigmaMapIdSum (divisorNatList n)).trans ((congrArg sumNat (divisorListProperAppend self n hn)).trans
      ((sigmaSumAppend (properDivisorNatList n) [n]).trans (congrArg₂ Nat.add (sigmaMapIdSum (properDivisorNatList n)).symm (Nat.add_zero n))))

abbrev cleanPerfect (n : Nat) := properPlainSum n=n ∧ 0<n

theorem twoMulValue (n : Nat) : 2*n=n+n :=
  (Nat.succ_mul 1 n).trans (congrArg (·+n) (Nat.one_mul n))

end Peanlib.ScopeListSum


namespace Peanlib.ScopeListSum

theorem finiteGetMem {α : Type} (l : List α) (i : Fin l.length) : l.get i∈l := by
  induction l with
  | nil => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih =>
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => exact List.Mem.head _
    | succ i => exact List.Mem.tail a (ih ⟨i,Nat.lt_of_succ_lt_succ hi⟩)

theorem pairwiseFiniteGet {α : Type} {R : α→α→Prop} {l : List α} (h : l.Pairwise R) :
    ∀ (i j : Fin l.length), i.val<j.val→R (l.get i) (l.get j) := by
  induction h with
  | nil => intro i j h; exact False.elim (Nat.not_lt_zero _ i.isLt)
  | @cons a l rel hs ih =>
    intro i j hij
    obtain ⟨i,hi⟩ := i
    obtain ⟨j,hj⟩ := j
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (Nat.lt_irrefl _ hij)
      | succ j => exact rel _ (finiteGetMem l ⟨j,Nat.lt_of_succ_lt_succ hj⟩)
    | succ i =>
      cases j with
      | zero => exact False.elim (Nat.not_lt_zero _ hij)
      | succ j => exact ih ⟨i,Nat.lt_of_succ_lt_succ hi⟩ ⟨j,Nat.lt_of_succ_lt_succ hj⟩ (Nat.lt_of_succ_lt_succ hij)

theorem genericMapOrigin {α β : Type} (f : α→β) (l : List α) (p : β) (h:p∈l.map f) :
    ∃ a,a∈l ∧ p=f a := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | head => exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ hm =>
      obtain ⟨x,hx,e⟩ := ih hm
      exact ⟨x,List.Mem.tail a hx,e⟩

theorem genericMapMember {α β : Type} (f : α→β) {l : List α} {p : α} (h:p∈l) : f p∈l.map f := by
  induction h with
  | head => exact List.Mem.head _
  | tail a hm ih => exact List.Mem.tail (f a) ih

theorem pairwiseMapValue {α β : Type} {R : β→β→Prop} (f : α→β) {l : List α}
    (h : l.Pairwise (fun a b=>R (f a) (f b))) : (l.map f).Pairwise R := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a l rel hs ih =>
    apply List.Pairwise.cons
    · intro b hb
      obtain ⟨x,hx,e⟩ := genericMapOrigin f l b hb
      exact Eq.mpr (congrArg (R (f a)) e) (rel x hx)
    · exact ih

theorem genericAppendLeft {α : Type} {l : List α} (r : List α) {x : α} (h:x∈l) : x∈l++r := by
  induction h with
  | head => exact List.Mem.head _
  | tail a h ih => exact List.Mem.tail a ih

theorem genericAppendRight {α : Type} (l : List α) {r : List α} {x : α} (h:x∈r) : x∈l++r := by
  induction l with
  | nil => exact h
  | cons a l ih => exact List.Mem.tail a ih

theorem genericAppendCases {α : Type} {l r : List α} {p : α} (h:p∈l++r) : p∈l∨p∈r := by
  induction l with
  | nil => exact Or.inr h
  | cons a l ih =>
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h =>
      cases ih h with
      | inl ht => exact Or.inl (List.Mem.tail a ht)
      | inr ht => exact Or.inr ht

theorem genericConsCases {α : Type} {a p : α} {l : List α} (h:p∈a::l) : p=a∨p∈l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h => exact Or.inr h

theorem pairAppendAssoc {α : Type} (l r s : List α) : (l++r)++s=l++(r++s) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem pairReverseAuxAppend {α : Type} (l r : List α) : l.reverseAux r=l.reverseAux []++r := by
  induction l generalizing r with
  | nil => rfl
  | cons a l ih =>
    change l.reverseAux (a::r)=l.reverseAux [a]++r
    exact (ih (a::r)).trans ((pairAppendAssoc (l.reverseAux []) [a] r).symm.trans
      (congrArg (fun t=>t++r) (ih [a]).symm))

theorem pairReverseCons {α : Type} (a : α) (l : List α) : (a::l).reverse=l.reverse++[a] :=
  pairReverseAuxAppend l [a]

theorem genericReverseMem {α : Type} (p : α) (l : List α) : p∈l.reverse ↔ p∈l := by
  induction l with
  | nil => exact Iff.rfl
  | cons a l ih =>
    rw [pairReverseCons]
    constructor
    · intro h
      cases genericAppendCases h with
      | inl h => exact List.Mem.tail a (ih.mp h)
      | inr h =>
        cases h with
        | head => exact List.Mem.head _
        | tail _ h => cases h
    · intro h
      cases h with
      | head => exact genericAppendRight l.reverse (List.Mem.head [])
      | tail _ h => exact genericAppendLeft [a] (ih.mpr h)

theorem pairwiseAppendLast {α : Type} {R : α→α→Prop} {l : List α} (a : α)
    (h : l.Pairwise R) (all : ∀ x∈l,R x a) : (l++[a]).Pairwise R := by
  induction h with
  | nil => exact List.Pairwise.cons (fun _ h=>nomatch h) List.Pairwise.nil
  | @cons b l rel hs ih =>
    apply List.Pairwise.cons
    · intro x hm
      cases genericAppendCases hm with
      | inl hm => exact rel x hm
      | inr hm =>
        cases hm with
        | head => exact all b (List.Mem.head _)
        | tail _ hm => cases hm
    · exact ih (fun x hx=>all x (List.Mem.tail b hx))

theorem pairwiseReverseValue {α : Type} {R : α→α→Prop} {l : List α} (h : l.Pairwise R) :
    l.reverse.Pairwise (fun a b=>R b a) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a l rel hs ih =>
    rw [pairReverseCons]
    exact pairwiseAppendLast a ih (fun x hx=>rel x ((genericReverseMem x l).mp hx))

theorem pairwiseConsData {α : Type} {R : α→α→Prop} {a : α} {l : List α} (h : (a::l).Pairwise R) :
    (∀ x∈l,R a x) ∧ l.Pairwise R := by
  cases h with
  | cons rel hs => exact ⟨rel,hs⟩

theorem descendingPairsExt (l r : List DivPair)
    (hl : l.Pairwise (fun a b=>b.1<a.1)) (hr : r.Pairwise (fun a b=>b.1<a.1))
    (h : ∀ p : DivPair,p∈l↔p∈r) : l=r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => exact False.elim (by have e := (h b).mpr (List.Mem.head _); cases e)
  | cons a l ih =>
    cases r with
    | nil => exact False.elim (by have e := (h a).mp (List.Mem.head _); cases e)
    | cons b r =>
      have la := pairwiseConsData hl
      have rb := pairwiseConsData hr
      have ab := (h a).mp (List.Mem.head _)
      have ba := (h b).mpr (List.Mem.head _)
      have e : a=b := by
        let : Decidable (a=b) := pairEqDecision a b
        apply Decidable.byContradiction
        intro ne
        have al : a∈r := (genericConsCases ab).elim (fun e=>False.elim (ne e)) id
        have bl : b∈l := (genericConsCases ba).elim (fun e=>False.elim (ne e.symm)) id
        exact Nat.not_lt_of_ge (Nat.le_of_lt (la.1 b bl)) (rb.1 a al)
      subst b
      apply congrArg (List.cons a)
      apply ih r la.2 rb.2
      intro p
      constructor
      · intro hp
        have hm := (h p).mp (List.Mem.tail a hp)
        cases genericConsCases hm with
        | inl e => exact False.elim (Nat.ne_of_lt (la.1 p hp) (congrArg Prod.fst e))
        | inr ht => exact ht
      · intro hp
        have hm := (h p).mpr (List.Mem.tail a hp)
        cases genericConsCases hm with
        | inl e => exact False.elim (Nat.ne_of_lt (rb.1 p hp) (congrArg Prod.fst e))
        | inr ht => exact ht

theorem divisorPairReverseIdentity (strict : DivPairStrictLaw) (bounds : DivPairBoundsLaw)
    (active : DivPairActiveLaw) (order : DivPairReverseLaw) (swapLaw : DivPairSwapLaw) (n : Nat) :
    (divisorPairList n).reverse=(divisorPairList n).map Prod.swap := by
  apply descendingPairsExt
  · exact pairwiseReverseValue (divisorPairFirstStrict strict n)
  · exact pairwiseMapValue Prod.swap (divisorPairSecondStrict strict active order n)
  · intro p
    constructor
    · intro h
      have hm := (divisorPairSwapMem bounds active swapLaw n p).mpr ((genericReverseMem p _).mp h)
      have ht := genericMapMember Prod.swap hm
      cases p; exact ht
    · intro h
      obtain ⟨a,ha,e⟩ := genericMapOrigin Prod.swap _ p h
      subst p
      exact (genericReverseMem a.swap _).mpr ((divisorPairSwapMem bounds active swapLaw n a).mpr ha)

end Peanlib.ScopeListSum


namespace Peanlib.ScopeListSum

abbrev QuotProductLaw := ∀ d n q : Nat,DvdGraphPA d n→QGraphPA n d q→d*q=n

theorem divisorFilterPairMap (law : QuotProductLaw) (n : Nat) (l : List Nat) :
    divisorFilter n l=(divNatFilter n l).map (fun d=>(d,n/d)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [divisorFilterStep,divNatFilterStep]
    let : Decidable (a∣n) := cleanDvdDec a n
    by_cases h:a∣n
    · have prod := law a n (n/a) (divisorDvdGraph h) (divisorQuotGraph n a)
      have e : @decide (a∣n) (cleanDvdDec a n)=true := decide_eq_true h
      rw [if_pos prod,e]
      exact congrArg (List.cons (a,n/a)) ih
    · have prod : a*(n/a)≠n := fun e=>h ⟨n/a,e.symm⟩
      have e : @decide (a∣n) (cleanDvdDec a n)=false := decide_eq_false h
      rw [if_neg prod,e]
      exact ih

theorem divisorPairMapEq (law : QuotProductLaw) (n : Nat) :
    divisorPairList n=(divisorNatList n).map (fun d=>(d,n/d)) :=
  divisorFilterPairMap law n (List.range' 1 n)

theorem sigmaMapComp {α β γ : Type} (f : α→β) (g : β→γ) (l : List α) :
    (l.map f).map g=l.map (fun a=>g (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (g (f a))) ih

theorem sigmaMapId {α : Type} (l : List α) : l.map id=l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem sigmaMapAppend {α β : Type} (f : α→β) (l r : List α) : (l++r).map f=l.map f++r.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (f a)) ih

theorem sigmaMapReverse {α β : Type} (f : α→β) (l : List α) : l.reverse.map f=(l.map f).reverse := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [pairReverseCons,sigmaMapAppend]
    change l.reverse.map f++[f a]=((f a)::l.map f).reverse
    rw [pairReverseCons]
    exact congrArg (·++[f a]) ih

theorem divisorPairFstProjection (law : QuotProductLaw) (n : Nat) :
    (divisorPairList n).map Prod.fst=divisorNatList n :=
  (congrArg (List.map Prod.fst) (divisorPairMapEq law n)).trans
    ((sigmaMapComp (fun d : Nat=>(d,n/d)) Prod.fst (divisorNatList n)).trans (sigmaMapId _))

theorem divisorPairSwapFstProjection (law : QuotProductLaw) (n : Nat) :
    ((divisorPairList n).map Prod.swap).map Prod.fst=(divisorNatList n).map (fun d=>n/d) := by
  have e := congrArg (fun l : List DivPair=>(l.map Prod.swap).map Prod.fst) (divisorPairMapEq law n)
  exact e.trans ((congrArg (List.map Prod.fst) (sigmaMapComp (fun d : Nat=>(d,n/d)) Prod.swap (divisorNatList n))).trans
    (sigmaMapComp (fun d : Nat=>(n/d,d)) Prod.fst (divisorNatList n)))

theorem divisorComplementReverse (strict : DivPairStrictLaw) (bounds : DivPairBoundsLaw)
    (active : DivPairActiveLaw) (order : DivPairReverseLaw) (swapLaw : DivPairSwapLaw) (law : QuotProductLaw) (n : Nat) :
    (divisorNatList n).reverse=(divisorNatList n).map (fun d=>n/d) := by
  have a := congrArg List.reverse (divisorPairFstProjection law n)
  exact a.symm.trans ((sigmaMapReverse Prod.fst (divisorPairList n)).symm.trans
    ((congrArg (List.map Prod.fst) (divisorPairReverseIdentity strict bounds active order swapLaw n)).trans (divisorPairSwapFstProjection law n)))

theorem sigmaSumReverse (l : List Nat) : sumNat l.reverse=sumNat l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [pairReverseCons,sigmaSumAppend]
    change sumNat l.reverse+(a+0)=a+sumNat l
    exact (congrArg₂ Nat.add ih (Nat.add_zero a)).trans (Nat.add_comm _ a)

theorem divisorSigmaComplement (strict : DivPairStrictLaw) (bounds : DivPairBoundsLaw)
    (active : DivPairActiveLaw) (order : DivPairReverseLaw) (swapLaw : DivPairSwapLaw) (law : QuotProductLaw) (k n : Nat) :
    divisorSigma k n=sumNat ((divisorNatList n).map (fun d=>Nat.pow (n/d) k)) := by
  let l := divisorNatList n
  let f := fun d : Nat=>Nat.pow d k
  have e := divisorComplementReverse strict bounds active order swapLaw law n
  exact (sigmaSumReverse (l.map f)).symm.trans
    ((congrArg sumNat (sigmaMapReverse f l).symm).trans
      ((congrArg (fun r=>sumNat (r.map f)) e).trans
        (congrArg sumNat (sigmaMapComp (fun d : Nat=>n/d) f l))))

theorem twoDistinctListLength (l : List Nat) (a b : Nat) (ha:a∈l) (hb:b∈l) (hne:a≠b) : 2≤l.length := by
  cases l with
  | nil => cases ha
  | cons c l =>
    cases l with
    | nil =>
      have ea : a=c := by cases ha with
        | head => rfl
        | tail _ h => cases h
      have eb : b=c := by cases hb with
        | head => rfl
        | tail _ h => cases h
      exact False.elim (hne (ea.trans eb.symm))
    | cons d l => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem divisorCardOneIff (bounds : DivScalarBoundsLaw) (one : OneDvdLaw) (self : SelfDvdLaw) (n : Nat) :
    (divisorNatList n).length=1 ↔ n=1 := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro ne
    have n0 : n≠0 := by intro e; subst n; exact Nat.noConfusion h
    have len := twoDistinctListLength (divisorNatList n) n 1 (divScalarSelfMem bounds self n n0) (divScalarOneMem bounds one n n0) ne
    exact Nat.not_le_of_gt (show 1<2 from Nat.lt_succ_self _) (Eq.mp (congrArg (Nat.le 2) h) len)
  · intro h; subst n; exact congrArg List.length (divisorListOne one)

def divisorSup (n : Nat) : Nat := ((divisorNatList n).map id).foldr Nat.max 0

theorem sigmaMaxEqLeftOfNotLe (a b : Nat) (h : ¬ a≤b) : Nat.max a b=a := by
  change (if a≤b then b else a)=a
  exact if_neg h

theorem maxFoldUpper (l : List Nat) (n : Nat) (h : ∀ d∈l,d≤n) : l.foldr Nat.max 0≤n := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    change max a (l.foldr Nat.max 0)≤n
    have v := ih (fun d hd=>h d (List.Mem.tail a hd))
    by_cases e:a≤l.foldr Nat.max 0
    · exact Eq.mpr (congrArg (fun t=>t≤n) (Nat.max_eq_right e)) v
    · exact Eq.mpr (congrArg (fun t=>t≤n) (sigmaMaxEqLeftOfNotLe _ _ e)) (h a (List.Mem.head _))

theorem maxFoldMember {l : List Nat} {d : Nat} (h:d∈l) : d≤l.foldr Nat.max 0 := by
  induction h with
  | head l =>
    change d≤max d (l.foldr Nat.max 0)
    by_cases e:d≤l.foldr Nat.max 0
    · exact Eq.mpr (congrArg (Nat.le d) (Nat.max_eq_right e)) e
    · exact Eq.mpr (congrArg (Nat.le d) (sigmaMaxEqLeftOfNotLe _ _ e)) (Nat.le_refl _)
  | @tail a l h ih =>
    change d≤max a (l.foldr Nat.max 0)
    by_cases e:a≤l.foldr Nat.max 0
    · exact Eq.mpr (congrArg (Nat.le d) (Nat.max_eq_right e)) ih
    · have upper := Nat.le_of_not_ge e
      exact Eq.mpr (congrArg (Nat.le d) (sigmaMaxEqLeftOfNotLe _ _ e)) (Nat.le_trans ih upper)

theorem divisorSupValue (bounds : DivScalarBoundsLaw) (self : SelfDvdLaw) (n : Nat) : divisorSup n=n := by
  unfold divisorSup
  apply Nat.le_antisymm
  · apply maxFoldUpper
    intro d hm
    obtain ⟨x,hx,e⟩ := sigmaMapOrigin id _ hm
    exact Eq.mpr (congrArg (fun t=>t≤n) e) (divNatPosBound hx).2.1
  · by_cases hn:n=0
    · subst n; exact Nat.zero_le _
    · exact maxFoldMember (sigmaMapMember id (divScalarSelfMem bounds self n hn))

end Peanlib.ScopeListSum


set_option linter.style.haveILetI false
local instance (priority := 2000) : HPow Nat Nat Nat := ⟨Nat.pow⟩



/- Lemmas used for comparing an exported theorem to a familiar Lean
   statement. There is no import of Mathlib and no reference to a theorem
   being ported. The independent PA derivation needs none of this file. -/
namespace Peanlib.Compare
set_option genInjectivity false

def delta (x y : Nat) : Nat := x - y + (y - x)
def below (a b : Nat) : Prop := ∃ k : Nat, a + k = b
def gap (a b z : Nat) : Prop := (a + z = b → False) → b + z = a

theorem leIff (x y : Nat) : below x y ↔ x ≤ y :=
  ⟨fun ⟨_, e⟩ => Nat.le.intro e, Nat.le.dest⟩

theorem ltIff (x y : Nat) : below x.succ y ↔ x < y :=
  leIff _ _

theorem dvdIff (x y : Nat) : (∃ z : Nat, x * z = y) ↔ x ∣ y :=
  ⟨fun ⟨z,e⟩ => ⟨z,e.symm⟩, fun ⟨z,e⟩ => ⟨z,e.symm⟩⟩

theorem biIff {P Q R S : Prop} (h : P ↔ R) (k : Q ↔ S) :
    ((P → Q) ∧ (Q → P)) ↔ (R ↔ S) :=
  ⟨fun f => ⟨(imp_congr h k).mp f.1, (imp_congr k h).mp f.2⟩,
   fun f => ⟨(imp_congr h k).mpr f.mp, (imp_congr k h).mpr f.mpr⟩⟩

theorem orIff (em : ∀ P : Prop, P ∨ ¬P) {P Q R S : Prop} (h : P ↔ R) (k : Q ↔ S) :
    ((P → False) → Q) ↔ (R ∨ S) :=
  ⟨fun f => (em P).elim (fun p => .inl (h.mp p)) (fun n => .inr (k.mp (f n))),
   fun f n => f.elim (fun r => False.elim (n (h.mpr r))) k.mpr⟩

-- Prove these calculations from the recursion equations to avoid
-- importing extensionality through simplification lemmas.
theorem subZero {x y : Nat} (h : x ≤ y) : x - y = 0 := by
  induction x generalizing y with
  | zero => exact Nat.zero_sub _
  | succ x ih =>
    cases y with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ y => exact (Nat.succ_sub_succ x y).trans (ih (Nat.le_of_succ_le_succ h))

theorem undo (x z : Nat) : x + z - x = z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih =>
    exact (congrArg (fun a => a - x.succ) (Nat.succ_add x z)).trans
      ((Nat.succ_sub_succ (x + z) x).trans ih)

theorem readSub {x y z : Nat} (h : x + z = y) : z = y - x :=
  (undo x z).symm.trans (congrArg (fun a => a - x) h)

theorem addSub {x y : Nat} (h : x ≤ y) : x + (y - x) = y :=
  let ⟨_,h⟩ := Nat.le.dest h
  (congrArg (fun a => x + a) (readSub h)).symm.trans h

theorem subIff (x y z : Nat) :
    ((below y x → y + z = x) ∧ (below x y → z = 0)) ↔ z = x - y := by
  constructor
  · intro h
    exact (Nat.le_total y x).elim
      (fun g => readSub (h.1 (Nat.le.dest g)))
      (fun g => (h.2 (Nat.le.dest g)).trans (subZero g).symm)
  · intro h
    subst z
    exact ⟨fun g => addSub ((leIff _ _).mp g), fun g => subZero ((leIff _ _).mp g)⟩

theorem distIff (x y z : Nat) : gap x y z ↔ z = delta x y := by
  constructor
  · intro h
    by_cases f : x + z = y
    · have e := subZero (Nat.le.intro f)
      exact (readSub f).trans ((Nat.zero_add _).symm.trans
        (congrArg (fun a => a + (y - x)) e.symm))
    · have g := h f
      exact (readSub g).trans (congrArg (fun a => (x - y) + a) (subZero (Nat.le.intro g)).symm)
  · intro h
    subst z
    intro f
    cases Nat.le_total x y with
    | inl le =>
      have e : delta x y = y - x :=
        (congrArg (fun a => a + (y - x)) (subZero le)).trans (Nat.zero_add _)
      exact False.elim (f ((congrArg (fun a => x + a) e).trans (addSub le)))
    | inr le =>
      have e : delta x y = x - y := congrArg (fun a => (x - y) + a) (subZero le)
      exact (congrArg (fun a => y + a) e).trans (addSub le)

theorem minRight {x y : Nat} (g : y ≤ x) : min x y = y := by
  by_cases h : x ≤ y
  · exact (Nat.min_eq_left h).trans (Nat.le_antisymm h g)
  · exact if_neg h

theorem maxLeft {x y : Nat} (g : y ≤ x) : max x y = x := by
  by_cases h : x ≤ y
  · exact (Nat.max_eq_right h).trans (Nat.le_antisymm g h)
  · exact if_neg h

theorem minIff (x y z : Nat) :
    ((below x y → z = x) ∧ (below y x → z = y)) ↔ z = min x y := by
  constructor
  · intro h
    exact (Nat.le_total x y).elim
      (fun g => (h.1 (Nat.le.dest g)).trans (Nat.min_eq_left g).symm)
      (fun g => (h.2 (Nat.le.dest g)).trans (minRight g).symm)
  · intro h
    exact ⟨fun g => h.trans (Nat.min_eq_left ((leIff _ _).mp g)),
           fun g => h.trans (minRight ((leIff _ _).mp g))⟩

theorem maxIff (x y z : Nat) :
    ((below x y → z = y) ∧ (below y x → z = x)) ↔ z = max x y := by
  constructor
  · intro h
    exact (Nat.le_total x y).elim
      (fun g => (h.1 (Nat.le.dest g)).trans (Nat.max_eq_right g).symm)
      (fun g => (h.2 (Nat.le.dest g)).trans (maxLeft g).symm)
  · intro h
    exact ⟨fun g => h.trans (Nat.max_eq_right ((leIff _ _).mp g)),
           fun g => h.trans (maxLeft ((leIff _ _).mp g))⟩

-- These statements use the unconditional negative export. Recover only
-- the specific decidable facts needed for this arithmetic fragment.
def nle (x y : Nat) : Prop := (∀ k : Nat, x + k = y → False) → False

theorem nleIff (x y : Nat) : nle x y ↔ x ≤ y :=
  ⟨fun h => Decidable.byContradiction (fun bad => h (fun _ e => bad (Nat.le.intro e))),
   fun h bad => let ⟨k,e⟩ := Nat.le.dest h; bad k e⟩

theorem nltIff (x y : Nat) : nle x.succ y ↔ x < y := nleIff _ _

theorem nside (x y a b c d : Nat) :
    (((nle x y → a = b) → (nle y x → c = d) → False) → False) ↔
      ((below x y → a = b) ∧ (below y x → c = d)) := by
  have xy := (nleIff x y).trans (leIff x y).symm
  have yx := (nleIff y x).trans (leIff y x).symm
  exact ⟨fun k => ⟨fun h => Decidable.byContradiction (fun f => k (fun p _ => f (p (xy.mpr h)))),
                    fun h => Decidable.byContradiction (fun f => k (fun _ q => f (q (yx.mpr h))))⟩,
         fun k f => f (fun h => k.1 (xy.mp h)) (fun h => k.2 (yx.mp h))⟩

theorem nsubIff (x y z : Nat) :
    (((nle y x → y + z = x) → (nle x y → z = 0) → False) → False) ↔ z = x - y :=
  (nside _ _ _ _ _ _).trans (subIff x y z)

theorem nminIff (x y z : Nat) :
    (((nle x y → z = x) → (nle y x → z = y) → False) → False) ↔ z = min x y :=
  (nside _ _ _ _ _ _).trans (minIff x y z)

theorem nmaxIff (x y z : Nat) :
    (((nle x y → z = y) → (nle y x → z = x) → False) → False) ↔ z = max x y :=
  (nside _ _ _ _ _ _).trans (maxIff x y z)

-- Quotients and remainders. The fuel arguments in the two Lean
-- definitions decrease in lockstep, so we can reason about both at once.
theorem splitFuel (m : Nat) (hm : 0 < m) (fuel n : Nat) (hn : n < fuel) :
    m * Nat.div.go m hm fuel n hn + Nat.modCore.go m hm fuel n hn = n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go, Nat.modCore.go]
    by_cases h : m ≤ n
    · rw [dif_pos h, dif_pos h, Nat.mul_succ, Nat.add_comm (_ * _), Nat.add_assoc]
      exact (congrArg (fun r => m + r) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h, dif_neg h]
      exact Nat.zero_add _

theorem splitCore {m : Nat} (hm : 0 < m) (n : Nat) :
    m * (n / m) + Nat.modCore n m = n := by
  change m * Nat.div n m + Nat.modCore n m = n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm, dif_pos hm]
  exact splitFuel m hm _ n _

theorem remSmall {m n : Nat} (h : n < m) : Nat.modCore n m = n := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm, Nat.modCore.go, dif_neg (Nat.not_le_of_lt h)]

theorem splitNat {m : Nat} (hm : 0 < m) (n : Nat) :
    m * (n / m) + n % m = n := by
  have e : n % m = Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m ≤ n.succ then Nat.modCore n.succ m else n.succ) = _
      by_cases h : m ≤ n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (fun r => m * (n / m) + r) e).trans (splitCore hm n)

theorem byZero (n : Nat) : n / 0 = 0 := by
  change Nat.div n 0 = _
  unfold Nat.div
  exact dif_neg (Nat.not_lt_zero _)

theorem modZero (n : Nat) : n % 0 = n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if 0 ≤ n.succ then Nat.modCore n.succ 0 else n.succ) = n.succ
    unfold Nat.modCore
    rw [if_pos (Nat.zero_le _), dif_neg (Nat.not_lt_zero _)]

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) :
    m * a + r < m * b + s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m * a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r < m) (hs : s < m)
    (he : m * a + r = m * b + s) : a = b ∧ r = s := by
  have eq : a = b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (smaller h hs))
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (smaller h hr))
  subst b
  exact ⟨rfl,(readSub he).trans (undo _ _)⟩
-- Decide divisibility via the remainder, without an axiom-dependent
-- decision instance. The zero-divisor case is included.
theorem dvdMod (m n : Nat) : m ∣ n ↔ n % m = 0 := by
  constructor
  · rintro ⟨q,hq⟩
    cases m with
    | zero => exact (modZero n).trans (hq.trans (Nat.zero_mul q))
    | succ m =>
      have h := Nat.succ_pos m
      exact (splitUnique (Nat.mod_lt n h) h ((splitNat h n).trans hq)).2
  · intro e
    cases m with
    | zero => exact ⟨0,(modZero n).symm.trans e⟩
    | succ m =>
      exact ⟨n / m.succ,(splitNat (Nat.succ_pos m) n).symm.trans (congrArg (_ + ·) e)⟩

class Stable (P : Prop) : Prop where
  take : (¬¬P) → P

instance eqStable (a b : Nat) : Stable (a = b) := ⟨Decidable.byContradiction⟩
instance ltStable (a b : Nat) : Stable (a < b) := ⟨Decidable.byContradiction⟩
instance leStable (a b : Nat) : Stable (a ≤ b) := ⟨Decidable.byContradiction⟩
instance notStable (p : Prop) : Stable (¬p) := ⟨fun h p => h (fun no => no p)⟩
instance falseStable : Stable False := ⟨fun h => h id⟩
instance dvdStable (a b : Nat) : Stable (a ∣ b) :=
  ⟨fun h => (dvdMod a b).mpr (Decidable.byContradiction fun k => h (fun p => k ((dvdMod _ _).mp p)))⟩
instance impStable {P Q : Prop} [Stable Q] : Stable (P → Q) :=
  ⟨fun h p => Stable.take fun f => h (fun k => f (k p))⟩
instance allStable {P : Nat → Prop} [∀ n, Stable (P n)] : Stable (∀ n, P n) :=
  ⟨fun h n => Stable.take fun f => h (fun k => f (k n))⟩
instance andStable {P Q : Prop} [Stable P] [Stable Q] : Stable (P ∧ Q) :=
  ⟨fun h => ⟨Stable.take fun f => h fun t => f t.1, Stable.take fun f => h fun t => f t.2⟩⟩
instance iffStable {P Q : Prop} [Stable P] [Stable Q] : Stable (P ↔ Q) :=
  ⟨fun h => ⟨fun p => Stable.take fun f => h fun t => f (t.mp p),
              fun q => Stable.take fun f => h fun t => f (t.mpr q)⟩⟩

theorem nDvdIff (a b : Nat) :
    ((∀ k : Nat, a * k = b → False) → False) ↔ a ∣ b :=
  ⟨fun k => Stable.take (fun f => k fun t h => f ⟨t,h.symm⟩),
   fun ⟨t,h⟩ k => k t h.symm⟩

theorem nAndIff {P Q R S : Prop} [Stable R] [Stable S] (a : P ↔ R) (b : Q ↔ S) :
    ((P → Q → False) → False) ↔ R ∧ S :=
  ⟨fun h => ⟨Stable.take fun k => h fun p _ => k (a.mp p),
             Stable.take fun k => h fun _ q => k (b.mp q)⟩,
   fun h k => k (a.mpr h.1) (b.mpr h.2)⟩

theorem nBiIff {P Q R S : Prop} [Stable R] [Stable S] (a : P ↔ R) (b : Q ↔ S) :
    (((P → Q) → (Q → P) → False) → False) ↔ (R ↔ S) :=
  (nAndIff (imp_congr a b) (imp_congr b a)).trans
    ⟨fun ⟨r,s⟩ => ⟨r,s⟩,fun h => ⟨h.mp,h.mpr⟩⟩

class Splits (P : Prop) : Prop where
  split : P ∨ ¬P

instance splitEq (a b : Nat) : Splits (a = b) := ⟨Decidable.em _⟩
instance splitLt (a b : Nat) : Splits (a < b) := ⟨Decidable.em _⟩
instance splitLe (a b : Nat) : Splits (a ≤ b) := ⟨Decidable.em _⟩
instance splitDvd (a b : Nat) : Splits (a ∣ b) :=
  ⟨(Decidable.em (b % a = 0)).elim
    (fun e => Or.inl ((dvdMod a b).mpr e))
    (fun e => Or.inr (fun h => e ((dvdMod a b).mp h)))⟩
instance orStable {P Q : Prop} [Splits P] [Stable Q] : Stable (P ∨ Q) :=
  ⟨fun h => Splits.split.elim Or.inl
    (fun f => Or.inr (Stable.take fun k => h (fun x => x.elim f k)))⟩

theorem nOrIff {P Q R S : Prop} [Splits R] (a : P ↔ R) (b : Q ↔ S) :
    ((P → False) → Q) ↔ (R ∨ S) :=
  ⟨fun h => Splits.split.elim Or.inl (fun e => Or.inr (b.mp (h fun p => e (a.mp p)))),
   fun h f => h.elim (fun r => False.elim (f (a.mpr r))) b.mpr⟩

theorem shifted {m : Nat} (h : 0 < m) (n u : Nat) :
    m * (u + n / m) + n % m = n + m * u :=
  (congrArg (· + n % m) (Nat.mul_add m u (n / m))).trans
    ((Nat.add_assoc _ _ _).trans ((congrArg (m*u + ·) (splitNat h n)).trans (Nat.add_comm _ _)))

theorem readBalanced {m a b u v : Nat} (h : a + m * u = b + m * v) :
    a % m = b % m := by
  cases m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul] at h
    exact (modZero a).trans (h.trans (modZero b).symm)
  | succ m =>
    have p := Nat.succ_pos m
    exact (splitUnique (Nat.mod_lt a p) (Nat.mod_lt b p)
      ((shifted p a u).trans (h.trans (shifted p b v).symm))).2

theorem writeBalanced {m a b : Nat} (h : a % m = b % m) :
    a + m * (b / m) = b + m * (a / m) := by
  cases m with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul]
    exact (modZero a).symm.trans (h.trans (modZero b))
  | succ m =>
    have p := Nat.succ_pos m
    rw [← shifted p a, ← shifted p b, Nat.add_comm (b / m.succ), h]

abbrev sameMod (m a b : Nat) := a % m = b % m

theorem nModEqIff (m a b : Nat) :
    ((∀ u : Nat, ((∀ v : Nat, a + m * u = b + m * v → False) → False) → False) → False)
       ↔ a % m = b % m :=
  ⟨fun h => Decidable.byContradiction (fun bad => h fun _ k => k fun _ e => bad (readBalanced e)),
   fun e bad => bad (b / m) (fun k => k (a / m) (writeBalanced e))⟩

def nRem (a m r : Nat) : Prop :=
  ((m = 0 → r = a) →
    (nle 1 m → ((nle r.succ m → ((∀ q : Nat, m * q + r = a → False) → False) → False) → False)) →
    False) → False

theorem nmodIff (a m r : Nat) : nRem a m r ↔ r = a % m := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro hz hp
    cases m with
    | zero => exact bad ((hz rfl).trans (modZero a).symm)
    | succ m =>
      have p := Nat.succ_pos m
      apply hp ((nltIff _ _).mpr p)
      intro hr ex
      apply ex
      intro q e
      exact bad (splitUnique ((nltIff _ _).mp hr) (Nat.mod_lt a p) (e.trans (splitNat p a).symm)).2
  · intro h
    subst r
    intro k
    apply k
    · intro e; subst m; exact modZero a
    · intro hm deny
      have p := (nltIff 0 m).mp hm
      exact deny ((nltIff _ _).mpr (Nat.mod_lt a p)) (fun no => no (a / m) (splitNat p a))

def nQuot (a m q : Nat) : Prop :=
  ((m = 0 → q = 0) →
    (nle 1 m → ((∀ r : Nat, ((nle r.succ m → m * q + r = a → False) → False) → False) → False)) →
    False) → False

theorem ndivIff (a m q : Nat) : nQuot a m q ↔ q = a / m := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro hz hp
    cases m with
    | zero => exact bad ((hz rfl).trans (byZero a).symm)
    | succ m =>
      have p := Nat.succ_pos m
      apply hp ((nltIff _ _).mpr p)
      intro r hr
      apply hr
      intro lt e
      exact bad (splitUnique ((nltIff _ _).mp lt) (Nat.mod_lt a p) (e.trans (splitNat p a).symm)).1
  · intro h
    subst q
    intro k
    apply k
    · intro e; subst m; exact byZero a
    · intro hm deny
      have p := (nltIff 0 m).mp hm
      exact deny (a % m) (fun no => no ((nltIff _ _).mpr (Nat.mod_lt a p)) (splitNat p a))
-- Only recover an existential when its specific witness problem is
-- stable. An arbitrary double negated existential is insufficient.
theorem nExistsIff {P Q : Nat → Prop} [Stable (∃ n, Q n)] (h : ∀ n, P n ↔ Q n) :
    ((∀ n, P n → False) → False) ↔ ∃ n, Q n :=
  ⟨fun f => Stable.take fun no => f fun n p => no ⟨n,(h n).mp p⟩,
   fun ⟨n,q⟩ f => f n ((h n).mpr q)⟩

instance stableAddMul (a b c : Nat) : Stable (∃ n : Nat, c = b + a * n) :=
  ⟨fun h => by
    have le : b ≤ c := Stable.take (fun no => h (fun ⟨_,e⟩ => no (Nat.le.intro e.symm)))
    have dv : a ∣ c - b :=
      Stable.take (fun no => h (fun ⟨n,e⟩ => no ⟨n,(readSub e.symm).symm⟩))
    obtain ⟨n,t⟩ := dv
    exact ⟨n, (addSub le).symm.trans (congrArg (b + ·) t)⟩⟩
-- Parity can be decided by division even in the absence of a general
-- witness extraction principle.
abbrev twiceNat (a : Nat) := ∃ k : Nat, a = k + k

theorem double (n : Nat) : 2 * n = n + n := by
  rw [Nat.mul_comm, Nat.mul_succ, Nat.mul_succ, Nat.mul_zero, Nat.zero_add]

theorem evenDvd (n : Nat) : twiceNat n ↔ 2 ∣ n :=
  ⟨fun ⟨k,h⟩ => ⟨k,h.trans (double k).symm⟩,
   fun ⟨k,h⟩ => ⟨k,h.trans (double k)⟩⟩

instance splitEven (a : Nat) : Splits (twiceNat a) :=
  ⟨(Splits.split (P := 2 ∣ a)).elim
    (fun h => Or.inl ((evenDvd a).mpr h))
    (fun h => Or.inr fun e => h ((evenDvd a).mp e))⟩

instance stableEven (a : Nat) : Stable (twiceNat a) :=
  ⟨fun h => (evenDvd a).mpr (Stable.take (fun no => h fun e => no ((evenDvd a).mp e)))⟩

theorem nEvenIff (a : Nat) :
    ((∀ k : Nat, a = k + k → False) → False) ↔ twiceNat a :=
  ⟨fun h => Stable.take (fun f => h fun k hk => f ⟨k,hk⟩),
   fun ⟨k,h⟩ no => no k h⟩
-- Work directly with the fuel used by Init's gcd implementation.
-- Its general recursion equation uses function extensionality. For
-- this step the recursive function is applied to just one smaller pair.
abbrev GKey := (_ : Nat) ×' Nat
abbrev measureG (p : GKey) : Nat := PSigma.casesOn p fun a _ => a
abbrev stepG : (p : GKey) → ((q : GKey) → measureG q < measureG p → Nat) → Nat :=
  fun p => PSigma.casesOn
    (motive := fun p => ((q : GKey) → measureG q < measureG p → Nat) → Nat) p
    (fun a b rec => if e : a = 0 then b else
      rec ⟨b % a,a⟩ (Nat.mod_lt b (Nat.pos_of_ne_zero e)))

abbrev runG (fuel a b : Nat) (h : a < fuel) : Nat :=
  WellFounded.Nat.fix.go (motive := fun _ => Nat) measureG stepG fuel ⟨a,b⟩ h

theorem gcdFuel (a b : Nat) :
    Nat.gcd a b = runG (WellFounded.Nat.eager (a + 1)) a b
      (by rw [WellFounded.Nat.eager_eq]; exact Nat.lt_succ_self _) := by
  delta Nat.gcd Nat.gcd._unary
  rfl

theorem mulAssoc (a b c : Nat) : a * b * c = a * (b*c) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ b, Nat.mul_add, ih]

theorem dvdToZero (a : Nat) : a ∣ 0 := ⟨0,rfl⟩
theorem dvdSelf (a : Nat) : a ∣ a := ⟨1,(Nat.mul_one a).symm⟩
theorem dvdComposes {a b c : Nat} (h : a ∣ b) (k : b ∣ c) : a ∣ c := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p*q,hq.trans ((congrArg (· * q) hp).trans (mulAssoc _ _ _))⟩

theorem dvdSmaller {a b : Nat} (d : a ∣ b) (ne : b ≠ 0) : a ≤ b := by
  obtain ⟨k,e⟩ := d
  cases k with
  | zero => exact False.elim (ne e)
  | succ k => rw [e, Nat.mul_succ]; exact Nat.le_add_left _ _

theorem dvdEqual {a b : Nat} (d : a ∣ b) (e : b ∣ a) : a = b := by
  by_cases ha : a = 0
  · subst a
    obtain ⟨k,h⟩ := d
    exact (h.trans (Nat.zero_mul k)).symm
  by_cases hb : b = 0
  · subst b
    obtain ⟨k,h⟩ := e
    exact h.trans (Nat.zero_mul k)
  exact Nat.le_antisymm (dvdSmaller d hb) (dvdSmaller e ha)

theorem dvdModStep {a d : Nat} (b : Nat) (ha : 0 < a) (hd : d ∣ a) :
    d ∣ b % a ↔ d ∣ b := by
  obtain ⟨k,hk⟩ := hd
  have balanced : b % a + d * (k * (b / a)) = b + d * 0 := by
    rw [← mulAssoc, ← hk, Nat.add_comm]
    exact splitNat ha b
  exact (dvdMod d _).trans ((iff_of_eq (congrArg (· = 0) (readBalanced balanced))).trans (dvdMod d b).symm)

def greatest (a b g : Nat) := g ∣ a ∧ g ∣ b ∧ ∀ d : Nat, d ∣ a → d ∣ b → d ∣ g

theorem stepGreatest {a b g : Nat} (ha : 0 < a) (h : greatest (b % a) a g) :
    greatest a b g :=
  ⟨h.2.1,(dvdModStep b ha h.2.1).mp h.1,
    fun d x y => h.2.2 d ((dvdModStep b ha x).mpr y) x⟩

theorem runGreatest (fuel a b : Nat) (h : a < fuel) :
    greatest a b (runG fuel a b h) := by
  induction fuel generalizing a b with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ fuel ih =>
    cases a with
    | zero => exact ⟨dvdToZero b, dvdSelf b, fun _ _ y => y⟩
    | succ a =>
      have p := Nat.succ_pos a
      exact stepGreatest p (ih (b % a.succ) a.succ
        (Nat.lt_of_lt_of_le (Nat.mod_lt b p) (Nat.le_of_lt_succ h)))

theorem gcdGreatest (a b : Nat) : greatest a b (Nat.gcd a b) := by
  rw [gcdFuel]
  exact runGreatest _ _ _ _

theorem greatestIff (a b g : Nat) : greatest a b g ↔ g = Nat.gcd a b := by
  have c := gcdGreatest a b
  exact ⟨fun h => dvdEqual (c.2.2 g h.1 h.2.1) (h.2.2 _ c.1 c.2.1),
    fun e => e.symm ▸ c⟩

abbrev nPair (P Q : Prop) := (P → Q → False) → False
abbrev nDvd (a b : Nat) := (∀ k : Nat, a * k = b → False) → False

theorem nGcdIff (a b g : Nat) :
    nPair (nDvd g a) (nPair (nDvd g b) (∀ d, nDvd d a → nDvd d b → nDvd d g)) ↔
    g = Nat.gcd a b :=
  (nAndIff (nDvdIff _ _) (nAndIff (nDvdIff _ _)
    (forall_congr' fun d : Nat =>
      imp_congr (nDvdIff d a) (imp_congr (nDvdIff d b) (nDvdIff d g))))).trans (greatestIff a b g)

theorem nCoprimeIff (a b : Nat) :
    (∀ d, nDvd d a → nDvd d b → d = 1) ↔ Nat.Coprime a b := by
  have c := gcdGreatest a b
  constructor
  · intro h
    exact h _ ((nDvdIff _ _).mpr c.1) ((nDvdIff _ _).mpr c.2.1)
  · intro e d da db
    have k := c.2.2 d ((nDvdIff _ _).mp da) ((nDvdIff _ _).mp db)
    change Nat.gcd a b = 1 at e
    rw [e] at k
    exact dvdEqual k ⟨d,(Nat.one_mul _).symm⟩

instance stableTrue : Stable True := ⟨fun _ => True.intro⟩
theorem nTrueIff : (False → False) ↔ True := ⟨fun _ => True.intro, fun _ h => h⟩
-- Scaling and removing a common factor use cancellation only at a
-- positive factor. Treat the zero cases by the defining equations.
theorem mulCancel {k x y : Nat} (p : 0 < k) (e : k*x = k*y) : x = y :=
  (splitUnique p p (a := x) (b := y) e).1

theorem mulSwap (x y z : Nat) : x * (y*z) = y * (x*z) :=
  (mulAssoc _ _ _).symm.trans ((congrArg (· * z) (Nat.mul_comm x y)).trans (mulAssoc _ _ _))

theorem cancelDvd {a b k : Nat} (p : 0 < k) (h : k*a ∣ k*b) : a ∣ b := by
  obtain ⟨t,e⟩ := h
  exact ⟨t,mulCancel p (e.trans (mulAssoc _ _ _))⟩

theorem scaledCommon {a b d k : Nat} (x : d ∣ k*a) (y : d ∣ k*b) :
    d ∣ k * Nat.gcd a b := by
  by_cases hk : k = 0
  · rw [hk, Nat.zero_mul]
    exact dvdToZero d
  have h := gcdGreatest (k*a) (k*b)
  have kg := h.2.2 k ⟨a,rfl⟩ ⟨b,rfl⟩
  apply dvdComposes (h.2.2 d x y)
  obtain ⟨g,eg⟩ := kg
  have ga := h.1
  have gb := h.2.1
  rw [eg] at ga gb ⊢
  have pk := Nat.pos_of_ne_zero hk
  obtain ⟨q,hq⟩ := (gcdGreatest a b).2.2 g (cancelDvd pk ga) (cancelDvd pk gb)
  exact ⟨q,(congrArg (k * ·) hq).trans (mulAssoc _ _ _).symm⟩

theorem mulQuot {k a : Nat} (h : k ∣ a) : k * (a / k) = a := by
  by_cases hk : k = 0
  · subst k
    obtain ⟨t,e⟩ := h
    exact (Nat.zero_mul _).trans (e.trans (Nat.zero_mul t)).symm
  have e := splitNat (Nat.pos_of_ne_zero hk) a
  rw [(dvdMod k a).mp h] at e
  exact e

theorem lcmIdentity (a b : Nat) : Nat.gcd a b * Nat.lcm a b = a * b :=
  mulQuot (dvdComposes (gcdGreatest a b).1 ⟨b,rfl⟩)

def leastCommon (a b l : Nat) := a ∣ l ∧ b ∣ l ∧ ∀ n : Nat, a ∣ n → b ∣ n → l ∣ n

theorem lcmLeast (a b : Nat) : leastCommon a b (Nat.lcm a b) := by
  have g := gcdGreatest a b
  have e := lcmIdentity a b
  by_cases hz : Nat.gcd a b = 0
  · have z : Nat.lcm a b = 0 := by
      change a*b / Nat.gcd a b = 0
      rw [hz,byZero]
    rw [z]
    refine ⟨dvdToZero _,dvdToZero _,fun _ h _ => ?_⟩
    rw [hz] at g
    exact dvdComposes g.1 h
  have p := Nat.pos_of_ne_zero hz
  refine ⟨?_,?_,?_⟩
  · obtain ⟨q,t⟩ := g.2.1
    exact ⟨q,mulCancel p (e.trans ((congrArg (a * ·) t).trans (mulSwap _ _ _)))⟩
  · obtain ⟨q,t⟩ := g.1
    exact ⟨q,mulCancel p (e.trans ((Nat.mul_comm a b).trans
      ((congrArg (b * ·) t).trans (mulSwap _ _ _))))⟩
  · intro n h j
    obtain ⟨t,f⟩ := h
    have x : b ∣ t*a := by rw [Nat.mul_comm, ← f]; exact j
    have y : b ∣ t*b := ⟨t,Nat.mul_comm _ _⟩
    obtain ⟨q,hq⟩ := scaledCommon x y
    refine ⟨q,mulCancel p ?_⟩
    rw [f, mulSwap, Nat.mul_comm (Nat.gcd a b) t, hq, ← mulAssoc, ← e, mulAssoc]

theorem nLcmIff (a b l : Nat) :
    nPair (nDvd a l) (nPair (nDvd b l) (∀ d, nDvd a d → nDvd b d → nDvd l d)) ↔
    l = Nat.lcm a b := by
  have c := lcmLeast a b
  have h : leastCommon a b l ↔ l = Nat.lcm a b :=
    ⟨fun k => dvdEqual (k.2.2 _ c.1 c.2.1) (c.2.2 _ k.1 k.2.1), fun e => e.symm ▸ c⟩
  exact (nAndIff (nDvdIff _ _) (nAndIff (nDvdIff _ _)
    (forall_congr' fun d : Nat =>
      imp_congr (nDvdIff a d) (imp_congr (nDvdIff b d) (nDvdIff l d))))).trans h

instance splitPair {P Q : Prop} [Splits P] [Splits Q] : Splits (P ∧ Q) :=
  ⟨(Splits.split (P := P)).elim
    (fun hp => (Splits.split (P := Q)).elim
      (fun hq => Or.inl ⟨hp,hq⟩) (fun hq => Or.inr fun h => hq h.2))
    (fun hp => Or.inr fun h => hp h.1)⟩

-- Negative interpretations of beta-table computations. No choice of
-- representative is necessary. Graph totality is itself a PA theorem.
abbrev nEx (P : Nat → Prop) := (∀ x, P x → False) → False
abbrev cellMod (b i : Nat) := (i.succ * b).succ
abbrev nCell (a b i x : Nat) :=
  nPair (nle x.succ (cellMod b i)) (nEx fun q => a = q * cellMod b i + x)
abbrev nTrace (step : Nat → Nat → Nat) (n z : Nat) :=
  nEx fun a => nEx fun b => nPair (nCell a b 0 1)
    (nPair (∀ i x, nle i.succ n → nCell a b i x → nCell a b i.succ (step i x))
      (nCell a b n z))

theorem singleCell {a b i x y : Nat} (p : nCell a b i x) (q : nCell a b i y) :
    x = y := by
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
  have e : cellMod b i * u + x = cellMod b i * v + y := by
    rw [Nat.mul_comm (cellMod b i) u, Nat.mul_comm (cellMod b i) v]
    exact eu.symm.trans ev
  exact ne (splitUnique ((nltIff _ _).mp hx) ((nltIff _ _).mp hy) e).2

theorem readTrace {step : Nat → Nat → Nat} {f : Nat → Nat}
    (init : f 0 = 1) (next : ∀ i, f i.succ = step i (f i))
    {n z : Nat} (trace : nTrace step n z) : z = f n := by
  apply Decidable.byContradiction
  intro bad
  apply trace
  intro a row
  apply row
  intro b cells
  apply cells
  intro first rest
  apply rest
  intro advance last
  have atIndex (i : Nat) (hi : i ≤ n) : nCell a b i (f i) := by
    induction i with
    | zero => rw [init]; exact first
    | succ i ih =>
      rw [next]
      exact advance i _ ((nltIff i n).mpr hi) (ih (Nat.le_of_lt hi))
  exact bad (singleCell last (atIndex n (Nat.le_refl n)))

theorem traceIff {step : Nat → Nat → Nat} {f : Nat → Nat}
    (init : f 0 = 1) (next : ∀ i, f i.succ = step i (f i))
    (n z : Nat) (total : nEx (nTrace step n)) : nTrace step n z ↔ z = f n :=
  ⟨readTrace init next, fun e no => total fun k h =>
    have eq : k = z := (readTrace init next h).trans e.symm
    (eq ▸ h : nTrace step n z) no⟩

def facNat : Nat → Nat
  | 0 => 1
  | Nat.succ n => Nat.succ n * facNat n

theorem nPowerIff
    (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n))
    (a n z : Nat) : nTrace (fun _ x => x*a) n z ↔ z = a ^ n :=
  traceIff (f := fun i => a ^ i) rfl (fun _ => rfl) n z (total a n)
theorem nFactorialIff
    (total : ∀ n, nEx (nTrace (fun i x => i.succ*x) n))
    (n z : Nat) : nTrace (fun i x => i.succ*x) n z ↔ z = facNat n :=
  traceIff (f := facNat) rfl (fun _ => rfl) n z (total n)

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
  n < 2 ^ l.succ ∧ (0 < n → 2 ^ l ≤ n) ∧ (n = 0 → l = 0)

theorem logNext {n l : Nat} (p : 2 ≤ n) (h : logSpec (n / 2) l) :
    logSpec n l.succ := by
  have e (u : Nat) : 2 ^ u.succ = 2 * 2 ^ u := Nat.mul_comm _ _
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

theorem twoMono {m n : Nat} (e : m ≤ n) : 2 ^ m ≤ 2 ^ n := by
  induction e with
  | refl => exact Nat.le_refl _
  | @step n _ ih =>
    exact Nat.le_trans ih (Nat.le.intro (congrArg (· + 2^n) (Nat.mul_one (2^n)).symm))

theorem twoAdd (a b : Nat) : 2 ^ (a+b) = 2^a * 2^b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ b ih =>
    exact (congrArg (· * 2) ih).trans (mulAssoc _ _ _)

theorem shiftNat (v n : Nat) : v <<< n = v * 2^n := by
  induction n generalizing v with
  | zero => exact (Nat.mul_one _).symm
  | succ i ih =>
    change (2*v) <<< i = v * (2^i * 2)
    rw [ih, mulAssoc, Nat.mul_comm 2, mulAssoc]

theorem shiftBound (n : Nat) :
    n < (1 <<< (n.log2 / 2 + 1)) * (1 <<< (n.log2 / 2 + 1)) := by
  have h := divUpper n.log2 (Nat.succ_pos 1)
  have l := (binaryLogSpec n).1
  have v := Nat.lt_of_lt_of_le l (twoMono h)
  rw [double,twoAdd] at v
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
  rw [double] at e
  exact Nat.lt_of_lt_of_le (divUpper n p)
    (productBound (a := k) (b := n/k + 1) (t := (newGuess n k).succ) e)

theorem guessStops {n k : Nat} (h : ¬newGuess n k < k) : k*k ≤ n := by
  have v := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_of_not_gt h))
    (divLower (k + n/k) 2)
  rw [double] at v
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

theorem rootOnly {n r s : Nat} (a : rootSpec n r) (b : rootSpec n s) : r = s :=
  Nat.le_antisymm
    (Nat.le_of_not_gt fun h => Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul h h) a.1) b.2)
    (Nat.le_of_not_gt fun h => Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul h h) b.1) a.2)

theorem nSqrtIff (n r : Nat) :
    nPair (nle (r*r) n) (nle n.succ (r.succ*r.succ)) ↔ r = n.sqrt :=
  (nAndIff (nleIff _ _) (nltIff _ _)).trans
    ⟨fun h => rootOnly h (rootCorrect n), fun e => e.symm ▸ rootCorrect n⟩

-- A square witness, if there is one, must be the integer square root.
theorem rootOfSquare {n r : Nat} (e : r*r = n) : n.sqrt = r := by
  subst n
  exact rootOnly (rootCorrect _) ⟨Nat.le_refl _, Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left r (Nat.le_succ _))
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self r) (Nat.succ_pos r))⟩

instance stableSquare (n : Nat) : Stable (∃ r : Nat, r*r = n) :=
  ⟨fun h => ⟨n.sqrt,Decidable.byContradiction fun bad => h fun ⟨_,e⟩ =>
    bad ((congrArg (fun x => x*x) (rootOfSquare e)).trans e)⟩⟩

theorem squarePow (r : Nat) : r ^ 2 = r*r :=
  congrArg (· * r) (Nat.one_mul r)

instance stableSquarePow (n : Nat) : Stable (∃ r : Nat, r ^ 2 = n) :=
  ⟨fun h => by
    have f : ∃ r : Nat, r*r = n :=
      Stable.take fun no => h fun ⟨r,e⟩ => no ⟨r,(squarePow r).symm.trans e⟩
    exact ⟨n.sqrt, (squarePow _).trans (by
      obtain ⟨r,e⟩ := f
      exact (congrArg (fun x => x*x) (rootOfSquare e)).trans e)⟩⟩

theorem binaryLogOnly {n r : Nat} (hn : 0 < n) (lo : 2 ^ r ≤ n)
    (hi : n < 2 ^ r.succ) : r = n.log2 :=
  Nat.le_antisymm
    (Nat.le_of_not_gt fun h => Nat.not_lt_of_ge (Nat.le_trans (twoMono h) lo) (binaryLogSpec n).1)
    (Nat.le_of_not_gt fun h =>
      Nat.not_lt_of_ge (Nat.le_trans (twoMono h) ((binaryLogSpec n).2.1 hn)) hi)

abbrev nLog2 (n z : Nat) := nPair (nle 2 1 → z = 0)
  (nPair (n = 0 → z = 0) (nle 2 2 → nle 1 n →
    nEx fun t => nPair (nTrace (fun _ x => x * 2) z t)
      (nPair (nle t n) (nle n.succ (t * 2)))))

theorem nLog2Iff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n))
    (n z : Nat) : nLog2 n z ↔ z = n.log2 := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro _ rest
    apply rest
    intro atZero atPos
    by_cases e : n = 0
    · exact no ((atZero e).trans ((binaryLogSpec n).2.2 e).symm)
    have p := Nat.pos_of_ne_zero e
    apply atPos ((nleIff 2 2).mpr (Nat.le_refl _)) ((nltIff _ _).mpr p)
    intro t ht
    apply ht
    intro hp size
    have eq := (nPowerIff total _ _ _).mp hp
    subst t
    apply size
    intro lo hi
    exact no (binaryLogOnly p ((nleIff _ _).mp lo) ((nltIff _ _).mp hi))
  · intro h
    subst z
    intro f
    apply f
    · intro h
      exact False.elim (Nat.not_lt_of_ge (Nat.le_refl 1) ((nleIff 2 1).mp h))
    · intro g
      apply g (binaryLogSpec n).2.2
      intro _ hn deny
      apply deny (2 ^ n.log2)
      intro k
      apply k ((nPowerIff total _ _ _).mpr rfl)
      intro j
      exact j ((nleIff _ _).mpr ((binaryLogSpec n).2.1 ((nltIff _ _).mp hn)))
        ((nltIff _ _).mpr (binaryLogSpec n).1)

-- Integer logarithms. The auxiliary computations deliberately mirror the
-- kernel definitions at the pinned revision. Reprove their specifications
-- here using only Nat arithmetic in stock Lean.
def floorAux (n : Nat) : Nat → Nat → Nat × Nat
  | _, 0 => (n, 0)
  | b, k+1 =>
    if n < b then (n, 0) else
      let (q, e) := floorAux n (b*b) k
      if q < b then (q, 2*e) else (q/b, 2*e+1)

def floorLog (b n : Nat) :=
  if b ≤ 1 then 0 else (floorAux n b n).2

def ceilAux (n : Nat) : Nat → Nat → Nat × Nat
  | b, 0 => (b/n, 0)
  | b, k+1 =>
    if n ≤ b then (b/n, 0) else
      let (q, e) := ceilAux n (b*b) k
      if q < b then (q, 2*e+1) else (q/b, 2*e)

def ceilLog (b n : Nat) :=
  if 1 < b ∧ 1 < n then (ceilAux n b n).2 + 1 else 0

theorem powDouble (b e : Nat) : b^(2*e) = (b*b)^e := by
  induction e with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ]
    exact (mulAssoc (b^(2*k)) b b).trans (congrArg (· * (b*b)) ih)

theorem nextFuel {n b k : Nat} (hb : 1 < b)
    (fuel : n < b^k.succ) (enough : b ≤ n) : n < (b*b)^k := by
  cases k with
  | zero =>
    have e : b^1 = b := Nat.one_mul b
    exact False.elim (Nat.not_lt_of_ge enough (e ▸ fuel))
  | succ k =>
    rw [← powDouble]
    have h : k.succ.succ ≤ 2*k.succ := by
      rw [Nat.mul_succ, Nat.mul_comm 2 k, Nat.mul_succ k 1, Nat.mul_one]
      exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_add_right _ _))
    exact Nat.lt_of_lt_of_le fuel (Nat.pow_le_pow_right (Nat.lt_trans Nat.zero_lt_one hb) h)

theorem baseGrow {b : Nat} (hb : 1 < b) : b < b*b := by
  have h := Nat.mul_lt_mul_of_pos_right hb (Nat.lt_trans Nat.zero_lt_one hb)
  rw [Nat.one_mul] at h
  exact h

theorem fuelBound {b : Nat} (hb : 1 < b) (n : Nat) : n < b^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have h := Nat.mul_lt_mul_of_pos_right hb (Nat.lt_of_le_of_lt (Nat.zero_le _) ih)
    rw [Nat.one_mul, Nat.mul_comm] at h
    exact Nat.lt_of_le_of_lt ih h

theorem quotPositive {q b : Nat} (hb : 0 < b) (hq : b ≤ q) : 0 < q/b := by
  apply Nat.pos_of_ne_zero
  intro eq
  have t := divUpper q hb
  rw [eq, Nat.mul_one] at t
  exact Nat.not_lt_of_ge hq t

theorem quotBelow {q b : Nat} (hq : q < b*b) : q/b < b := by
  apply Nat.lt_of_not_ge
  intro e
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ e) (divLower _ _)) hq

def floorRange (n b : Nat) (r : Nat × Nat) : Prop :=
  0 < r.1 ∧ r.1 < b ∧ b^r.2*r.1 ≤ n ∧ n < b^r.2*r.1.succ

theorem floorRangeNext {n b q e : Nat} (hb : 1 < b)
    (h : floorRange n (b*b) (q,e)) :
    floorRange n b (if q < b then (q, 2*e) else (q/b, 2*e+1)) := by
  have bp := Nat.lt_trans Nat.zero_lt_one hb
  obtain ⟨p,size,left,right⟩ := h
  by_cases small : q < b
  · rw [if_pos small]
    refine ⟨p,small,?_,?_⟩
    · change b^(2*e)*q ≤ n
      rw [powDouble]
      exact left
    · change n < b^(2*e)*q.succ
      rw [powDouble]
      exact right
  · rw [if_neg small]
    refine ⟨quotPositive bp (Nat.le_of_not_lt small),quotBelow size,?_,?_⟩
    · change b^(2*e)*b*(q/b) ≤ n
      rw [powDouble, mulAssoc]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (divLower _ _)) left
    · change n < b^(2*e)*b*(q/b).succ
      rw [powDouble, mulAssoc]
      exact Nat.lt_of_lt_of_le right (Nat.mul_le_mul_left _ (divUpper _ bp))

theorem floorRangeProof {b n : Nat} (hb : 1 < b)
    (hn : 0 < n) (k : Nat) (fuel : n < b^k) : floorRange n b (floorAux n b k) := by
  induction k generalizing b with
  | zero => exact False.elim (Nat.not_lt_of_ge hn fuel)
  | succ k ih =>
    rw [floorAux]
    by_cases small : n < b
    · rw [if_pos small]
      refine ⟨hn,small,?_,?_⟩
      · change 1*n ≤ n
        rw [Nat.one_mul]
      · change n < 1*n.succ
        rw [Nat.one_mul]
        exact Nat.lt_succ_self _
    · rw [if_neg small]
      have t := ih (Nat.lt_trans hb (baseGrow hb)) (nextFuel hb fuel (Nat.le_of_not_lt small))
      cases h : floorAux n (b*b) k with
      | mk q e =>
        rw [h] at t
        exact floorRangeNext hb t

theorem floorRangeBounds {n b : Nat} {r : Nat × Nat} (h : floorRange n b r) :
    b^r.2 ≤ n ∧ n < b^r.2.succ := by
  refine ⟨?_,Nat.lt_of_lt_of_le h.2.2.2 (Nat.mul_le_mul_left _ h.2.1)⟩
  have p := Nat.mul_le_mul_left (b^r.2) h.1
  rw [Nat.mul_one] at p
  exact Nat.le_trans p h.2.2.1

theorem floorBounds {n b : Nat} (hb : 1 < b) (hn : 0 < n) :
    b^(floorLog b n) ≤ n ∧ n < b^(floorLog b n).succ := by
  rw [floorLog, if_neg (Nat.not_le_of_lt hb)]
  exact floorRangeBounds (floorRangeProof hb hn n (fuelBound hb n))

theorem floorSmall {b : Nat} (hb : b ≤ 1) (n : Nat) : floorLog b n = 0 := by
  rw [floorLog, if_pos hb]

theorem floorZero (b : Nat) : floorLog b 0 = 0 := by
  by_cases hb : b ≤ 1
  · exact floorSmall hb _
  · rw [floorLog, if_neg hb]
    rfl

theorem floorOnly {b n z : Nat} (hb : 1 < b) (hn : 0 < n)
    (lo : b^z ≤ n) (hi : n < b^z.succ) : z = floorLog b n := by
  have bp := Nat.lt_trans Nat.zero_lt_one hb
  obtain ⟨low,high⟩ := floorBounds hb hn
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt fun e =>
      Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right bp e) lo) high
  · exact Nat.le_of_not_gt fun e =>
      Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_right bp e) low) hi

abbrev nLog (b n z : Nat) := nPair (nle b 1 → z = 0)
  (nPair (n = 0 → z = 0) (nle 2 b → nle 1 n →
    nEx fun t => nPair (nTrace (fun _ x => x * b) z t)
      (nPair (nle t n) (nle n.succ (t * b)))))

theorem nLogIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n))
    (b n z : Nat) : nLog b n z ↔ z = floorLog b n := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro small rest
    by_cases hb : b ≤ 1
    · exact no ((small ((nleIff _ _).mpr hb)).trans (floorSmall hb n).symm)
    have big := Nat.lt_of_not_ge hb
    apply rest
    intro zero positive
    by_cases hn : n = 0
    · subst n
      exact no ((zero rfl).trans (floorZero b).symm)
    have p := Nat.pos_of_ne_zero hn
    apply positive ((nltIff _ _).mpr big) ((nltIff _ _).mpr p)
    intro t ht
    apply ht
    intro trace size
    have eq := (nPowerIff total _ _ _).mp trace
    subst t
    apply size
    intro lo hi
    exact no (floorOnly big p ((nleIff _ _).mp lo) ((nltIff _ _).mp hi))
  · intro h
    subst z
    intro f
    apply f
    · intro hb
      exact floorSmall ((nleIff _ _).mp hb) n
    · intro g
      apply g
      · intro e
        subst n
        exact floorZero b
      · intro hb hn deny
        have h := floorBounds ((nltIff _ _).mp hb) ((nltIff _ _).mp hn)
        apply deny (b ^ floorLog b n)
        intro k
        apply k ((nPowerIff total _ _ _).mpr rfl)
        intro j
        exact j ((nleIff _ _).mpr h.1) ((nltIff _ _).mpr h.2)

-- For a ceiling logarithm the accumulated quotient runs in the other
-- direction. The exponent stored by ceilAux is the predecessor.
def ceilRange (n b : Nat) (r : Nat × Nat) : Prop :=
  0 < r.1 ∧ r.1 < b ∧ n*r.1 ≤ b^r.2.succ ∧ b^r.2.succ < n*r.1.succ

theorem ceilStart {b n : Nat} (hn : 1 < n) (h : n ≤ b) :
    ceilRange n b (b/n, 0) := by
  have np := Nat.lt_trans Nat.zero_lt_one hn
  refine ⟨quotPositive np h,?_,?_,?_⟩
  · apply Nat.lt_of_not_ge
    intro g
    have less := Nat.mul_lt_mul_of_pos_right hn (Nat.lt_of_lt_of_le np h)
    rw [Nat.one_mul] at less
    exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left n g) (divLower _ _)) less
  · change n*(b/n) ≤ 1*b
    rw [Nat.one_mul]
    exact divLower _ _
  · change 1*b < n*(b/n).succ
    rw [Nat.one_mul]
    exact divUpper _ np

theorem powLift (b e : Nat) : b^(2*e+1)*b = (b*b)^e.succ := by
  exact (mulAssoc (b^(2*e)) b b).trans (congrArg (· * (b*b)) (powDouble b e))

theorem ceilRangeNext {n b q e : Nat} (hb : 1 < b)
    (h : ceilRange n (b*b) (q,e)) :
    ceilRange n b (if q < b then (q,2*e+1) else (q/b,2*e)) := by
  have bp := Nat.lt_trans Nat.zero_lt_one hb
  obtain ⟨p,size,left,right⟩ := h
  by_cases small : q < b
  · rw [if_pos small]
    refine ⟨p,small,?_,?_⟩
    · change n*q ≤ b^(2*e+1)*b
      rw [powLift]
      exact left
    · change b^(2*e+1)*b < n*q.succ
      rw [powLift]
      exact right
  · rw [if_neg small]
    refine ⟨quotPositive bp (Nat.le_of_not_lt small),quotBelow size,?_,?_⟩
    · change n*(q/b) ≤ b^(2*e+1)
      apply Nat.le_of_not_gt
      intro lt
      have less := Nat.mul_lt_mul_of_pos_right lt bp
      rw [powLift, mulAssoc, Nat.mul_comm (q/b)] at less
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ (divLower _ _)) left) less
    · change b^(2*e+1) < n*(q/b).succ
      apply Nat.lt_of_not_ge
      intro ge
      have upper := Nat.mul_le_mul_right b ge
      rw [powLift, mulAssoc, Nat.mul_comm (q/b).succ] at upper
      exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _ (divUpper _ bp)) upper) right

theorem ceilRangeProof {b n : Nat} (hb : 1 < b)
    (hn : 1 < n) (k : Nat) (fuel : n < b^k) : ceilRange n b (ceilAux n b k) := by
  induction k generalizing b with
  | zero => exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt hn) fuel)
  | succ k ih =>
    rw [ceilAux]
    by_cases small : n ≤ b
    · rw [if_pos small]
      exact ceilStart hn small
    · rw [if_neg small]
      have t := ih (Nat.lt_trans hb (baseGrow hb)) (nextFuel hb fuel
        (Nat.le_of_lt (Nat.lt_of_not_ge small)))
      cases h : ceilAux n (b*b) k with
      | mk q e =>
        rw [h] at t
        exact ceilRangeNext hb t

theorem ceilRangeBounds {n b : Nat} {r : Nat × Nat} (h : ceilRange n b r) :
    b^r.2 < n ∧ n ≤ b^r.2.succ := by
  constructor
  · apply Nat.lt_of_not_ge
    intro ge
    exact Nat.not_lt_of_ge (Nat.mul_le_mul ge h.2.1) h.2.2.2
  · have p := Nat.mul_le_mul_left n h.1
    rw [Nat.mul_one] at p
    exact Nat.le_trans p h.2.2.1

theorem ceilBounds {n b : Nat} (hb : 1 < b) (hn : 1 < n) :
    ∃ r, r.succ = ceilLog b n ∧ b^r < n ∧ n ≤ b^r.succ := by
  rw [ceilLog, if_pos (And.intro hb hn)]
  exact ⟨_,rfl,ceilRangeBounds (ceilRangeProof hb hn n (fuelBound hb n))⟩

theorem ceilOnly {n b r : Nat} (hb : 1 < b) (hn : 1 < n)
    (lo : b^r < n) (hi : n ≤ b^r.succ) : r.succ = ceilLog b n := by
  obtain ⟨k,e,low,high⟩ := ceilBounds hb hn
  have bp := Nat.lt_trans Nat.zero_lt_one hb
  have eq : r = k := Nat.le_antisymm
    (Nat.le_of_not_gt fun lt =>
      Nat.not_lt_of_ge (Nat.le_trans high (Nat.pow_le_pow_right bp lt)) lo)
    (Nat.le_of_not_gt fun lt =>
      Nat.not_lt_of_ge (Nat.le_trans hi (Nat.pow_le_pow_right bp lt)) low)
  exact (congrArg Nat.succ eq).trans e

theorem ceilSmall {b n : Nat} (h : ¬(1 < b ∧ 1 < n)) : ceilLog b n = 0 := by
  rw [ceilLog, if_neg h]

abbrev nClog (b n z : Nat) := nPair (nle b 1 → z = 0)
  (nPair (nle n 1 → z = 0) (nle 2 b → nle 2 n →
    nEx fun r => nEx fun t => nPair (r.succ = z)
      (nPair (nTrace (fun _ x => x * b) r t)
        (nPair (nle t.succ n) (nle n (t * b))))))

theorem nClogIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n))
    (b n z : Nat) : nClog b n z ↔ z = ceilLog b n := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro small rest
    by_cases hb : b ≤ 1
    · exact no ((small ((nleIff _ _).mpr hb)).trans
        (ceilSmall (fun h => Nat.not_lt_of_ge hb h.1)).symm)
    apply rest
    intro low big
    by_cases hn : n ≤ 1
    · exact no ((low ((nleIff _ _).mpr hn)).trans
        (ceilSmall (fun h => Nat.not_lt_of_ge hn h.2)).symm)
    have a := Nat.lt_of_not_ge hb
    have p := Nat.lt_of_not_ge hn
    apply big ((nltIff _ _).mpr a) ((nltIff _ _).mpr p)
    intro r hr
    apply hr
    intro t ht
    apply ht
    intro e data
    apply data
    intro trace size
    have eq := (nPowerIff total _ _ _).mp trace
    subst t
    apply size
    intro left right
    exact no (e.symm.trans (ceilOnly a p ((nltIff _ _).mp left) ((nleIff _ _).mp right)))
  · intro h
    subst z
    intro f
    apply f
    · intro hb
      exact ceilSmall (fun p => Nat.not_lt_of_ge ((nleIff _ _).mp hb) p.1)
    · intro g
      apply g
      · intro hn
        exact ceilSmall (fun p => Nat.not_lt_of_ge ((nleIff _ _).mp hn) p.2)
      · intro hb hn no
        obtain ⟨r,e,left,right⟩ := ceilBounds ((nltIff _ _).mp hb) ((nltIff _ _).mp hn)
        apply no r
        intro deny
        apply deny (b^r)
        intro k
        apply k e
        intro l
        apply l ((nPowerIff total _ _ _).mpr rfl)
        intro j
        exact j ((nltIff _ _).mpr left) ((nleIff _ _).mpr right)

instance splitNeg {P : Prop} [Splits P] : Splits (¬P) :=
  ⟨(Splits.split (P := P)).elim (fun p => .inr (fun h => h p)) Or.inl⟩

theorem npredIff (n k : Nat) :
    nPair (nle 1 n → 1 + k = n) (nle n 1 → k = 0) ↔ k = n.pred := by
  have e : n.pred = n - 1 := by cases n <;> rfl
  rw [e]
  exact nsubIff n 1 k

-- A Fibonacci table starts with 0 and 1, unlike the one-step
-- recurrences used by powers and factorials.
def iterNat {α : Sort u} (f : α → α) : Nat → α → α
  | 0, a => a
  | k+1, a => iterNat f k (f a)

def fibStep (p : Nat × Nat) : Nat × Nat := (p.2, p.1 + p.2)
def fibNat (n : Nat) := (iterNat fibStep n (0,1)).1

theorem iterateOnce (n : Nat) (p : Nat × Nat) :
    iterNat fibStep n.succ p = fibStep (iterNat fibStep n p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [iterNat, iterNat.eq_2 fibStep p n]
    exact ih _

theorem fibNext (n : Nat) : fibNat n.succ.succ = fibNat n + fibNat n.succ := by
  unfold fibNat
  rw [iterateOnce n.succ, iterateOnce n]
  rfl

abbrev nFib (n z : Nat) :=
  nEx fun a => nEx fun b => nPair (nCell a b 0 0) (nPair (nCell a b 1 1)
    (nPair (∀ i x y, nle i.succ.succ n → nCell a b i x → nCell a b i.succ y →
      nCell a b i.succ.succ (x+y)) (nCell a b n z)))

theorem fibRead {n z : Nat} (p : nFib n z) : z = fibNat n := by
  apply Decidable.byContradiction
  intro bad
  apply p
  intro a ha
  apply ha
  intro b hb
  apply hb
  intro zero more
  apply more
  intro one rest
  apply rest
  intro next last
  have paired (i : Nat) (hi : i ≤ n) :
      nCell a b i (fibNat i) ∧ (i.succ ≤ n → nCell a b i.succ (fibNat i.succ)) := by
    induction i with
    | zero => exact ⟨zero,fun _ => one⟩
    | succ i ih =>
      obtain ⟨l,r⟩ := ih (Nat.le_of_lt hi)
      refine ⟨r hi,fun h => ?_⟩
      rw [fibNext]
      exact next i _ _ ((nleIff _ _).mpr h) l (r hi)
  exact bad (singleCell last (paired n (Nat.le_refl _)).1)

theorem nFibIff (total : ∀ n, nEx (nFib n)) (n z : Nat) : nFib n z ↔ z = fibNat n :=
  ⟨fibRead, fun e bad => total n fun k h =>
    have eq : k = z := (fibRead h).trans e.symm
    (eq ▸ h : nFib n z) bad⟩

-- The stock recurrence has the same reduction equations as the
-- Peano natural-number binomial coefficient in the pinned source.
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => chooseNat n k + chooseNat n (k+1)

theorem chooseEmpty {n k : Nat} (h : n < k) : chooseNat n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k =>
      have a := Nat.lt_of_succ_lt_succ h
      rw [chooseNat, ih a, ih (Nat.lt_succ_of_lt a)]

theorem chooseSelf (n : Nat) : chooseNat n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chooseNat, ih, chooseEmpty (Nat.lt_succ_self _)]

theorem facPos (n : Nat) : 0 < facNat n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [facNat]
    exact Nat.mul_pos (Nat.succ_pos _) ih

theorem facStepProd {n k r : Nat} (sum : k.succ + r.succ = n.succ)
    (h : facNat k * facNat r.succ * chooseNat n k = facNat n)
    (j : facNat k.succ * facNat r * chooseNat n k.succ = facNat n) :
    facNat k.succ * facNat r.succ * chooseNat n.succ k.succ = facNat n.succ := by
  have a : facNat k.succ * facNat r.succ * chooseNat n k = k.succ * facNat n := by
    rw [facNat.eq_2 k, mulAssoc k.succ, mulAssoc k.succ, h]
  have b : facNat k.succ * facNat r.succ * chooseNat n k.succ = r.succ * facNat n := by
    rw [facNat.eq_2 r, mulSwap _ r.succ, mulAssoc r.succ, j]
  rw [chooseNat, Nat.mul_add, a, b, Nat.mul_comm k.succ, Nat.mul_comm r.succ, ← Nat.mul_add, sum,
    Nat.mul_comm, facNat.eq_2 n]

theorem facSplit (n k r : Nat) (sum : k + r = n) :
    facNat k * facNat r * chooseNat n k = facNat n := by
  induction n generalizing k r with
  | zero =>
    cases k with
    | zero =>
      rw [Nat.zero_add] at sum
      subst r
      rfl
    | succ k =>
      rw [Nat.succ_add] at sum
      exact nomatch sum
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.zero_add] at sum
      subst r
      rw [facNat.eq_1, Nat.one_mul, chooseNat, Nat.mul_one]
    | succ k =>
      cases r with
      | zero =>
        rw [Nat.add_zero] at sum
        rw [sum, facNat.eq_1, Nat.mul_one, chooseSelf, Nat.mul_one]
      | succ r =>
        have left : k + r.succ = n := Nat.succ.inj ((Nat.succ_add _ _).symm.trans sum)
        have right : k.succ + r = n := Nat.succ.inj ((Nat.add_succ _ _).symm.trans sum)
        exact facStepProd sum (ih _ _ left) (ih _ _ right)

abbrev nFac (n : Nat) := nTrace (fun i x => i.succ*x) n

abbrev nChoose (n k z : Nat) := nPair
  (nle n.succ k → z = 0)
  (nle k n → nEx fun r => nEx fun x => nEx fun y => nEx fun w =>
    nPair (k+r = n) (nPair (nFac n x) (nPair (nFac k y)
      (nPair (nFac r w) (y*w*z = x)))))

theorem nChooseIff (total : ∀ n, nEx (nFac n))
    (n k z : Nat) : nChoose n k z ↔ z = chooseNat n k := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro zero pos
    by_cases order : k ≤ n
    · apply pos ((nleIff _ _).mpr order)
      intro r er
      apply er
      intro x ex
      apply ex
      intro y ey
      apply ey
      intro w witnesses
      apply witnesses
      intro e more
      apply more
      intro h₁ rest
      apply rest
      intro h₂ last
      apply last
      intro h₃ value
      have a := (nFactorialIff total _ _).mp h₁
      have b := (nFactorialIff total _ _).mp h₂
      have c := (nFactorialIff total _ _).mp h₃
      rw [a,b,c] at value
      exact bad (mulCancel (Nat.mul_pos (facPos k) (facPos r))
        (value.trans (facSplit n k r e).symm))
    · have lt := Nat.lt_of_not_ge order
      exact bad ((zero ((nltIff _ _).mpr lt)).trans (chooseEmpty lt).symm)
  · intro h
    subst z
    intro f
    apply f
    · exact fun e => chooseEmpty ((nltIff _ _).mp e)
    · intro le no
      obtain ⟨r,e⟩ := Nat.le.dest ((nleIff _ _).mp le)
      apply no r
      intro nx
      apply nx (facNat n)
      intro ny
      apply ny (facNat k)
      intro nw
      apply nw (facNat r)
      intro p
      apply p e
      intro q
      apply q ((nFactorialIff total _ _).mpr rfl)
      intro s
      apply s ((nFactorialIff total _ _).mpr rfl)
      intro t
      exact t ((nFactorialIff total _ _).mpr rfl) (facSplit n k r e)

-- A constructive finite search is enough to recover bounded witnesses
-- from the negative interpretation. No choice of a global witness function.
theorem splitWindow (P : Nat → Prop) [∀ k, Splits (P k)] (n : Nat) :
    (∃ k, k < n ∧ P k) ∨ ¬ (∃ k, k < n ∧ P k) := by
  induction n with
  | zero => exact .inr (fun ⟨_,h,_⟩ => Nat.not_lt_zero _ h)
  | succ n ih =>
    cases ih with
    | inl f =>
      obtain ⟨k,h,p⟩ := f
      exact .inl ⟨k,Nat.lt_succ_of_lt h,p⟩
    | inr no =>
      cases Splits.split (P := P n) with
      | inl hn => exact .inl ⟨n,Nat.lt_succ_self n,hn⟩
      | inr hn =>
        exact .inr fun ⟨k,h,p⟩ =>
          (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim
            (fun e => no ⟨k,e,p⟩) (fun e => hn (e ▸ p))

instance boundedStable (P : Nat → Prop) [∀ k, Splits (P k)] (n : Nat) :
    Stable (∃ k, k < n ∧ P k) :=
  ⟨fun h => (splitWindow P n).elim id (fun no => False.elim (h no))⟩

theorem splitReduced (P : Nat → Prop) [∀ k, Splits (P k)] (n : Nat)
    (shrink : ∀ i, P i → ∃ j, j < n ∧ P j) : (∃ k, P k) ∨ ¬ (∃ k, P k) :=
  (splitWindow P n).elim (fun ⟨i,_,p⟩ => .inl ⟨i,p⟩)
    (fun no => .inr (fun ⟨i,p⟩ => no (shrink i p)))

theorem reduceFactor {x a c : Nat} (le : x * a ≤ c) :
    ∃ y, y < c.succ ∧ y * a = x * a := by
  cases a with
  | zero => exact ⟨0,Nat.succ_pos _,rfl⟩
  | succ a =>
    exact ⟨x,Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) le),rfl⟩

instance splitLinearTail (t b c : Nat) : Splits (∃ y : Nat, t + y*b = c) :=
  ⟨splitReduced (fun y => t + y*b = c) c.succ (fun y h => by
    obtain ⟨z,lt,e⟩ := reduceFactor (show y*b ≤ c from h ▸ Nat.le_add_left _ _)
    exact ⟨z,lt,(congrArg (t + ·) e).trans h⟩)⟩

instance linearTailStable (t b c : Nat) : Stable (∃ y : Nat, t + y*b = c) :=
  ⟨fun h => Splits.split.elim id (fun no => False.elim (h no))⟩

instance linearPairStable (a b c : Nat) : Stable (∃ x y : Nat, x*a + y*b = c) :=
  ⟨fun h => (splitReduced (fun x => ∃ y : Nat, x*a + y*b = c) c.succ (fun x ⟨y,w⟩ => by
    obtain ⟨z,lt,e⟩ := reduceFactor (show x*a ≤ c from Nat.le.intro w)
    exact ⟨z,lt,y,(congrArg (· + y*b) e).trans w⟩)).elim id (fun no => False.elim (h no))⟩

instance splitsOr {P Q : Prop} [Splits P] [Splits Q] : Splits (P ∨ Q) :=
  ⟨(Splits.split (P := P)).elim (fun p => .inl (.inl p))
    (fun f => (Splits.split (P := Q)).elim (fun q => .inl (.inr q))
      (fun g => .inr (fun h => h.elim f g)))⟩

instance stableDoubleChoice (a : Nat) : Stable (∃ k : Nat, a = 2*k ∨ a = 2*k+1) :=
  ⟨fun h => (splitReduced (fun k => a = 2*k ∨ a = 2*k+1) a.succ (fun k p => by
    have le : 2*k ≤ a := p.elim (fun e => Nat.le_of_eq e.symm) (fun e => Nat.le.intro e.symm)
    have sm : k ≤ 2*k := Nat.mul_comm k 2 ▸ (show k ≤ k*2 from Nat.le_add_left _ _)
    exact ⟨k,Nat.lt_succ_of_le (Nat.le_trans sm le),p⟩)).elim id (fun no => False.elim (h no))⟩

-- The arithmetic definitions here are independent of the algebraic
-- structures behind the Mathlib spelling. All logic is constructive.
abbrev oddNat (n : Nat) : Prop := ∃ a : Nat, n = 2*a + 1

instance splitOdd (n : Nat) : Splits (oddNat n) :=
  ⟨splitReduced (fun a => n = 2*a + 1) n.succ (fun a e => by
    have small : a ≤ 2*a := (double a).symm ▸ Nat.le_add_left a a
    exact ⟨a,Nat.lt_succ_of_le (Nat.le_trans small (Nat.le.intro e.symm)),e⟩)⟩

instance stableOdd (n : Nat) : Stable (oddNat n) :=
  ⟨fun f => Splits.split.elim id (fun no => False.elim (f no))⟩

theorem nOddIff (n : Nat) :
    ((∀ a : Nat, n = 2*a + 1 → False) → False) ↔ oddNat n :=
  ⟨fun h => Stable.take (fun no => h fun a e => no ⟨a,e⟩),
   fun ⟨a,e⟩ f => f a e⟩

def primeNat (n : Nat) : Prop := 1 < n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

theorem nPrimeIff (n : Nat) :
    ((nle 2 n → (∀ d : Nat, nDvd d n → (d = 1 → False) → d = n) → False) → False) ↔
      primeNat n :=
  nAndIff (nltIff 1 n) (forall_congr' fun d : Nat =>
    imp_congr (nDvdIff d n) (nOrIff Iff.rfl Iff.rfl))

instance splitNot {P : Prop} [Splits P] : Splits (¬P) :=
  ⟨Splits.split.elim (fun p => Or.inr fun f => f p) Or.inl⟩

instance splitCoprime (a b : Nat) : Splits (Nat.Coprime a b) :=
  splitEq (Nat.gcd a b) 1

instance splitPrime (n : Nat) : Splits (primeNat n) := by
  constructor
  by_cases h : 1 < n
  · have nz : n ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (Nat.succ_pos 0) h)
    cases splitWindow (fun d => d ∣ n ∧ ¬(d = 1 ∨ d = n)) n.succ with
    | inl bad =>
      obtain ⟨d,_,w,no⟩ := bad
      exact .inr fun p => no (p.2 d w)
    | inr good =>
      refine .inl ⟨h,fun d hd => ?_⟩
      exact Stable.take fun no => good ⟨d,Nat.lt_succ_of_le (dvdSmaller hd nz),hd,no⟩
  · exact .inr fun p => h p.1

instance stablePrime (n : Nat) : Stable (primeNat n) :=
  ⟨fun f => Splits.split.elim id (fun no => False.elim (f no))⟩

-- Recovering an existential needs a valid search bound, not just a
-- decision for each numeral. Include the unbounded divisors of zero.
theorem smallFactor (p : Nat) (lo : 1 < p) (hi : p ≤ 3) : primeNat p := by
  refine ⟨lo,fun d h => ?_⟩
  have nz : p ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (Nat.succ_pos 0) lo)
  have le := dvdSmaller h nz
  match d with
  | 0 =>
    obtain ⟨k,e⟩ := h
    exact False.elim (nz (e.trans (Nat.zero_mul _)))
  | 1 => exact .inl rfl
  | 2 =>
    cases Nat.lt_or_eq_of_le (show 2 ≤ p from lo) with
    | inr e => exact .inr e
    | inl hlt =>
      have e := Nat.le_antisymm hi (show 3 ≤ p from hlt)
      have f : 2 ∣ 3 := e ▸ h
      exact False.elim (Nat.noConfusion ((dvdMod 2 3).mp f))
  | Nat.succ (Nat.succ (Nat.succ k)) =>
    exact .inr (Nat.le_antisymm le (Nat.le_trans hi
      (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k))))))

theorem byBound {P : Nat → Prop} [∀ i, Splits (P i)] (n : Nat)
    (cut : ∀ i, P i → ∃ j, j < n ∧ P j) : Stable (∃ i, P i) :=
  ⟨fun h => (splitReduced P n cut).elim id (fun no => False.elim (h no))⟩

instance boundedFactors (n : Nat) : Stable (∃ p, primeNat p ∧ p ∣ n) := by
  cases n with
  | zero =>
    exact ⟨fun _ => ⟨2,smallFactor 2 (Nat.le_refl _) (Nat.le_succ _),dvdToZero 2⟩⟩
  | succ k =>
    exact byBound (P := fun p => primeNat p ∧ p ∣ k.succ) k.succ.succ fun p h =>
      ⟨p,Nat.lt_succ_of_le (dvdSmaller h.2 (Nat.ne_of_gt (Nat.succ_pos _))),h⟩

instance boundedOddFactors (n : Nat) : Stable (∃ p, primeNat p ∧ p ∣ n ∧ oddNat p) := by
  cases n with
  | zero =>
    exact ⟨fun _ => ⟨3,smallFactor 3 (Nat.le_succ _) (Nat.le_refl _),dvdToZero 3,1,rfl⟩⟩
  | succ k =>
    exact byBound (P := fun p => primeNat p ∧ p ∣ k.succ ∧ oddNat p) k.succ.succ fun p h =>
      ⟨p,Nat.lt_succ_of_le (dvdSmaller h.2.1 (Nat.ne_of_gt (Nat.succ_pos _))),h⟩

instance boundedCommon (a b : Nat) : Stable (∃ p, primeNat p ∧ p ∣ a ∧ p ∣ b) := by
  by_cases x : a = 0
  · by_cases y : b = 0
    · subst a; subst b
      exact ⟨fun _ => ⟨2,smallFactor 2 (Nat.le_refl _) (Nat.le_succ _),dvdToZero 2,dvdToZero 2⟩⟩
    · exact byBound (P := fun p => primeNat p ∧ p ∣ a ∧ p ∣ b) b.succ fun p h =>
        ⟨p,Nat.lt_succ_of_le (dvdSmaller h.2.2 y),h⟩
  · exact byBound (P := fun p => primeNat p ∧ p ∣ a ∧ p ∣ b) a.succ fun p h =>
      ⟨p,Nat.lt_succ_of_le (dvdSmaller h.2.1 x),h⟩

instance boundedProper (n : Nat) : Stable (∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n) := by
  by_cases x : n = 0
  · subst n
    exact ⟨fun _ => ⟨2,dvdToZero 2,fun h => Nat.noConfusion (Nat.succ.inj h),Nat.ne_of_gt (Nat.succ_pos _)⟩⟩
  · exact byBound (P := fun d => d ∣ n ∧ d ≠ 1 ∧ d ≠ n) n.succ fun d h =>
      ⟨d,Nat.lt_succ_of_le (dvdSmaller h.1 x),h⟩

instance boundedProperLt (n : Nat) : Stable (∃ d : Nat, d ∣ n ∧ 2 ≤ d ∧ d < n) :=
  byBound (P := fun d => d ∣ n ∧ 2 ≤ d ∧ d < n) n fun d h => ⟨d,h.2.2,h⟩

instance boundedInterval (a b : Nat) : Stable (∃ p : Nat, primeNat p ∧ a < p ∧ p ≤ b) :=
  byBound (P := fun p => primeNat p ∧ a < p ∧ p ≤ b) b.succ fun p h => ⟨p,Nat.lt_succ_of_le h.2.2,h⟩

instance splitFactorPair (n d : Nat) : Splits (∃ e, d < n ∧ e < n ∧ d*e = n) :=
  ⟨splitReduced (fun e => d < n ∧ e < n ∧ d*e = n) n fun e h => ⟨e,h.2.1,h⟩⟩

instance stablePairInner (n d : Nat) : Stable (∃ e, d < n ∧ e < n ∧ d*e = n) :=
  ⟨fun h => (splitFactorPair n d).split.elim id fun no => False.elim (h no)⟩

instance stableFactors (n : Nat) : Stable (∃ d e, d < n ∧ e < n ∧ d*e = n) :=
  byBound (P := fun d => ∃ e, d < n ∧ e < n ∧ d*e = n) n
    fun d h => ⟨d,h.elim (fun _ q => q.1),h⟩
-- From a witness, isolate a least one by finite search below that
-- witness. The later PA bound on this least element never presupposes
-- that a prime above the threshold exists.
theorem leastGiven (P : Nat → Prop) [∀ i, Splits (P i)] {m : Nat} (h : P m) :
    ∃ p, P p ∧ ∀ i, P i → p ≤ i := by
  suffices ∀ n : Nat, (∃ i, i < n ∧ P i) → ∃ p, P p ∧ ∀ i, P i → p ≤ i from
    this m.succ ⟨m,Nat.lt_succ_self m,h⟩
  intro n
  induction n with
  | zero => exact fun ⟨i,lt,_⟩ => False.elim (Nat.not_lt_zero i lt)
  | succ n ih =>
    intro e
    cases splitWindow P n with
    | inl f => exact ih f
    | inr small =>
      obtain ⟨i,lt,p⟩ := e
      exact ⟨i,p,fun k q => Nat.le_trans (Nat.le_of_lt_succ lt)
        (Nat.le_of_not_gt (fun hk => small ⟨k,hk,q⟩))⟩

abbrev nPrime (p : Nat) : Prop :=
  (nle 2 p → (∀ d : Nat, nDvd d p → (d = 1 → False) → d = p) → False) → False

theorem primeWindowIff
    (total : ∀ n, nEx (nTrace (fun i x => i.succ*x) n))
    (limit : ∀ n p x, nPrime p → nle n p →
      (∀ q, nPrime q → nle n q → nle p q) →
      nTrace (fun i x => i.succ*x) n x → nle p (x+1)) :
    (∀ n, nEx (fun p => nPair (nle n p) (nPrime p))) ↔
      ∀ n, ∃ p, n ≤ p ∧ primeNat p := by
  refine forall_congr' fun n => ?_
  let P := fun p => n ≤ p ∧ primeNat p
  have cut : ∀ i, P i → ∃ p, p < (facNat n + 1).succ ∧ P p := by
    intro i given
    obtain ⟨p,hp,least⟩ := leastGiven P given
    have bound := limit n p (facNat n) ((nPrimeIff _).mpr hp.2) ((nleIff _ _).mpr hp.1)
      (fun q hq ge => (nleIff _ _).mpr
        (least q ⟨(nleIff _ _).mp ge,(nPrimeIff _).mp hq⟩))
      ((nFactorialIff total n _).mpr rfl)
    exact ⟨p,Nat.lt_succ_of_le ((nleIff _ _).mp bound),hp⟩
  letI : Stable (∃ p, n ≤ p ∧ primeNat p) := byBound (P := P) _ cut
  exact nExistsIff fun p => nAndIff (nleIff n p) (nPrimeIff p)

-- Finset.card of a filtered range reduces to this list computation.
-- Work directly with it so theorems depend only on natural arithmetic.
def coprimeTest (n i : Nat) : Bool := decide (Nat.gcd n i = 1)
def phiNat (n : Nat) : Nat := ((List.range n).filter (coprimeTest n)).length

def tally (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => if p i then (tally p i).succ else tally p i

theorem filteredHead (p : Nat → Bool) (n : Nat) (xs : List Nat) :
    (n :: xs).filter p = if p n then n :: xs.filter p else xs.filter p := by
  have e : (n :: xs).filter p =
      (match p n with | true => n :: xs.filter p | false => xs.filter p) := rfl
  rw [e]
  cases p n <;> rfl

theorem tallyLength (p : Nat → Bool) (n : Nat) (xs : List Nat) :
    ((List.range.loop n xs).filter p).length = tally p n + (xs.filter p).length := by
  induction n generalizing xs with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    change ((List.range.loop n (n :: xs)).filter p).length = _
    rw [ih, filteredHead, tally]
    by_cases h : p n = true
    · rw [if_pos h,if_pos h,List.length_cons,Nat.succ_add,Nat.add_succ]
    · rw [if_neg h,if_neg h]

theorem phiValue (n : Nat) : phiNat n = tally (coprimeTest n) n :=
  tallyLength (coprimeTest n) n []

abbrev nCop (n i : Nat) := ∀ d : Nat, nDvd d n → nDvd d i → d = 1

abbrev nCount (n k z : Nat) :=
  nEx fun a => nEx fun b => nPair (nCell a b 0 0)
    (nPair (∀ i x, nle i.succ k → nCell a b i x →
      nPair (nCop n i → nCell a b i.succ x.succ)
        ((nCop n i → False) → nCell a b i.succ x))
      (nCell a b k z))

theorem readCount {n k z : Nat} (trace : nCount n k z) : z = tally (coprimeTest n) k := by
  apply Decidable.byContradiction
  intro bad
  apply trace
  intro a row
  apply row
  intro b cells
  apply cells
  intro first rest
  apply rest
  intro advance last
  have atIndex (i : Nat) (hi : i ≤ k) : nCell a b i (tally (coprimeTest n) i) := by
    induction i with
    | zero => exact first
    | succ i ih =>
      have step := advance i _ ((nltIff i k).mpr hi) (ih (Nat.le_of_lt hi))
      rw [tally]
      intro reject
      apply step
      intro yes no
      by_cases h : Nat.gcd n i = 1
      · rw [if_pos (show coprimeTest n i = true from decide_eq_true h)] at reject
        exact yes ((nCoprimeIff _ _).mpr h) reject
      · have miss : ¬ coprimeTest n i = true := fun e => h (of_decide_eq_true e)
        rw [if_neg miss] at reject
        exact no (fun c => h ((nCoprimeIff _ _).mp c)) reject
  exact bad (singleCell last (atIndex k (Nat.le_refl k)))

theorem nTotientIff (total : ∀ n, nEx (nCount n n)) (n z : Nat) :
    nCount n n z ↔ z = phiNat n :=
  ⟨fun h => (readCount h).trans (phiValue n).symm, fun e no => total n fun x h =>
    have eq : x = z := (readCount h).trans ((phiValue n).symm.trans e.symm)
    (eq ▸ h : nCount n n z) no⟩

-- The lexicographic recursion is made explicit so each equation uses
-- only WellFounded.fix_eq and the two elementary predecessor steps.
abbrev spot := (_ : Nat) ×' Nat
abbrev steps : WellFoundedRelation spot :=
  invImage (fun x => PSigma.casesOn x (fun a b => (a, b))) Prod.instWellFoundedRelation

def multiBody (x : spot) : ((y : spot) → steps.rel y x → Nat) → Nat :=
  PSigma.casesOn (motive := fun x => ((y : spot) → steps.rel y x → Nat) → Nat)
    x fun a b go =>
      (match (motive := (a b : Nat) → ((y : spot) → steps.rel y ⟨a,b⟩ → Nat) → Nat) a,b with
        | _, 0 => fun _ => 1
        | 0, _+1 => fun _ => 0
        | n+1, k+1 => fun f =>
          f ⟨n,k+1⟩ (Prod.Lex.left _ _ (Nat.lt_succ_self _)) +
          f ⟨n+1,k⟩ (Prod.Lex.right _ (Nat.lt_succ_self _))) go

def multiNat (m n : Nat) : Nat := steps.wf.fix (C := fun _ => Nat) multiBody ⟨m,n⟩

theorem multiZero (m : Nat) : multiNat m 0 = 1 := by
  unfold multiNat
  rw [WellFounded.fix_eq]
  rfl

theorem multiEmpty (n : Nat) : multiNat 0 (n+1) = 0 := by
  unfold multiNat
  rw [WellFounded.fix_eq]
  rfl

theorem multiAdd (m n : Nat) :
    multiNat (m+1) (n+1) = multiNat m (n+1) + multiNat (m+1) n := by
  unfold multiNat
  rw [WellFounded.fix_eq]
  rfl

theorem multiValue (m n : Nat) : multiNat m n = chooseNat (m+n-1) n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact multiZero 0
    | succ n =>
      rw [multiEmpty, Nat.zero_add]
      exact (chooseEmpty (Nat.lt_succ_self n)).symm
  | succ m ih =>
    induction n with
    | zero => rw [multiZero, chooseNat]
    | succ n inner =>
      rw [multiAdd, ih, inner]
      change chooseNat (m+n.succ-1) n.succ + chooseNat (m.succ+n-1) n =
        chooseNat (m.succ+n.succ-1) n.succ
      rw [Nat.succ_add m n, Nat.succ_add m n.succ, Nat.add_succ m n]
      change chooseNat (m+n) n.succ + chooseNat (m+n) n =
        chooseNat (m+n).succ n.succ
      rw [chooseNat, Nat.add_comm]

def ascend (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n+k) * ascend n k
def descend (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (n-k) * descend n k

theorem ascendSplit (r k : Nat) :
    facNat r * ascend (r+1) k = facNat (r+k) := by
  induction k with
  | zero => rw [ascend, Nat.mul_one, Nat.add_zero]
  | succ k ih =>
    rw [ascend, Nat.succ_add, mulSwap, ih, Nat.add_succ, facNat]

theorem descendSplit (n k r : Nat) (gap : k+r = n) :
    facNat r * descend n k = facNat n := by
  induction k generalizing r with
  | zero =>
    rw [Nat.zero_add] at gap
    subst r
    rw [descend, Nat.mul_one]
  | succ k ih =>
    have step : k + r.succ = n := (Nat.add_succ _ _).trans ((Nat.succ_add _ _).symm.trans gap)
    have e : n - k = r.succ := (readSub step).symm
    rw [descend, e, ← mulAssoc, Nat.mul_comm _ r.succ, ← facNat.eq_2, ih r.succ step]

theorem descendEmpty {n k : Nat} (h : n < k) : descend n k = 0 := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl e => subst n; rw [descend, Nat.sub_self, Nat.zero_mul]
    | inr lt => rw [descend, ih lt, Nat.mul_zero]

theorem descendValue (n k : Nat) : descend n k = facNat k * chooseNat n k := by
  by_cases h : k ≤ n
  · obtain ⟨r,e⟩ := Nat.le.dest h
    apply mulCancel (facPos r)
    rw [descendSplit _ _ _ e, ← mulAssoc, Nat.mul_comm (facNat r), facSplit _ _ _ e]
  · have lt := Nat.lt_of_not_ge h
    rw [descendEmpty lt, chooseEmpty lt, Nat.mul_zero]

theorem ascendValue (n k : Nat) : ascend n k = facNat k * multiNat n k := by
  cases n with
  | zero =>
    induction k with
    | zero => rw [ascend, multiZero, facNat.eq_1, Nat.mul_one]
    | succ k ih =>
      rw [ascend, ih, multiEmpty, Nat.mul_zero]
      cases k with
      | zero => rw [Nat.zero_add, Nat.zero_mul]
      | succ k => rw [multiEmpty, Nat.mul_zero, Nat.mul_zero]
  | succ n =>
    rw [multiValue, Nat.succ_add]
    change ascend n.succ k = facNat k * chooseNat (n+k) k
    apply mulCancel (facPos n)
    rw [ascendSplit, ← mulAssoc, Nat.mul_comm (facNat n), facSplit _ _ _ (Nat.add_comm k n)]

abbrev nMulti (n k z : Nat) := nEx fun row => nPair
  (nPair (nle 1 (n+k) → 1+row = n+k) (nle (n+k) 1 → row = 0))
  (nChoose row k z)

theorem nMultiIff (total : ∀ n, nEx (nFac n)) (n k z : Nat) :
    nMulti n k z ↔ z = multiNat n k := by
  rw [multiValue]
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro row pair
    apply pair
    intro sub chosen
    have e := (nsubIff (n+k) 1 row).mp sub
    subst row
    exact bad ((nChooseIff total _ _ _).mp chosen)
  · intro e reject
    exact reject (n+k-1) (fun f => f ((nsubIff _ _ _).mpr rfl) ((nChooseIff total _ _ _).mpr e))

def centralNat (n : Nat) := chooseNat (2*n) n

theorem nCentralIff (total : ∀ n, nEx (nFac n)) (n z : Nat) :
    nChoose (2*n) n z ↔ z = centralNat n :=
  nChooseIff total _ _ _

abbrev nOrdered (P : Nat → Prop) (k z : Nat) :=
  nEx fun f => nEx fun y => nPair (nFac k f) (nPair (P y) (z = f*y))

theorem nOrderedIff (total : ∀ n, nEx (nFac n)) {P : Nat → Prop}
    {x : Nat} (read : ∀ y, P y ↔ y = x) (k z : Nat) :
    nOrdered P k z ↔ z = facNat k * x := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply h
    intro f next
    apply next
    intro y row
    apply row
    intro fac last
    apply last
    intro chosen e
    have hf := (nFactorialIff total _ _).mp fac
    have hy := (read _).mp chosen
    subst f
    subst y
    exact bad e
  · intro e reject
    exact reject (facNat k) fun more =>
      more x (fun f => f ((nFactorialIff total _ _).mpr rfl) fun g => g ((read _).mpr rfl) e)

theorem nAscIff (total : ∀ n, nEx (nFac n)) (n k z : Nat) :
    nOrdered (nMulti n k) k z ↔ z = ascend n k := by
  rw [ascendValue]
  exact nOrderedIff total (nMultiIff total _ _) _ _

theorem nDescIff (total : ∀ n, nEx (nFac n)) (n k z : Nat) :
    nOrdered (nChoose n k) k z ↔ z = descend n k := by
  rw [descendValue]
  exact nOrderedIff total (nChooseIff total _ _) _ _

end Peanlib.Compare

namespace Peanlib.ValuationView
open Peanlib.Compare

def maxPowDvdDiv (p n : Nat) : Nat × Nat :=
  if H : 1 < p ∧ n ≠ 0 then
    go p H
  else
    (0, n)
  where
  go (p : Nat) (hp : 1 < p ∧ n ≠ 0) :=
    if hmod : n % p = 0 then
      let (e, q) := go (p * p) ⟨Nat.lt_of_lt_of_le hp.1 (by
        have h := Nat.mul_le_mul_left p (Nat.le_of_lt hp.1)
        rw [Nat.mul_one] at h
        exact h), hp.2⟩
      if q % p = 0 then (2 * e + 1, q / p) else (2 * e, q)
    else
      (0, n)
  termination_by n / p
  decreasing_by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
    have he : p * (n / p) = n := by
      have h := splitNat hp0 n
      rw [hmod, Nat.add_zero] at h
      exact h
    have hmul : p * (p * (n / (p*p))) ≤ p * (n / p) := by
      rw [← mulAssoc, he]
      exact divLower n (p*p)
    have hprle : p * (n / (p*p)) ≤ n / p :=
      Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge hmul (Nat.mul_lt_mul_of_pos_left h hp0))
    have qpos : 0 < n / p := Nat.zero_lt_of_ne_zero (fun hq => hp.2 (by
      rw [hq, Nat.mul_zero] at he
      exact he.symm))
    by_cases hr : n / (p*p) = 0
    · rw [hr]; exact qpos
    · have hlt := Nat.mul_lt_mul_of_pos_right hp.1 (Nat.zero_lt_of_ne_zero hr)
      rw [Nat.one_mul] at hlt
      exact Nat.lt_of_lt_of_le hlt hprle

def padicValNat (p n : Nat) : Nat := (maxPowDvdDiv p n).1
def divMaxPow (n p : Nat) : Nat := (maxPowDvdDiv p n).2

end Peanlib.ValuationView





namespace Peanlib.ValuationView
open Peanlib.Compare

abbrev Args (n : Nat) := (p : Nat) ×' 1 < p ∧ n ≠ 0
abbrev measure (n : Nat) (x : Args n) := n / x.1

theorem bigSq {n p : Nat} (hp : 1 < p ∧ n ≠ 0) : 1 < p*p ∧ n ≠ 0 := ⟨Nat.lt_of_lt_of_le hp.1 (by
  have h := Nat.mul_le_mul_left p (Nat.le_of_lt hp.1)
  rw [Nat.mul_one] at h
  exact h), hp.2⟩

theorem decreasing {n p : Nat} (hp : 1 < p ∧ n ≠ 0) (hmod : n % p = 0) : n / (p*p) < n / p := by
    have hp0 : 0 < p := Nat.lt_trans Nat.zero_lt_one hp.1
    have he : p * (n / p) = n := by
      have h := splitNat hp0 n
      rw [hmod, Nat.add_zero] at h
      exact h
    have hmul : p * (p * (n / (p*p))) ≤ p * (n / p) := by
      rw [← mulAssoc, he]
      exact divLower n (p*p)
    have hprle : p * (n / (p*p)) ≤ n / p :=
      Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge hmul (Nat.mul_lt_mul_of_pos_left h hp0))
    have qpos : 0 < n / p := Nat.zero_lt_of_ne_zero (fun hq => hp.2 (by
      rw [hq, Nat.mul_zero] at he
      exact he.symm))
    by_cases hr : n / (p*p) = 0
    · rw [hr]; exact qpos
    · have hlt := Nat.mul_lt_mul_of_pos_right hp.1 (Nat.zero_lt_of_ne_zero hr)
      rw [Nat.one_mul] at hlt
      exact Nat.lt_of_lt_of_le hlt hprle

def step (n : Nat) (x : Args n) (rec : (y : Args n) → InvImage (fun a b : Nat => a < b) (measure n) y x → Nat × Nat) : Nat × Nat :=
  match x with
  | ⟨p,hp⟩ => if hmod : n % p = 0 then
      let (e,q) := rec ⟨p*p,bigSq hp⟩ (decreasing hp hmod)
      if q % p = 0 then (2*e+1,q/p) else (2*e,q)
    else (0,n)

abbrev fuel (n f : Nat) (x : Args n) (h : measure n x < f) : Nat × Nat :=
  WellFounded.Nat.fix.go (measure n) (step n) f x h

def Spec (n p : Nat) (r : Nat × Nat) : Prop := p^r.1 * r.2 = n ∧ ¬ p ∣ r.2

theorem stepSpec {n : Nat} (x : Args n)
    (rec : (y : Args n) → InvImage (fun a b : Nat => a < b) (measure n) y x → Nat × Nat)
    (ih : ∀ y h, Spec n y.1 (rec y h)) : Spec n x.1 (step n x rec) := by
  cases x with
  | mk p hp =>
    change Spec n p (if hmod : n % p = 0 then
      match rec ⟨p*p,bigSq hp⟩ (decreasing hp hmod) with
      | (e,q) => if q % p = 0 then (2*e+1,q/p) else (2*e,q)
      else (0,n))
    by_cases hmod : n % p = 0
    · rw [dif_pos hmod]
      let z : Args n := ⟨p*p,bigSq hp⟩
      have ih' := ih z (decreasing hp hmod)
      cases hq : rec z (decreasing hp hmod) with
      | mk e q =>
        change Spec n (p*p) (rec z (decreasing hp hmod)) at ih'
        rw [hq] at ih'
        change (p*p)^e * q = n ∧ ¬ (p*p) ∣ q at ih'
        change Spec n p (if q % p = 0 then (2*e+1,q/p) else (2*e,q))
        by_cases hqp : q % p = 0
        · rw [if_pos hqp]
          have hsplit := splitNat (Nat.lt_trans Nat.zero_lt_one hp.1) q
          rw [hqp,Nat.add_zero] at hsplit
          constructor
          · change p^(2*e+1)*(q/p)=n
            rw [Nat.pow_succ,powDouble,mulAssoc,hsplit]
            exact ih'.1
          · intro h
            obtain ⟨t,ht⟩ := h
            apply ih'.2
            refine ⟨t, ?_⟩
            change q / p = p * t at ht
            rw [← hsplit,ht,← mulAssoc]
        · rw [if_neg hqp]
          constructor
          · change p^(2*e)*q = n
            rw [powDouble]
            exact ih'.1
          · exact fun h => hqp ((dvdMod p q).mp h)
    · rw [dif_neg hmod]
      exact ⟨Nat.one_mul _, fun h => hmod ((dvdMod p n).mp h)⟩

theorem fuelSpec (n f : Nat) (x : Args n) (h : measure n x < f) : Spec n x.1 (fuel n f x h) := by
  induction f generalizing x with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    change Spec n x.1 (step n x (fun y hy => fuel n k y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ h))))
    exact stepSpec x _ (fun y hy => ih y _)

theorem goSpec (n p : Nat) (hp : 1 < p ∧ n ≠ 0) : Spec n p (maxPowDvdDiv.go n p hp) := by
  let x : Args n := ⟨p,hp⟩
  delta maxPowDvdDiv.go maxPowDvdDiv.go._unary
  change Spec n p (WellFounded.Nat.fix (measure n) (step n) x)
  change Spec n p (fuel n (WellFounded.Nat.eager (measure n x+1)) x _)
  exact fuelSpec n _ x _

end Peanlib.ValuationView






namespace Peanlib.ValuationView
open Peanlib.Compare

def PlainJoint (p n e q : Nat) : Prop := (p ≤ 1 → e = 0) ∧ (n = 0 → e = 0) ∧
  (p^e*q = n) ∧ (1 < p → n ≠ 0 → ¬p ∣ q)

theorem wholeSpec (p n : Nat) : PlainJoint p n (padicValNat p n) (divMaxPow n p) := by
  unfold padicValNat divMaxPow
  by_cases h : 1 < p ∧ n ≠ 0
  · rw [maxPowDvdDiv.eq_1, dif_pos h]
    have step := goSpec n p h
    exact ⟨fun small => False.elim (Nat.not_lt_of_ge small h.1),fun zero => False.elim (h.2 zero),step.1, fun _ _ => step.2⟩
  · rw [maxPowDvdDiv.eq_1, dif_neg h]
    exact ⟨fun _ => rfl,fun _ => rfl,Nat.one_mul n,fun big nonzero => False.elim (h ⟨big,nonzero⟩)⟩

theorem powAdd (p a b : Nat) : p^(a+b) = p^a*p^b := by
  induction b with
  | zero => exact (Nat.mul_one _).symm
  | succ k ih =>
    rw [Nat.add_succ,Nat.pow_succ,Nat.pow_succ,ih,mulAssoc]

theorem exponentLe {p n e q f r : Nat} (hp : 1 < p)
    (he : p^e*q = n) (hf : p^f*r = n) (hr : ¬p ∣ r) : e ≤ f := by
  apply Nat.le_of_not_gt
  intro h
  obtain ⟨k,hk⟩ := Nat.le.dest h
  have hp0 := Nat.lt_trans Nat.zero_lt_one hp
  have hmul : p^f * (p*(p^k*q)) = p^f*r := calc
    _ = ((p^f*p)*p^k)*q := by rw [mulAssoc (p^f*p) (p^k) q, mulAssoc (p^f) p (p^k*q)]
    _ = p^e*q := by rw [← Nat.pow_succ, ← powAdd, hk]
    _ = n := he
    _ = p^f*r := hf.symm
  exact hr ⟨p^k*q,(mulCancel (Nat.pow_pos hp0) hmul).symm⟩

theorem sameJoint {p n e q f r : Nat} (h : PlainJoint p n e q) (g : PlainJoint p n f r) : e = f ∧ q = r := by
  by_cases small : p ≤ 1
  · have e0 := h.1 small
    have f0 := g.1 small
    subst e; subst f
    exact ⟨rfl, ((Nat.one_mul q).symm.trans (h.2.2.1.trans (g.2.2.1.symm.trans (Nat.one_mul r))))⟩
  · by_cases hn : n = 0
    · have e0 := h.2.1 hn
      have f0 := g.2.1 hn
      subst e; subst f
      exact ⟨rfl, ((Nat.one_mul q).symm.trans (h.2.2.1.trans (g.2.2.1.symm.trans (Nat.one_mul r))))⟩
    · have hp := Nat.lt_of_not_ge small
      have e0 := Nat.le_antisymm (exponentLe hp h.2.2.1 g.2.2.1 (g.2.2.2 hp hn))
        (exponentLe hp g.2.2.1 h.2.2.1 (h.2.2.2 hp hn))
      subst f
      exact ⟨rfl,mulCancel (Nat.pow_pos (Nat.lt_trans Nat.zero_lt_one hp)) (h.2.2.1.trans g.2.2.1.symm)⟩

abbrev nProduct (p n e q : Nat) := nEx fun u => nPair (nTrace (fun _ x => x*p) e u) (u*q=n)
abbrev nJoint (p n e q : Nat) := nPair (nle p 1 → e=0) (nPair (n=0 → e=0)
  (nPair (nProduct p n e q) (nle 2 p → (n=0 → False) → nDvd p q → False)))
abbrev nVal (p n e : Nat) := nEx fun q => nJoint p n e q
abbrev nStrip (n p q : Nat) := nEx fun e => nJoint p n e q

theorem nProductIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (p n e q : Nat) : nProduct p n e q ↔ p^e*q=n := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro u hu
    apply hu
    intro htrace he
    have eq := (nPowerIff total _ _ _).mp htrace
    exact no (eq ▸ he)
  · intro he no
    apply no (p^e)
    intro k
    exact k ((nPowerIff total _ _ _).mpr rfl) he

theorem nJointIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (p n e q : Nat) : nJoint p n e q ↔ PlainJoint p n e q :=
  nAndIff (imp_congr (nleIff p 1) Iff.rfl) (nAndIff Iff.rfl
    (nAndIff (nProductIff total p n e q) (imp_congr (nltIff 1 p) (imp_congr Iff.rfl (imp_congr (nDvdIff p q) Iff.rfl)))))

theorem nValIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (p n e : Nat) : nVal p n e ↔ e = padicValNat p n := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro q hq
    exact no (sameJoint ((nJointIff total p n e q).mp hq) (wholeSpec p n)).1
  · intro eq no
    subst e
    exact no (divMaxPow n p) ((nJointIff total _ _ _ _).mpr (wholeSpec p n))

theorem nStripIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (n p q : Nat) : nStrip n p q ↔ q = divMaxPow n p := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro no
    apply h
    intro e he
    exact no (sameJoint ((nJointIff total p n e q).mp he) (wholeSpec p n)).2
  · intro eq no
    subst q
    exact no (padicValNat p n) ((nJointIff total _ _ _ _).mpr (wholeSpec p n))

end Peanlib.ValuationView






namespace Peanlib.ValuationView
open Peanlib.Compare

def PrimeBound (p : Nat) := 2 ≤ p ∧ ∀ m : Nat, 2 ≤ m → m < p → ¬ m ∣ p

theorem primeBoundIff (p : Nat) : primeNat p ↔ PrimeBound p := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro m hm ml md
    cases h.2 m md with
    | inl e =>
      rw [e] at hm
      exact Nat.not_lt_of_ge hm (show 1 < 2 from Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 0)))
    | inr e => exact Nat.not_lt_of_ge (Nat.le_of_eq e.symm) ml
  · intro h
    refine ⟨h.1, ?_⟩
    intro d hd
    by_cases h1 : d = 1
    · exact Or.inl h1
    · apply Or.inr
      apply Nat.le_antisymm (dvdSmaller hd (Nat.ne_of_gt (Nat.lt_of_succ_lt h.1)))
      apply Nat.le_of_not_gt
      intro dl
      have d0 : d ≠ 0 := fun e => by
        obtain ⟨k,hk⟩ := hd
        rw [e,Nat.zero_mul] at hk
        exact Nat.not_lt_of_ge (Nat.le_of_eq hk) (Nat.lt_of_succ_lt h.1)
      have d2 : 2 ≤ d := Nat.lt_of_le_of_ne (Nat.zero_lt_of_ne_zero d0) (fun h => h1 h.symm)
      exact h.2 d d2 dl hd

theorem loHiIff (lo hi : Nat) (P : Nat → Prop) :
    (∀ x, hi > x → lo ≤ x → P x) ↔ (∀ x, x < hi-lo → P (lo+x)) := by
  constructor
  · intro h x hx
    by_cases hl : lo ≤ hi
    · apply h (lo+x)
      · have t := Nat.add_lt_add_left hx lo
        rw [addSub hl] at t
        exact t
      · exact Nat.le_add_right _ _
    · have e := subZero (Nat.le_of_not_ge hl)
      rw [e] at hx
      exact False.elim (Nat.not_lt_zero _ hx)
  · intro h x hx hl
    have hlhi := Nat.le_trans hl (Nat.le_of_lt hx)
    have t : lo+(x-lo) < lo+(hi-lo) := by rw [addSub hl,addSub hlhi]; exact hx
    have u := h (x-lo) (Nat.lt_of_add_lt_add_left t)
    rw [addSub hl] at u
    exact u

theorem loHiIff' (lo hi : Nat) (P : Nat → Prop) :
    (∀ x, lo ≤ x → x < hi → P x) ↔ (∀ x, x < hi-lo → P (lo+x)) :=
  ⟨fun h => (loHiIff lo hi P).mp (fun x a b => h x b a),fun h x a b => (loHiIff lo hi P).mpr h x b a⟩

def cleanDvd (a n : Nat) : Decidable (a ∣ n) :=
  @decidable_of_decidable_of_iff (n%a=0) (a∣n) (instDecidableEqNat _ _) (dvdMod a n).symm

def cleanLoHi (lo hi : Nat) (P : Nat → Prop) [d : DecidablePred P] : Decidable (∀ x, lo ≤ x → x < hi → P x) :=
  @decidable_of_iff _ _ (loHiIff' lo hi P).symm (@Nat.decidableBallLT (hi-lo) (fun x _ => P (lo+x)) (fun n _ => d (lo+n)))

def boundDecision (p : Nat) : Decidable (PrimeBound p) :=
  @instDecidableAnd _ _ (Nat.decLe 2 p) (@cleanLoHi 2 p (fun m => ¬m ∣ p) (fun a => @instDecidableNot _ (cleanDvd a p)))

def primeDecision (p : Nat) : Decidable (primeNat p) := @decidable_of_iff' _ _ (primeBoundIff p) (boundDecision p)

def scalarFactor (n p : Nat) : Nat := @ite Nat (primeNat p) (primeDecision p) (padicValNat p n) 0

end Peanlib.ValuationView








namespace Peanlib.ValuationView
open Peanlib.Compare
abbrev nPr (p:Nat) := nPair (nle 2 p) (∀ d : Nat, nDvd d p → (d=1 → False) → d=p)
abbrev nScalarFactor (n p e : Nat) := nPair (nPr p → nVal p n e) ((nPr p → False) → e=0)

theorem nScalarFactorIff (total : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (n p e : Nat) :
    nScalarFactor n p e ↔ e = scalarFactor n p := by
  have interpretation : nScalarFactor n p e ↔ ((primeNat p → e = padicValNat p n) ∧ ((primeNat p → False) → e = 0)) := nAndIff (imp_congr (nPrimeIff p) (nValIff total p n e))
    (imp_congr (imp_congr (nPrimeIff p) Iff.rfl) Iff.rfl)
  constructor
  · intro h
    have h' := interpretation.mp h
    cases primeDecision p with
    | isTrue hp => unfold scalarFactor; rw [if_pos hp]; exact h'.1 hp
    | isFalse hp => unfold scalarFactor; rw [if_neg hp]; exact h'.2 hp
  · intro h
    apply interpretation.mpr
    constructor
    · intro hp; unfold scalarFactor at h; rw [if_pos hp] at h; exact h
    · intro hp; unfold scalarFactor at h; rw [if_neg hp] at h; exact h
end Peanlib.ValuationView


-- Assemble the very same natural multiplication, identity and powers.
-- Only the proof fields differ from Mathlib's instance. Proof irrelevance
-- is built into the kernel, which checks conversion below.
namespace Peanlib.MathlibView
open Peanlib.Compare

@[instance_reducible] def natMonoid : Monoid Nat where
  mul := Nat.mul
  mul_assoc := Peanlib.Compare.mulAssoc
  one := 1
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  npow := fun m n => Nat.pow n m
  npow_zero := Nat.pow_zero
  npow_succ := fun n x => Nat.pow_succ x n

abbrev unit (a : Nat) := @IsUnit Nat natMonoid a
abbrev prime (a : Nat) := @Irreducible Nat natMonoid a

theorem unitIff (n : Nat) : unit n ↔ n = 1 := by
  constructor
  · rintro ⟨u,rfl⟩
    exact dvdEqual (a := u.val) (b := 1) ⟨u.inv,u.val_inv.symm⟩ ⟨u.val,(Nat.one_mul _).symm⟩
  · intro e
    subst n
    exact ⟨⟨1,1,rfl,rfl⟩,rfl⟩

theorem lower (n : Nat) (h : prime n) : 1 < n := by
  cases n with
  | zero =>
    have f : ¬unit 0 := fun u => Nat.noConfusion ((unitIff 0).mp u)
    exact False.elim ((h.isUnit_or_isUnit (a := 0) (b := 0) rfl).elim f f)
  | succ n =>
    cases n with
    | zero => exact False.elim (h.not_isUnit ((unitIff _).mpr rfl))
    | succ n => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

theorem primeIff (n : Nat) : primeNat n ↔ prime n := by
  constructor
  · intro h
    refine ⟨fun u => Nat.ne_of_gt h.1 ((unitIff n).mp u),?_⟩
    intro a b e
    have e' : n = a*b := e
    cases h.2 a ⟨b,e'⟩ with
    | inl one => exact .inl ((unitIff a).mpr one)
    | inr full =>
      have pos : 0 < n := Nat.lt_trans (Nat.succ_pos 0) h.1
      subst a
      exact .inr ((unitIff b).mpr (mulCancel pos (e'.symm.trans (Nat.mul_one n).symm)))
  · intro h
    refine ⟨lower n h,?_⟩
    rintro d ⟨k,e⟩
    cases h.isUnit_or_isUnit (a := d) (b := k) e with
    | inl u => exact .inl ((unitIff d).mp u)
    | inr u =>
      have one := (unitIff k).mp u
      exact .inr ((Nat.mul_one d).symm.trans ((congrArg (d * ·) one.symm).trans e.symm))

theorem mapIff {A B C D : Prop} (x : A ↔ C) (y : B ↔ D) : (A ↔ B) ↔ (C ↔ D) :=
  ⟨fun h => x.symm.trans (h.trans y), fun h => x.trans (h.trans y.symm)⟩

end Peanlib.MathlibView

namespace Peanlib.FactorizationView
open Peanlib.Compare Peanlib.ValuationView

def primeDecision (p : Nat) : Decidable (Peanlib.MathlibView.prime p) :=
  @decidable_of_iff' _ _ ((Peanlib.MathlibView.primeIff p).symm.trans (primeBoundIff p)) (boundDecision p)

def scalarFactor (n p : Nat) : Nat := @ite Nat (Peanlib.MathlibView.prime p) (primeDecision p) (Peanlib.ValuationView.padicValNat p n) 0

theorem scalarFactorEq (n p : Nat) : scalarFactor n p = Peanlib.ValuationView.scalarFactor n p := by
  cases Peanlib.ValuationView.primeDecision p with
  | isTrue h =>
    unfold scalarFactor Peanlib.ValuationView.scalarFactor
    rw [if_pos ((Peanlib.MathlibView.primeIff p).mp h), if_pos h]
  | isFalse h =>
    unfold scalarFactor Peanlib.ValuationView.scalarFactor
    rw [if_neg (fun hp => h ((Peanlib.MathlibView.primeIff p).mpr hp)), if_neg h]

def rawScalar (n p : Nat) : Nat := Nat.factorization n p

end Peanlib.FactorizationView

namespace Peanlib.ScopeListSum

abbrev DivPrimeGraph (p : Nat) := NPair (NLt 1 p) (∀ d : Nat,DvdGraphPA d p→d≠1→d=p)
abbrev DivPrimePowLaw := ∀ p : Nat, DivPrimeGraph p→∀ k n d : Nat,PowerGraphPA p k n→DvdGraphPA d n→
    NEx (fun j=>NPair (NLe j k) (PowerGraphPA p j d))
abbrev DivPowerDvdLaw := ∀ p k m x y : Nat,NLe k m→PowerGraphPA p k x→PowerGraphPA p m y→DvdGraphPA x y
abbrev DivPowerStrictLaw := ∀ p k m x y : Nat,NLt 1 p→NLt k m→PowerGraphPA p k x→PowerGraphPA p m y→NLt x y
abbrev DivPowerMulLaw := ∀ p n x : Nat,PowerGraphPA p n x→∀ m y : Nat,PowerGraphPA x m y→PowerGraphPA p (n*m) y
abbrev CleanNatPrime := Peanlib.MathlibView.prime

theorem divPrimeGraphValue (p : Nat) (hp:CleanNatPrime p) : DivPrimeGraph p :=
  (Peanlib.Compare.nPrimeIff p).mpr ((Peanlib.MathlibView.primeIff p).mpr hp)

def boundedDivisorEx (P : Nat→Prop) (d : ∀ p,Decidable (P p)) : (n : Nat)→Decidable (∃ p : Nat,p<n ∧ P p)
  | 0 => isFalse (fun ⟨p,h,_⟩=>Nat.not_lt_zero p h)
  | k+1 =>
    match d k,boundedDivisorEx P d k with
    | isTrue h,_ => isTrue ⟨k,Nat.lt_succ_self _,h⟩
    | _,isTrue h => isTrue (by obtain ⟨p,lt,hp⟩ := h; exact ⟨p,Nat.lt_trans lt (Nat.lt_succ_self _),hp⟩)
    | isFalse no,isFalse prev => isFalse (by
        rintro ⟨p,lt,hp⟩
        by_cases e:p=k
        · exact no (Eq.mp (congrArg P e) hp)
        · exact prev ⟨p,Nat.lt_of_le_of_ne (Nat.le_of_lt_succ lt) e,hp⟩)

theorem divisorPrimePowExponent (app : AppendLaw) (law : DivPrimePowLaw)
    (p k d : Nat) (hp:CleanNatPrime p) (h:d∣Nat.pow p k) :
    ∃ j : Nat,j≤k ∧ d=Nat.pow p j := by
  have bounded : ∃ j : Nat,j<k+1 ∧ d=Nat.pow p j := by
    let : Decidable (∃ j : Nat,j<k+1 ∧ d=Nat.pow p j) := boundedDivisorEx (fun j=>d=Nat.pow p j) (fun j=>Nat.decEq _ _) (k+1)
    apply Decidable.byContradiction
    intro bad
    apply law p (divPrimeGraphValue p hp) k (Nat.pow p k) d (powGraphPA app p k) (divisorDvdGraph h)
    intro j parts
    apply parts
    intro le pow
    exact bad ⟨j,Nat.lt_succ_of_le ((nLeIff _ _).mp le),powerGraphValue p j d pow⟩
  obtain ⟨j,hj,e⟩ := bounded
  exact ⟨j,Nat.le_of_lt_succ hj,e⟩

theorem divisorPowerPos (app : AppendLaw) (law : SigmaPowerPosLaw) (p k : Nat) (hp:CleanNatPrime p) :
    0<Nat.pow p k :=
  (nLtIff _ _).mp (law p ((nLtIff _ _).mpr (Nat.lt_trans (Nat.zero_lt_succ _) (Peanlib.MathlibView.lower p hp))) k _ (powGraphPA app p k))

theorem divisorPowerDvd (app : AppendLaw) (law : DivPowerDvdLaw) (p j k : Nat) (h:j≤k) : Nat.pow p j∣Nat.pow p k :=
  divisorDvdValue (law p j k _ _ ((nLeIff _ _).mpr h) (powGraphPA app p j) (powGraphPA app p k))

theorem divisorPowerStrict (app : AppendLaw) (law : DivPowerStrictLaw) (p j k : Nat) (hp:CleanNatPrime p) (h:j<k) :
    Nat.pow p j<Nat.pow p k :=
  (nLtIff _ _).mp (law p j k _ _ ((nLtIff _ _).mpr (Peanlib.MathlibView.lower p hp)) ((nLtIff _ _).mpr h) (powGraphPA app p j) (powGraphPA app p k))

theorem divisorPrimePowMem (app : AppendLaw) (bounds : DivScalarBoundsLaw) (powerLaw : DivPrimePowLaw)
    (posLaw : SigmaPowerPosLaw) (dvdLaw : DivPowerDvdLaw)
    (p k d : Nat) (hp:CleanNatPrime p) :
    d∈divisorNatList (Nat.pow p k) ↔ ∃ j : Nat,j≤k ∧ d=Nat.pow p j := by
  constructor
  · intro h
    exact divisorPrimePowExponent app powerLaw p k d hp (divNatPosBound h).2.2
  · intro h
    obtain ⟨j,hj,e⟩ := h
    exact divScalarBackward bounds (Nat.pow p k) d (Eq.mpr (congrArg (fun t=>t∣Nat.pow p k) e) (divisorPowerDvd app dvdLaw p j k hj))
      (Nat.ne_of_gt (divisorPowerPos app posLaw p k hp))

theorem properPrimePowMem (app : AppendLaw) (bounds : DivScalarBoundsLaw) (powerLaw : DivPrimePowLaw)
    (dvdLaw : DivPowerDvdLaw) (strictLaw : DivPowerStrictLaw)
    (p k d : Nat) (hp:CleanNatPrime p) :
    d∈properDivisorNatList (Nat.pow p k) ↔ ∃ j : Nat,j<k ∧ d=Nat.pow p j := by
  constructor
  · intro h
    have mem := properScalarForward (Nat.pow p k) d h
    obtain ⟨j,hj,e⟩ := divisorPrimePowExponent app powerLaw p k d hp mem.1
    have ne : j≠k := fun eq=>Nat.ne_of_lt mem.2 (e.trans (congrArg (Nat.pow p) eq))
    exact ⟨j,Nat.lt_of_le_of_ne hj ne,e⟩
  · intro ⟨j,hj,e⟩
    exact properScalarBackward bounds _ _ (Eq.mpr (congrArg (fun v=>v∣Nat.pow p k) e) (divisorPowerDvd app dvdLaw p j k (Nat.le_of_lt hj)))
      (Eq.mpr (congrArg (fun v=>v<Nat.pow p k) e) (divisorPowerStrict app strictLaw p j k hp hj))

theorem divNatFilterPairwise (n : Nat) (l : List Nat) (h : l.Pairwise (·<·)) :
    (divNatFilter n l).Pairwise (·<·) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a l rel hs ih =>
    rw [divNatFilterStep]
    let : Decidable (a∣n) := cleanDvdDec a n
    by_cases h:a∣n
    · rw [show @decide (a∣n) (cleanDvdDec a n)=true from decide_eq_true h]
      exact List.Pairwise.cons (fun x hx=>rel x ((divNatFilterMem n l x).mp hx).1) ih
    · rw [show @decide (a∣n) (cleanDvdDec a n)=false from decide_eq_false h]
      exact ih

theorem cleanRangeLoopAppend (k : Nat) (l : List Nat) :
    List.range.loop k l=List.range' 0 k++l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    change List.range.loop k (k::l)=List.range' 0 (k+1)++l
    have e := divisorRangeSnoc 0 k
    have eq := e.trans (congrArg (fun t=>List.range' 0 k++[t]) (Nat.zero_add k))
    exact (ih (k::l)).trans ((pairAppendAssoc (List.range' 0 k) [k] l).symm.trans (congrArg (·++l) eq.symm))

theorem cleanAppendNilNat (l : List Nat) : l++[]=l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem cleanRangeRange' (k : Nat) : List.range k=List.range' 0 k :=
  (cleanRangeLoopAppend k []).trans (cleanAppendNilNat _)

theorem cleanRangeMem (k d : Nat) : d∈List.range k ↔ d<k := by
  rw [cleanRangeRange']
  constructor
  · intro h
    exact Eq.mp (congrArg (Nat.lt d) (Nat.zero_add k)) ((divisorRangeMem 0 k d).mp h).2
  · intro h
    exact (divisorRangeMem 0 k d).mpr ⟨Nat.zero_le _,Eq.mpr (congrArg (Nat.lt d) (Nat.zero_add k)) h⟩

theorem powerRangeMem (p k d : Nat) :
    d∈(List.range (k+1)).map (fun j=>Nat.pow p j) ↔ ∃ j : Nat,j≤k ∧ d=Nat.pow p j := by
  constructor
  · intro h
    obtain ⟨j,hj,e⟩ := sigmaMapOrigin (Nat.pow p) (List.range (k+1)) h
    exact ⟨j,Nat.le_of_lt_succ ((cleanRangeMem (k+1) j).mp hj),e⟩
  · intro ⟨j,hj,e⟩
    exact Eq.mpr (congrArg (fun t=>t∈(List.range (k+1)).map (Nat.pow p)) e)
      (sigmaMapMember (Nat.pow p) ((cleanRangeMem (k+1) j).mpr (Nat.lt_succ_of_le hj)))

theorem ascendingNatExt (l r : List Nat) (hl : l.Pairwise (·<·)) (hr : r.Pairwise (·<·))
    (h : ∀ p,p∈l↔p∈r) : l=r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons b r => exact False.elim (by have e := (h b).mpr (List.Mem.head _); cases e)
  | cons a l ih =>
    cases r with
    | nil => exact False.elim (by have e := (h a).mp (List.Mem.head _); cases e)
    | cons b r =>
      have la := pairwiseConsData hl
      have rb := pairwiseConsData hr
      have ab := (h a).mp (List.Mem.head _)
      have ba := (h b).mpr (List.Mem.head _)
      have e : a=b := by
        apply Decidable.byContradiction
        intro ne
        have al : a∈r := (genericConsCases ab).elim (fun e=>False.elim (ne e)) id
        have bl : b∈l := (genericConsCases ba).elim (fun e=>False.elim (ne e.symm)) id
        exact Nat.not_lt_of_ge (Nat.le_of_lt (rb.1 a al)) (la.1 b bl)
      subst b
      apply congrArg (List.cons a)
      apply ih r la.2 rb.2
      intro p
      constructor
      · intro hp
        have hm := (h p).mp (List.Mem.tail a hp)
        cases genericConsCases hm with
        | inl e => exact False.elim (Nat.ne_of_lt (la.1 p hp) e.symm)
        | inr ht => exact ht
      · intro hp
        have hm := (h p).mpr (List.Mem.tail a hp)
        cases genericConsCases hm with
        | inl e => exact False.elim (Nat.ne_of_lt (rb.1 p hp) e.symm)
        | inr ht => exact ht

theorem divisorPrimePowListEq (app : AppendLaw) (bounds : DivScalarBoundsLaw) (indexOrder : DivPairStrictLaw)
    (powerLaw : DivPrimePowLaw) (posLaw : SigmaPowerPosLaw) (dvdLaw : DivPowerDvdLaw) (strictLaw : DivPowerStrictLaw)
    (p k : Nat) (hp:CleanNatPrime p) :
    divisorNatList (Nat.pow p k)=(List.range (k+1)).map (Nat.pow p) := by
  apply ascendingNatExt
  · exact divNatFilterPairwise _ _ (divisorRangeStrict indexOrder 1 (Nat.pow p k))
  · apply pairwiseMapValue (R:=fun a b : Nat=>a<b) (Nat.pow p)
    have h : (List.range (k+1)).Pairwise (·<·) :=
      Eq.mpr (congrArg (List.Pairwise (·<·)) (cleanRangeRange' (k+1))) (divisorRangeStrict indexOrder 0 (k+1))
    exact pairwiseOnMembers h (fun a b _ _ h=>divisorPowerStrict app strictLaw p a b hp h)
  · intro d
    exact (divisorPrimePowMem app bounds powerLaw posLaw dvdLaw p k d hp).trans (powerRangeMem p k d).symm

theorem divisorPowerMulValue (app : AppendLaw) (law : DivPowerMulLaw) (p j k : Nat) :
    Nat.pow (Nat.pow p j) k=Nat.pow p (j*k) :=
  powerGraphValue p (j*k) _ (law p j _ (powGraphPA app p j) k _ (powGraphPA app (Nat.pow p j) k))

theorem divisorPowerMapCompose (app : AppendLaw) (law : DivPowerMulLaw) (p k : Nat) (l : List Nat) :
    (l.map (Nat.pow p)).map (fun d=>Nat.pow d k)=l.map (fun j=>Nat.pow p (j*k)) := by
  induction l with
  | nil => rfl
  | cons j l ih => exact congrArg₂ List.cons (divisorPowerMulValue app law p j k) ih

theorem divisorSigmaPrimePow (app : AppendLaw) (bounds : DivScalarBoundsLaw) (indexOrder : DivPairStrictLaw)
    (powerLaw : DivPrimePowLaw) (posLaw : SigmaPowerPosLaw) (dvdLaw : DivPowerDvdLaw)
    (strictLaw : DivPowerStrictLaw) (mulLaw : DivPowerMulLaw) (k p i : Nat) (hp:CleanNatPrime p) :
    divisorSigma k (Nat.pow p i)=sumNat ((List.range (i+1)).map (fun j=>Nat.pow p (j*k))) :=
  (congrArg (fun l : List Nat=>sumNat (l.map (fun d=>Nat.pow d k))) (divisorPrimePowListEq app bounds indexOrder powerLaw posLaw dvdLaw strictLaw p i hp)).trans
    (congrArg sumNat (divisorPowerMapCompose app mulLaw p k (List.range (i+1))))

end Peanlib.ScopeListSum


namespace Peanlib.ScopeListSum

abbrev CountGraph := Peanlib.Compare.nCount
abbrev CleanPhi := Peanlib.Compare.phiNat
abbrev CountTotal := ∀ n k : Nat,NEx (CountGraph n k)
abbrev PhiTotal := ∀ n : Nat,NEx (CountGraph n n)
abbrev CountPeriodLaw := ∀ a t : Nat,CountGraph a a t→∀ k y : Nat,CountGraph a k y→CountGraph a (a+k) (t+y)
abbrev CountShiftMultipleLaw := ∀ a k t x : Nat,CountGraph a a t→CountGraph a k x→
  ∀ m : Nat,CountGraph a (k+a*m) (x+t*m)
abbrev CountShiftBoundLaw := ∀ a k n q t x z : Nat,NLt 0 a→QGraphPA n a q→CountGraph a a t→
  CountGraph a k x→CountGraph a (k+n) z→NLe z (x+t*(q+1))

def intervalCoprime (a k w : Nat) : Nat := ((List.range' k w).filter (Peanlib.Compare.coprimeTest a)).length

theorem countGraphValue (total : CountTotal) (n k : Nat) :
    CountGraph n k (Peanlib.Compare.tally (Peanlib.Compare.coprimeTest n) k) := by
  intro no
  apply total n k
  intro z hz
  have e := Peanlib.Compare.readCount hz
  exact (e ▸ hz : CountGraph n k (Peanlib.Compare.tally (Peanlib.Compare.coprimeTest n) k)) no

theorem filterSnocLength (p : Nat→Bool) (l : List Nat) (x : Nat) :
    ((l++[x]).filter p).length=(l.filter p).length+(if p x then 1 else 0) := by
  induction l with
  | nil =>
    change ([x].filter p).length=0+(if p x then 1 else 0)
    rw [Peanlib.Compare.filteredHead]
    by_cases h:p x=true
    · rw [if_pos h,if_pos h]; rfl
    · rw [if_neg h,if_neg h]; rfl
  | cons a l ih =>
    change ((a::(l++[x])).filter p).length=((a::l).filter p).length+(if p x then 1 else 0)
    rw [Peanlib.Compare.filteredHead,Peanlib.Compare.filteredHead]
    by_cases h:p a=true
    · rw [if_pos h,if_pos h]
      exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm
    · rw [if_neg h,if_neg h]
      exact ih

theorem tallySegment (p : Nat→Bool) (k w : Nat) :
    Peanlib.Compare.tally p (k+w)=Peanlib.Compare.tally p k+((List.range' k w).filter p).length := by
  induction w with
  | zero => exact (Nat.add_zero _).symm
  | succ w ih =>
    rw [Nat.add_succ,Peanlib.Compare.tally,divisorRangeSnoc,filterSnocLength,ih]
    by_cases h:p (k+w)=true
    · rw [if_pos h,if_pos h]
      exact (Nat.add_succ _ _).symm
    · rw [if_neg h,if_neg h,Nat.add_zero]

theorem intervalPeriodValue (total : CountTotal) (phiTotal : PhiTotal) (period : CountPeriodLaw) (a k : Nat) :
    intervalCoprime a k a=CleanPhi a := by
  let f := Peanlib.Compare.tally (Peanlib.Compare.coprimeTest a)
  have g := period a (CleanPhi a) ((Peanlib.Compare.nTotientIff phiTotal _ _).mpr rfl) k (f k) (countGraphValue total a k)
  have eq := Peanlib.Compare.readCount g
  have seg := tallySegment (Peanlib.Compare.coprimeTest a) k a
  have both : f k+intervalCoprime a k a=f k+CleanPhi a :=
    seg.symm.trans ((congrArg f (Nat.add_comm k a)).trans (eq.symm.trans (Nat.add_comm _ _)))
  exact (undo _ _).symm.trans ((congrArg (fun t=>t-f k) both).trans (undo _ _))

theorem intervalRawPeriod (total : CountTotal) (phiTotal : PhiTotal) (period : CountPeriodLaw) (a k : Nat) :
    intervalCoprime a k (k+a-k)=CleanPhi a :=
  (congrArg (intervalCoprime a k) (undo k a)).trans (intervalPeriodValue total phiTotal period a k)

theorem intervalBoundValue (total : CountTotal) (phiTotal : PhiTotal) (law : CountShiftBoundLaw)
    (a k n : Nat) (ha:a≠0) : intervalCoprime a k n≤CleanPhi a*(n/a+1) := by
  let f := Peanlib.Compare.tally (Peanlib.Compare.coprimeTest a)
  have h := law a k n (n/a) (CleanPhi a) (f k) (f (k+n))
    ((nLtIff _ _).mpr (Nat.zero_lt_of_ne_zero ha)) (divisorQuotGraph n a)
    ((Peanlib.Compare.nTotientIff phiTotal _ _).mpr rfl) (countGraphValue total a k) (countGraphValue total a (k+n))
  have bound := (nLeIff _ _).mp h
  have seg := tallySegment (Peanlib.Compare.coprimeTest a) k n
  have le := Eq.mp (congrArg (fun t=>t≤f k+CleanPhi a*(n/a+1)) seg) bound
  obtain ⟨w,e⟩ := Nat.le.dest le
  have e' : f k+(intervalCoprime a k n+w)=f k+CleanPhi a*(n/a+1) := (Nat.add_assoc _ _ _).symm.trans e
  exact Nat.le.intro ((undo _ _).symm.trans ((congrArg (fun t=>t-f k) e').trans (undo _ _)))

theorem intervalRawBound (total : CountTotal) (phiTotal : PhiTotal) (law : CountShiftBoundLaw)
    (a k n : Nat) (ha:a≠0) : intervalCoprime a k (k+n-k)≤CleanPhi a*(n/a+1) :=
  Eq.mpr (congrArg (fun w=>intervalCoprime a k w≤CleanPhi a*(n/a+1)) (undo k n)) (intervalBoundValue total phiTotal law a k n ha)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev GcdGraphPA (a b g : Nat) := NPair (DvdGraphPA g a)
  (NPair (DvdGraphPA g b) (∀ d : Nat,DvdGraphPA d a→DvdGraphPA d b→DvdGraphPA d g))
abbrev CopGraphPA := Peanlib.Compare.nCop
abbrev FiberForwardLaw := ∀ d q k : Nat,NLt 0 d→NLt k q→CopGraphPA q k→
  NPair (NLt (d*k) (d*q)) (GcdGraphPA (d*q) (d*k) d)
abbrev FiberReverseLaw := ∀ d q x : Nat,NLt 0 d→NLt x (d*q)→GcdGraphPA (d*q) x d→
  NEx (fun k=>NPair (d*k=x) (NPair (NLt k q) (CopGraphPA q k)))
abbrev GcdDivisorLaw := ∀ n x g : Nat,GcdGraphPA n x g→DvdGraphPA g n
abbrev FiberStrictLaw := ∀ d x k : Nat,NLt 0 d→NLt x k→NLt (d*x) (d*k)

def gcdTest (n d i : Nat) : Bool := decide (Nat.gcd n i=d)
def gcdFiber (n d : Nat) : List Nat := (List.range n).filter (gcdTest n d)
def coprimeList (n : Nat) : List Nat := (List.range n).filter (Peanlib.Compare.coprimeTest n)

theorem natFilterMem (p : Nat→Bool) (l : List Nat) (d : Nat) :
    d∈l.filter p ↔ d∈l ∧ p d=true := by
  induction l with
  | nil => exact ⟨fun h=>False.elim (by cases h),fun h=>False.elim (by cases h.1)⟩
  | cons a l ih =>
    rw [Peanlib.Compare.filteredHead]
    by_cases h:p a=true
    · rw [if_pos h]
      constructor
      · intro hm
        cases genericConsCases hm with
        | inl e => exact ⟨Eq.mpr (congrArg (fun x=>x∈a::l) e) (List.Mem.head _),Eq.mpr (congrArg (fun x=>p x=true) e) h⟩
        | inr ht => exact ⟨List.Mem.tail _ (ih.mp ht).1,(ih.mp ht).2⟩
      · intro ⟨hm,hp⟩
        cases genericConsCases hm with
        | inl e => exact Eq.mpr (congrArg (fun x=>x∈a::l.filter p) e) (List.Mem.head _)
        | inr ht => exact List.Mem.tail _ (ih.mpr ⟨ht,hp⟩)
    · rw [if_neg h]
      constructor
      · intro hm
        exact ⟨List.Mem.tail _ (ih.mp hm).1,(ih.mp hm).2⟩
      · intro ⟨hm,hp⟩
        cases genericConsCases hm with
        | inl e => exact False.elim (h (Eq.mp (congrArg (fun x=>p x=true) e) hp))
        | inr ht => exact ih.mpr ⟨ht,hp⟩

theorem gcdFiberMem (n d x : Nat) : x∈gcdFiber n d ↔ x<n ∧ Nat.gcd n x=d := by
  unfold gcdFiber
  refine (natFilterMem _ _ _).trans ?_
  exact ⟨fun h=>⟨(cleanRangeMem n x).mp h.1,of_decide_eq_true h.2⟩,
    fun h=>⟨(cleanRangeMem n x).mpr h.1,decide_eq_true h.2⟩⟩

theorem coprimeListMem (n x : Nat) : x∈coprimeList n ↔ x<n ∧ Nat.Coprime n x := by
  unfold coprimeList
  refine (natFilterMem _ _ _).trans ?_
  exact ⟨fun h=>⟨(cleanRangeMem n x).mp h.1,of_decide_eq_true h.2⟩,
    fun h=>⟨(cleanRangeMem n x).mpr h.1,decide_eq_true h.2⟩⟩

theorem filterNatStrict (p : Nat→Bool) {l : List Nat} (h:l.Pairwise (·<·)) : (l.filter p).Pairwise (·<·) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a l rel hs ih =>
    rw [Peanlib.Compare.filteredHead]
    by_cases e:p a=true
    · rw [if_pos e]
      exact List.Pairwise.cons (fun x hx=>rel x ((natFilterMem p l x).mp hx).1) ih
    · rw [if_neg e]
      exact ih

theorem rangeStrictClean (strict : DivPairStrictLaw) (n : Nat) : (List.range n).Pairwise (·<·) :=
  Eq.mpr (congrArg (fun l : List Nat=>l.Pairwise (·<·)) (cleanRangeRange' n)) (divisorRangeStrict strict 0 n)

theorem valueGcdGraph (n x : Nat) : GcdGraphPA n x (Nat.gcd n x) :=
  (Peanlib.Compare.nGcdIff n x _).mpr rfl

theorem gcdFiberMap (strict : DivPairStrictLaw) (forward : FiberForwardLaw) (reverse : FiberReverseLaw)
    (mulStrict : FiberStrictLaw) (d q : Nat) (hd:0<d) :
    gcdFiber (d*q) d=(coprimeList q).map (d*·) := by
  apply ascendingNatExt
  · exact filterNatStrict _ (rangeStrictClean strict (d*q))
  · apply pairwiseMapValue (R:=fun a b : Nat=>a<b) (d*·)
    exact pairwiseOnMembers (filterNatStrict _ (rangeStrictClean strict q))
      (fun a b _ _ ha=> (nLtIff _ _).mp (mulStrict d a b ((nLtIff _ _).mpr hd) ((nLtIff _ _).mpr ha)))
  · intro x
    constructor
    · intro hx
      let : Decidable (x∈(coprimeList q).map (d*·)) := divListMemDecision x _
      apply Decidable.byContradiction
      intro bad
      have hm := (gcdFiberMem _ _ _).mp hx
      apply reverse d q x ((nLtIff _ _).mpr hd) ((nLtIff _ _).mpr hm.1)
        ((Peanlib.Compare.nGcdIff _ _ _).mpr hm.2.symm)
      intro k pair
      apply pair
      intro e rest
      apply rest
      intro hk hc
      have mem := (coprimeListMem q k).mpr ⟨(nLtIff _ _).mp hk,(Peanlib.Compare.nCoprimeIff _ _).mp hc⟩
      exact bad (Eq.mp (congrArg (fun t=>t∈(coprimeList q).map (d*·)) e) (genericMapMember (d*·) mem))
    · intro hx
      let : Decidable (x∈gcdFiber (d*q) d) := divListMemDecision x _
      apply Decidable.byContradiction
      intro bad
      obtain ⟨k,hk,e⟩ := genericMapOrigin (d*·) (coprimeList q) x hx
      have hm := (coprimeListMem q k).mp hk
      apply forward d q k ((nLtIff _ _).mpr hd) ((nLtIff _ _).mpr hm.1) ((Peanlib.Compare.nCoprimeIff _ _).mpr hm.2)
      intro bound gcd
      have mem := (gcdFiberMem _ _ _).mpr ⟨(nLtIff _ _).mp bound,((Peanlib.Compare.nGcdIff _ _ _).mp gcd).symm⟩
      exact bad (Eq.mpr (congrArg (fun t=>t∈gcdFiber (d*q) d) e) mem)

theorem totientFiberCount (strict : DivPairStrictLaw) (quotLaw : QuotProductLaw) (forward : FiberForwardLaw)
    (reverse : FiberReverseLaw) (mulStrict : FiberStrictLaw) (n d : Nat) (h:d∣n) :
    CleanPhi (n/d)=(gcdFiber n d).length := by
  by_cases hd:d=0
  · subst d
    obtain ⟨q,e⟩ := h
    have nz : n=0 := e.trans (Nat.zero_mul _)
    rw [nz]
    rfl
  · have e := quotLaw d n (n/d) (divisorDvdGraph h) (divisorQuotGraph n d)
    have listEq := gcdFiberMap strict forward reverse mulStrict d (n/d) (Nat.zero_lt_of_ne_zero hd)
    exact (sigmaMapLength (d*·) (coprimeList (n/d))).symm.trans
      ((congrArg List.length listEq).symm.trans (congrArg (fun t=>(gcdFiber t d).length) e))

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev PartSumStep (a b c d L : Nat) := ∀ i x y : Nat,NLt i L→Cell a b i x→Cell c d i y→Cell a b (i+1) (x+y)
abbrev PartItemChange (a b c d L j : Nat) := ∀ i x y : Nat,NLt i L→Cell a b i x→Cell c d i y→
  NPair (i=j→y=x+1) (i≠j→y=x)
abbrev HitWitness (X Y : Nat) := NEx fun a=>NEx fun b=>NEx fun c=>NEx fun d=>NEx fun e=>NEx fun f=>NEx fun g=>NEx fun h=>
  NEx fun L=>NEx fun j=>NPair (Cell a b 0 0) (NPair (Cell c d 0 0) (NPair (Cell a b L X) (NPair (Cell c d L Y)
    (NPair (NLt j L) (NPair (PartSumStep a b e f L) (NPair (PartSumStep c d g h L) (PartItemChange e f g h L j)))))))
abbrev PartitionTotalLaw := ∀ A B N endVal : Nat,Cell A B 0 0→Cell A B N endVal→
  (∀ i x y : Nat,NLt i N→Cell A B i x→Cell A B (i+1) y→HitWitness x y)→endVal=N

def fiberCountPrefix (n i d : Nat) := Peanlib.Compare.tally (gcdTest n d) i
def fiberSumPrefix (n : Nat) (keys : List Nat) (i : Nat) := sumNat (keys.map (fiberCountPrefix n i))

theorem fiberReadGet (l : List Nat) (i : Fin l.length) : readNat l i.val=l.get i := by
  induction l with
  | nil => exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih =>
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => rfl
    | succ i => exact ih ⟨i,Nat.lt_of_succ_lt_succ hi⟩

theorem fiberReadStrict {keys : List Nat} (hs : keys.Pairwise (·<·)) (i j : Nat) (hi:i<keys.length) (hj:j<keys.length)
    (h:i<j) : readNat keys i<readNat keys j :=
  Eq.mpr (congrArg₂ Nat.lt (fiberReadGet keys ⟨i,hi⟩) (fiberReadGet keys ⟨j,hj⟩))
    (pairwiseFiniteGet hs ⟨i,hi⟩ ⟨j,hj⟩ h)

theorem fiberReadInj {keys : List Nat} (hs : keys.Pairwise (·<·)) (i j : Nat) (hi:i<keys.length) (hj:j<keys.length)
    (h:readNat keys i=readNat keys j) : i=j := by
  apply Decidable.byContradiction
  intro ne
  by_cases lt:i<j
  · exact Nat.ne_of_lt (fiberReadStrict hs i j hi hj lt) h
  · exact Nat.ne_of_lt (fiberReadStrict hs j i hj hi (Nat.lt_of_le_of_ne (Nat.le_of_not_gt lt) (fun e=>ne e.symm))) h.symm

theorem partMappedEnd (keys : List Nat) (f : Nat→Nat) :
    foldScan Nat.add (keys.map f) 0 keys.length=sumNat (keys.map f) :=
  (congrArg (foldScan Nat.add (keys.map f) 0) (mapLen f keys).symm).trans ((foldEndAdd _ 0).trans (Nat.zero_add _))

theorem partMappedStep (keys : List Nat) (f : Nat→Nat) {a b c d : Nat}
    (tf : Table a b (keys.length+1) (foldScan Nat.add (keys.map f) 0))
    (tg : Table c d keys.length (fun i=>f (readNat keys i))) :
    PartSumStep a b c d keys.length := by
  intro i x y hi hx hy
  have il := (nLtIff _ _).mp hi
  have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
  have ey := cellUnique hy (tg i hi)
  have e : x+y=foldScan Nat.add (keys.map f) 0 (i+1) :=
    congrArg₂ Nat.add ex (ey.trans (readMap f keys i il).symm)
  exact Eq.mpr (congrArg (Cell a b (i+1)) e) (tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ il)))

theorem fiberPrefixHit (n i k : Nat) (h:Nat.gcd n i=k) :
    fiberCountPrefix n (i+1) k=(fiberCountPrefix n i k)+1 := by
  unfold fiberCountPrefix
  rw [Peanlib.Compare.tally]
  exact if_pos (show gcdTest n k i=true from decide_eq_true h)

theorem fiberPrefixMiss (n i k : Nat) (h:Nat.gcd n i≠k) :
    fiberCountPrefix n (i+1) k=fiberCountPrefix n i k := by
  unfold fiberCountPrefix
  rw [Peanlib.Compare.tally]
  exact if_neg (fun e=>h (of_decide_eq_true e))

theorem partitionHitValue (app : AppendLaw) (n i : Nat) (keys : List Nat)
    (hs : keys.Pairwise (·<·)) (hm:Nat.gcd n i∈keys) :
    HitWitness (fiberSumPrefix n keys i) (fiberSumPrefix n keys (i+1)) := by
  obtain ⟨j,hj,ej⟩ := sigmaIndexOfMem hm
  let L := keys.length
  let u := fiberCountPrefix n i
  let v := fiberCountPrefix n (i+1)
  let fu := foldScan Nat.add (keys.map u) 0
  let fv := foldScan Nat.add (keys.map v) 0
  intro reject
  apply tableExists app fu (L+1)
  intro a ra
  apply ra
  intro b tu
  apply tableExists app fv (L+1)
  intro c rc
  apply rc
  intro d tv
  apply tableExists app (fun i=>u (readNat keys i)) L
  intro e re
  apply re
  intro f ti
  apply tableExists app (fun i=>v (readNat keys i)) L
  intro g rg
  apply rg
  intro h tj
  have changes : PartItemChange e f g h L j := by
    intro r x y hr hx hy
    have ex := cellUnique hx (ti r hr)
    have ey := cellUnique hy (tj r hr)
    intro no
    apply no
    · intro er
      have eq : readNat keys r=Nat.gcd n i := er.symm ▸ ej
      have hit := fiberPrefixHit n i (readNat keys r) eq.symm
      exact ey.trans (hit.trans (congrArg (·+1) ex.symm))
    · intro ne
      have neq : Nat.gcd n i≠readNat keys r := fun eq=>
        ne (fiberReadInj hs r j ((nLtIff _ _).mp hr) hj (eq.symm.trans ej.symm))
      exact ey.trans ((fiberPrefixMiss n i (readNat keys r) neq).trans ex.symm)
  have endOld := Eq.mp (congrArg (Cell a b L) (partMappedEnd keys u)) (lastCell tu)
  have endNew := Eq.mp (congrArg (Cell c d L) (partMappedEnd keys v)) (lastCell tv)
  apply reject a
  intro next
  apply next b
  intro next
  apply next c
  intro next
  apply next d
  intro next
  apply next e
  intro next
  apply next f
  intro next
  apply next g
  intro next
  apply next h
  intro next
  apply next L
  intro next
  apply next j
  intro pack
  apply pack
  · exact firstCell tu
  · intro pack
    apply pack
    · exact firstCell tv
    · intro pack
      apply pack
      · exact endOld
      · intro pack
        apply pack
        · exact endNew
        · intro pack
          apply pack
          · exact (nLtIff _ _).mpr hj
          · intro pack
            apply pack
            · exact partMappedStep keys u tu ti
            · intro pack
              apply pack
              · exact partMappedStep keys v tv tj
              · exact changes

theorem fiberSumZero (n : Nat) (keys : List Nat) : fiberSumPrefix n keys 0=0 := by
  induction keys with
  | nil => rfl
  | cons a l ih => exact (congrArg (0+·) ih)

theorem partitionSumValue (app : AppendLaw) (law : PartitionTotalLaw) (n : Nat) (keys : List Nat)
    (hs : keys.Pairwise (·<·)) (allHits : ∀ i,i<n→Nat.gcd n i∈keys) :
    fiberSumPrefix n keys n=n := by
  apply Decidable.byContradiction
  intro bad
  let f := fiberSumPrefix n keys
  apply tableExists app f (n+1)
  intro a ra
  apply ra
  intro b tf
  have step : ∀ i x y,NLt i n→Cell a b i x→Cell a b (i+1) y→HitWitness x y := by
    intro i x y hi hx hy
    have il := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tf i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
    have ey := cellUnique hy (tf (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ il)))
    exact Eq.mpr (congrArg₂ HitWitness ex ey) (partitionHitValue app n i keys hs (allHits i il))
  have start := Eq.mp (congrArg (Cell a b 0) (fiberSumZero n keys)) (firstCell tf)
  exact bad (law a b n _ start (lastCell tf) step)

theorem fiberCountEq (n d : Nat) : (gcdFiber n d).length=fiberCountPrefix n n d :=
  Peanlib.Compare.tallyLength (gcdTest n d) n []

theorem sumMapCongrMembers (keys : List Nat) (f g : Nat→Nat) (h:∀ d,d∈keys→f d=g d) :
    sumNat (keys.map f)=sumNat (keys.map g) := by
  induction keys with
  | nil => rfl
  | cons a l ih => exact congrArg₂ Nat.add (h a (List.Mem.head _)) (ih (fun d hd=>h d (List.Mem.tail a hd)))

def divisorTotientSum (n : Nat) : Nat := sumNat ((divisorNatList n).map CleanPhi)
def filteredTotientSum (n : Nat) : Nat := sumNat ((divNatFilter n (List.range (n+1))).map CleanPhi)

theorem divisorTotientComplement (strict : DivPairStrictLaw) (bounds : DivPairBoundsLaw)
    (active : DivPairActiveLaw) (order : DivPairReverseLaw) (swapLaw : DivPairSwapLaw) (quotLaw : QuotProductLaw) (n : Nat) :
    divisorTotientSum n=sumNat ((divisorNatList n).map (fun d=>CleanPhi (n/d))) := by
  let l := divisorNatList n
  let f := CleanPhi
  have eq := divisorComplementReverse strict bounds active order swapLaw quotLaw n
  exact (sigmaSumReverse (l.map f)).symm.trans ((congrArg sumNat (sigmaMapReverse f l).symm).trans
    ((congrArg (fun r=>sumNat (r.map f)) eq).trans (congrArg sumNat (sigmaMapComp (fun d=>n/d) f l))))

theorem divisorTotientSumValue (strict : DivPairStrictLaw) (bounds : DivPairBoundsLaw)
    (active : DivPairActiveLaw) (order : DivPairReverseLaw) (swapLaw : DivPairSwapLaw) (quotLaw : QuotProductLaw)
    (divBounds : DivScalarBoundsLaw) (app : AppendLaw) (forward : FiberForwardLaw) (reverse : FiberReverseLaw)
    (gcdDvd : GcdDivisorLaw) (mulStrict : FiberStrictLaw) (partition : PartitionTotalLaw) (n : Nat) :
    divisorTotientSum n=n := by
  by_cases nz:n=0
  · subst n; rfl
  · have hs : (divisorNatList n).Pairwise (·<·) := divNatFilterPairwise _ _ (divisorRangeStrict strict 1 n)
    have hm : ∀ i,i<n→Nat.gcd n i∈divisorNatList n := by
      intro i hi
      exact divScalarBackward divBounds n (Nat.gcd n i) (divisorDvdValue (gcdDvd n i _ (valueGcdGraph n i))) nz
    have e := divisorTotientComplement strict bounds active order swapLaw quotLaw n
    have bridge : ∀ d,d∈divisorNatList n→CleanPhi (n/d)=fiberCountPrefix n n d := fun d hd=>
      (totientFiberCount strict quotLaw forward reverse mulStrict n d (divNatPosBound hd).2.2).trans (fiberCountEq n d)
    exact e.trans ((sumMapCongrMembers (divisorNatList n) _ _ bridge).trans (partitionSumValue app partition n (divisorNatList n) hs hm))

theorem filteredTotientSumEq (n : Nat) : filteredTotientSum n=divisorTotientSum n := by
  unfold filteredTotientSum divisorTotientSum
  rw [cleanRangeRange' (n+1)]
  change sumNat ((divNatFilter n (0::List.range' 1 n)).map CleanPhi)=sumNat ((divNatFilter n (List.range' 1 n)).map CleanPhi)
  rw [divNatFilterStep]
  cases @decide (0∣n) (cleanDvdDec 0 n) with
  | false => rfl
  | true =>
    change 0+sumNat ((divNatFilter n (List.range' 1 n)).map CleanPhi)=_
    exact Nat.zero_add _

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem digits_exact_fiber : ∀ {n d : Nat}, d∣n → Peanlib.ScopeListSum.CleanPhi (n/d)=(Peanlib.ScopeListSum.gcdFiber n d).length := by
  intro n d h
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro strict rest
  apply rest
  intro bounds rest
  apply rest
  intro active rest
  apply rest
  intro order rest
  apply rest
  intro swapLaw rest
  apply rest
  intro oneLaw rest
  apply rest
  intro quotLaw rest
  apply rest
  intro divBounds rest
  apply rest
  intro one rest
  apply rest
  intro self rest
  apply rest
  intro append rest
  apply rest
  intro forward rest
  apply rest
  intro reverse rest
  apply rest
  intro gcdDvd rest
  apply rest
  intro mulStrict rest
  apply rest
  intro hit partition
  exact bad (totientFiberCount strict quotLaw forward reverse mulStrict n d h)

theorem digits_exact_sum : ∀ n : Nat, Peanlib.ScopeListSum.divisorTotientSum n=n := by
  intro n
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro strict rest
  apply rest
  intro bounds rest
  apply rest
  intro active rest
  apply rest
  intro order rest
  apply rest
  intro swapLaw rest
  apply rest
  intro oneLaw rest
  apply rest
  intro quotLaw rest
  apply rest
  intro divBounds rest
  apply rest
  intro one rest
  apply rest
  intro self rest
  apply rest
  intro append rest
  apply rest
  intro forward rest
  apply rest
  intro reverse rest
  apply rest
  intro gcdDvd rest
  apply rest
  intro mulStrict rest
  apply rest
  intro hit partition
  exact bad (divisorTotientSumValue strict bounds active order swapLaw quotLaw divBounds append forward reverse gcdDvd mulStrict partition n)

theorem digits_exact_sum_range : ∀ n : Nat, Peanlib.ScopeListSum.filteredTotientSum n=n := by
  intro n
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro strict rest
  apply rest
  intro bounds rest
  apply rest
  intro active rest
  apply rest
  intro order rest
  apply rest
  intro swapLaw rest
  apply rest
  intro oneLaw rest
  apply rest
  intro quotLaw rest
  apply rest
  intro divBounds rest
  apply rest
  intro one rest
  apply rest
  intro self rest
  apply rest
  intro append rest
  apply rest
  intro forward rest
  apply rest
  intro reverse rest
  apply rest
  intro gcdDvd rest
  apply rest
  intro mulStrict rest
  apply rest
  intro hit partition
  exact bad ((filteredTotientSumEq n).trans (divisorTotientSumValue strict bounds active order swapLaw quotLaw divBounds append forward reverse gcdDvd mulStrict partition n))

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.digits_exact_fiber
#print axioms Peanlib.ScopeListSum.digits_exact_sum
#print axioms Peanlib.ScopeListSum.digits_exact_sum_range
