import Mathlib.NumberTheory.Divisors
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
theorem digits_exact_pos_mem : ∀ {n d : Nat}, d∈Peanlib.ScopeListSum.divisorNatList n → 0<d := by
  intro n d h
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro bound rest
  apply rest
  intro active rest
  apply rest
  intro quotLaw rest
  apply rest
  intro prodLaw rest
  apply rest
  intro subsetLaw rest
  apply rest
  intro oneLtLaw rest
  apply rest
  intro transD rest
  apply rest
  intro one rest
  apply rest
  intro self irrefl
  exact bad ((divScalarBoundsValue bound n d (divScalarForward active n d h).2 (divScalarForward active n d h).1).1)

theorem digits_exact_pos_proper : ∀ {n d : Nat}, d∈Peanlib.ScopeListSum.properDivisorNatList n → 0<d := by
  intro n d h
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro bound rest
  apply rest
  intro active rest
  apply rest
  intro quotLaw rest
  apply rest
  intro prodLaw rest
  apply rest
  intro subsetLaw rest
  apply rest
  intro oneLtLaw rest
  apply rest
  intro transD rest
  apply rest
  intro one rest
  apply rest
  intro self irrefl
  exact bad ((divScalarBoundsValue bound n d (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le d) (properScalarForward n d h).2)) (properScalarForward n d h).1).1)

theorem digits_exact_one_proper : ∀ {n : Nat}, (1∈Peanlib.ScopeListSum.properDivisorNatList n ↔ 1<n) := by
  intro n
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro bound rest
    apply rest
    intro active rest
    apply rest
    intro quotLaw rest
    apply rest
    intro prodLaw rest
    apply rest
    intro subsetLaw rest
    apply rest
    intro oneLtLaw rest
    apply rest
    intro transD rest
    apply rest
    intro one rest
    apply rest
    intro self irrefl
    exact bad (properScalarOneLt oneLtLaw n 1 h)
  · intro hn
    let : Decidable (1∈properDivisorNatList n) := divListMemDecision 1 _
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro bound rest
    apply rest
    intro active rest
    apply rest
    intro quotLaw rest
    apply rest
    intro prodLaw rest
    apply rest
    intro subsetLaw rest
    apply rest
    intro oneLtLaw rest
    apply rest
    intro transD rest
    apply rest
    intro one rest
    apply rest
    intro self irrefl
    exact bad (properScalarOneMem bound one n hn)

theorem digits_exact_proper_gt : ∀ {d n : Nat}, d∈Peanlib.ScopeListSum.properDivisorNatList n → 1<n := by
  intro d n h
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro bound rest
  apply rest
  intro active rest
  apply rest
  intro quotLaw rest
  apply rest
  intro prodLaw rest
  apply rest
  intro subsetLaw rest
  apply rest
  intro oneLtLaw rest
  apply rest
  intro transD rest
  apply rest
  intro one rest
  apply rest
  intro self irrefl
  exact bad (properScalarOneLt oneLtLaw n d h)

theorem digits_exact_proper_quot_gt : ∀ {d n : Nat}, d∈Peanlib.ScopeListSum.properDivisorNatList n → 1<n/d := by
  intro d n h
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro bound rest
  apply rest
  intro active rest
  apply rest
  intro quotLaw rest
  apply rest
  intro prodLaw rest
  apply rest
  intro subsetLaw rest
  apply rest
  intro oneLtLaw rest
  apply rest
  intro transD rest
  apply rest
  intro one rest
  apply rest
  intro self irrefl
  exact bad (properScalarOneLtQuot quotLaw n d h)

theorem digits_exact_proper_exists : ∀ {d n : Nat}, n≠0 → (d∈Peanlib.ScopeListSum.properDivisorNatList n ↔ ∃ k : Nat, 1<k ∧ n=d*k) := by
  intro d n hn
  constructor
  · intro h
    refine ⟨n/d,?_,properScalarFactorEq n d h⟩
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro bound rest
    apply rest
    intro active rest
    apply rest
    intro quotLaw rest
    apply rest
    intro prodLaw rest
    apply rest
    intro subsetLaw rest
    apply rest
    intro oneLtLaw rest
    apply rest
    intro transD rest
    apply rest
    intro one rest
    apply rest
    intro self irrefl
    exact bad (properScalarOneLtQuot quotLaw n d h)
  · intro ⟨k,hk,e⟩
    let : Decidable (d∈properDivisorNatList n) := divListMemDecision d _
    apply Decidable.byContradiction
    intro bad
    apply Replay.exportedNegative
    intro bound rest
    apply rest
    intro active rest
    apply rest
    intro quotLaw rest
    apply rest
    intro prodLaw rest
    apply rest
    intro subsetLaw rest
    apply rest
    intro oneLtLaw rest
    apply rest
    intro transD rest
    apply rest
    intro one rest
    apply rest
    intro self irrefl
    exact bad (properScalarBackward bound n d ⟨k,e⟩ ((nLtIff _ _).mp (prodLaw n d k hn e.symm ((nLtIff _ _).mpr hk))))

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.digits_exact_pos_mem
#print axioms Peanlib.ScopeListSum.digits_exact_pos_proper
#print axioms Peanlib.ScopeListSum.digits_exact_one_proper
#print axioms Peanlib.ScopeListSum.digits_exact_proper_gt
#print axioms Peanlib.ScopeListSum.digits_exact_proper_quot_gt
#print axioms Peanlib.ScopeListSum.digits_exact_proper_exists
