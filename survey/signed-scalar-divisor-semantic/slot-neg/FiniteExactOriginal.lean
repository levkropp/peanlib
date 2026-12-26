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

def signedDivisors (z : Int) : List Int :=
  let l := divisorNatList z.natAbs
  l.map Int.ofNat ++ l.map (fun n=> -Int.ofNat n)

theorem signedAbsNegCast (n : Nat) : (-Int.ofNat n).natAbs=n := by cases n <;> rfl

theorem signedAbsMul (a b : Int) : (a*b).natAbs=a.natAbs*b.natAbs := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => rfl
    | negSucc b => exact signedAbsNegCast (a*(b+1))
  | negSucc a =>
    cases b with
    | ofNat b => exact signedAbsNegCast ((a+1)*b)
    | negSucc b => rfl

theorem signedAbsZero (z : Int) : z.natAbs=0 ↔ z=0 := by
  cases z with
  | ofNat a => exact ⟨congrArg Int.ofNat,Int.ofNat.inj⟩
  | negSucc a => exact ⟨fun h=>False.elim (Nat.noConfusion h),fun h=>False.elim (Int.noConfusion h)⟩

theorem signedNatAbsDvd (a b : Int) : a∣b ↔ a.natAbs∣b.natAbs := by
  constructor
  · rintro ⟨q,e⟩
    exact ⟨q.natAbs,(congrArg Int.natAbs e).trans (signedAbsMul a q)⟩
  · rintro ⟨q,e⟩
    cases a with
    | ofNat a =>
      cases b with
      | ofNat b => exact ⟨Int.ofNat q,congrArg Int.ofNat e⟩
      | negSucc b =>
        cases q with
        | zero => exact False.elim (Nat.noConfusion (e.trans (Nat.mul_zero a)))
        | succ q => exact ⟨Int.negSucc q,congrArg (fun n=>-Int.ofNat n) e⟩
    | negSucc a =>
      cases b with
      | ofNat b =>
        cases q with
        | zero =>
          have eq : b=0 := e.trans (Nat.mul_zero (a+1))
          subst b
          exact ⟨0, by change 0=(-Int.ofNat ((a+1)*0)); rw [Nat.mul_zero]; rfl⟩
        | succ q => exact ⟨Int.negSucc q,congrArg Int.ofNat e⟩
      | negSucc b => exact ⟨Int.ofNat q,congrArg (fun n=>-Int.ofNat n) e⟩

theorem signedMemAbs (bounds : DivScalarBoundsLaw) (z x : Int) :
    x∈signedDivisors z ↔ x.natAbs∈divisorNatList z.natAbs := by
  unfold signedDivisors
  constructor
  · intro h
    cases genericAppendCases h with
    | inl hm =>
      obtain ⟨d,hd,e⟩ := genericMapOrigin Int.ofNat _ x hm
      exact Eq.mpr (congrArg (fun a=>a∈divisorNatList z.natAbs) (congrArg Int.natAbs e)) hd
    | inr hm =>
      obtain ⟨d,hd,e⟩ := genericMapOrigin (fun n=> -Int.ofNat n) _ x hm
      exact Eq.mpr (congrArg (fun a=>a∈divisorNatList z.natAbs) ((congrArg Int.natAbs e).trans (signedAbsNegCast d))) hd
  · intro h
    have hb := divNatPosBound h
    have nz : z.natAbs≠0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hb.1 hb.2.1)
    have hm := divScalarBackward bounds z.natAbs x.natAbs hb.2.2 nz
    cases x with
    | ofNat x => exact genericAppendLeft _ (genericMapMember Int.ofNat hm)
    | negSucc x => exact genericAppendRight _ (genericMapMember (fun n=>-Int.ofNat n) hm)

theorem signedDivMemIff (bounds : DivScalarBoundsLaw) (z x : Int) :
    x∈signedDivisors z ↔ x∣z ∧ z≠0 := by
  constructor
  · intro h
    have hm := (signedMemAbs bounds z x).mp h
    have b := divNatPosBound hm
    exact ⟨(signedNatAbsDvd x z).mpr b.2.2,fun e=>Nat.ne_of_gt (Nat.lt_of_lt_of_le b.1 b.2.1) ((signedAbsZero z).mpr e)⟩
  · intro ⟨h,nz⟩
    apply (signedMemAbs bounds z x).mpr
    exact divScalarBackward bounds z.natAbs x.natAbs ((signedNatAbsDvd x z).mp h) (fun e=>nz ((signedAbsZero z).mp e))

def signedMemDec (x : Int) (l : List Int) : Decidable (x∈l) := by
  induction l with
  | nil => exact isFalse (fun h=>by cases h)
  | cons a l ih =>
    cases Int.decEq x a with
    | isTrue e => exact isTrue (Eq.mpr (congrArg (fun t=>t∈a::l) e) (List.Mem.head _))
    | isFalse e =>
      cases ih with
      | isTrue h => exact isTrue (List.Mem.tail _ h)
      | isFalse h => exact isFalse (fun hm=>(genericConsCases hm).elim e h)

def signedDvdDec (a b : Int) : Decidable (a∣b) := by
  cases cleanDvdDec a.natAbs b.natAbs with
  | isTrue h => exact isTrue ((signedNatAbsDvd a b).mpr h)
  | isFalse h => exact isFalse (fun hd=>h ((signedNatAbsDvd a b).mp hd))

theorem signedOneMem (bounds : DivScalarBoundsLaw) (one : OneDvdLaw) (z : Int) (h:z≠0) :
    1∈signedDivisors z :=
  (signedMemAbs bounds z 1).mpr (divScalarOneMem bounds one z.natAbs (fun e=>h ((signedAbsZero z).mp e)))

theorem signedNegOneMem (bounds : DivScalarBoundsLaw) (one : OneDvdLaw) (z : Int) (h:z≠0) :
    -1∈signedDivisors z :=
  (signedMemAbs bounds z (-1)).mpr (divScalarOneMem bounds one z.natAbs (fun e=>h ((signedAbsZero z).mp e)))

theorem signedSelfMem (bounds : DivScalarBoundsLaw) (self : SelfDvdLaw) (z : Int) (h:z≠0) :
    z∈signedDivisors z :=
  (signedMemAbs bounds z z).mpr (divScalarSelfMem bounds self z.natAbs (fun e=>h ((signedAbsZero z).mp e)))

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem digits_exact_abs_mem : ∀ {x z : Int}, x∈Peanlib.ScopeListSum.signedDivisors z ↔ x.natAbs∈Peanlib.ScopeListSum.divisorNatList z.natAbs := by
  intro x z
  constructor
  · intro h
    let : Decidable (x.natAbs∈divisorNatList z.natAbs) := divListMemDecision x.natAbs _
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
    intro one self
    exact bad ((signedMemAbs divBounds z x).mp h)
  · intro h
    let : Decidable (x∈signedDivisors z) := signedMemDec x _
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
    intro one self
    exact bad ((signedMemAbs divBounds z x).mpr h)

theorem digits_exact_mem : ∀ {x z : Int}, x∈Peanlib.ScopeListSum.signedDivisors z ↔ x∣z ∧ z≠0 := by
  intro x z
  constructor
  · intro h
    constructor
    ·
      let : Decidable (x∣z) := signedDvdDec x z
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
      intro one self
      exact bad (((signedDivMemIff divBounds z x).mp h).1)
    ·
      let : Decidable (z≠0) := inferInstance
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
      intro one self
      exact bad (((signedDivMemIff divBounds z x).mp h).2)
  · intro h
    let : Decidable (x∈signedDivisors z) := signedMemDec x _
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
    intro one self
    exact bad ((signedDivMemIff divBounds z x).mpr h)

theorem digits_exact_dvd : ∀ {x z : Int}, x∈Peanlib.ScopeListSum.signedDivisors z → x∣z := by
  intro x z h
  let : Decidable (x∣z) := signedDvdDec x z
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
  intro one self
  exact bad (((signedDivMemIff divBounds z x).mp h).1)

theorem digits_exact_nezero : ∀ {x z : Int}, x∈Peanlib.ScopeListSum.signedDivisors z → z≠0 := by
  intro x z h
  let : Decidable (z≠0) := inferInstance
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
  intro one self
  exact bad (((signedDivMemIff divBounds z x).mp h).2)

theorem digits_exact_one : ∀ {z : Int}, 1∈Peanlib.ScopeListSum.signedDivisors z ↔ z≠0 := by
  intro z
  constructor
  · intro h
    let : Decidable (z≠0) := inferInstance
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
    intro one self
    exact bad (((signedDivMemIff divBounds z (1)).mp h).2)
  · intro h
    let : Decidable ((1:Int)∈signedDivisors z) := signedMemDec _ _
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
    intro one self
    exact bad (signedOneMem divBounds one z h)

theorem digits_exact_negone : ∀ {z : Int}, -1∈Peanlib.ScopeListSum.signedDivisors z ↔ z≠0 := by
  intro z
  constructor
  · intro h
    let : Decidable (z≠0) := inferInstance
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
    intro one self
    exact bad (((signedDivMemIff divBounds z (-1)).mp h).2)
  · intro h
    let : Decidable ((-1:Int)∈signedDivisors z) := signedMemDec _ _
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
    intro one self
    exact bad (signedNegOneMem divBounds one z h)

theorem digits_exact_self : ∀ {z : Int}, z≠0 → z∈Peanlib.ScopeListSum.signedDivisors z := by
  intro z h
  let : Decidable (z∈signedDivisors z) := signedMemDec z _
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
  intro one self
  exact bad (signedSelfMem divBounds self z h)

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.digits_exact_abs_mem
#print axioms Peanlib.ScopeListSum.digits_exact_mem
#print axioms Peanlib.ScopeListSum.digits_exact_dvd
#print axioms Peanlib.ScopeListSum.digits_exact_nezero
#print axioms Peanlib.ScopeListSum.digits_exact_one
#print axioms Peanlib.ScopeListSum.digits_exact_negone
#print axioms Peanlib.ScopeListSum.digits_exact_self
