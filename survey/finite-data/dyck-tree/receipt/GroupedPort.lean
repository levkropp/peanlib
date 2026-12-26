import Mathlib.Combinatorics.Enumerative.DyckWord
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
open DyckStep

def dyckFlag (s a:DyckStep) : Nat := DyckStep.casesOn s (DyckStep.casesOn a 1 0) (DyckStep.casesOn a 0 1)

def dyckCount (s:DyckStep) : List DyckStep→Nat
 | []=>0
 | a::l=>dyckCount s l+dyckFlag s a

theorem dyckCountGo (s:DyckStep) (l:List DyckStep) (acc:Nat) : List.countP.go (fun a=>a==s) l acc=dyckCount s l+acc := by
  induction l generalizing acc with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih =>
    cases a <;> cases s
    · exact (ih (acc+1)).trans ((congrArg (dyckCount U l+·) (Nat.add_comm acc 1)).trans (Nat.add_assoc _ _ _).symm)
    · exact ih acc
    · exact ih acc
    · exact (ih (acc+1)).trans ((congrArg (dyckCount D l+·) (Nat.add_comm acc 1)).trans (Nat.add_assoc _ _ _).symm)

theorem dyckCountEq (s:DyckStep) (l:List DyckStep) : l.count s=dyckCount s l := (dyckCountGo s l 0).trans (Nat.add_zero _)

theorem dyckCountCons (s a : DyckStep) (l:List DyckStep) : (a::l).count s=l.count s+dyckFlag s a := by
  rw [dyckCountEq,dyckCountEq]
  rfl

def dyckRead : List DyckStep→Nat→DyckStep
 | [],_=>D
 | a::_,0=>a
 | _::l,i+1=>dyckRead l i

theorem dyckCountPrefixStep (s:DyckStep) (l:List DyckStep) (i:Nat) (hi:i<l.length) :
    (l.take (i+1)).count s=(l.take i).count s+dyckFlag s (dyckRead l i) := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih =>
    cases i with
    | zero => exact dyckCountCons s a []
    | succ i =>
      change (a::l.take (i+1)).count s=(a::l.take i).count s+dyckFlag s (dyckRead l i)
      rw [dyckCountCons,dyckCountCons,ih i (Nat.lt_of_succ_lt_succ hi)]
      rw [Nat.add_assoc,Nat.add_assoc,Nat.add_comm (dyckFlag s a) (dyckFlag s (dyckRead l i))]

theorem dyckTakeFull (l:List DyckStep) : l.take l.length=l := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

abbrev dyckBit (l:List DyckStep) (i:Nat) := dyckFlag U (dyckRead l i)
abbrev dyckUp (l:List DyckStep) (i:Nat) := (l.take i).count U
abbrev dyckDown (l:List DyckStep) (i:Nat) := (l.take i).count D

theorem dyckBitBound (l:List DyckStep) (i:Nat) : dyckBit l i≤1 := by
  unfold dyckBit
  cases dyckRead l i with
  | U => exact Nat.le_refl _
  | D => exact Nat.zero_le _

theorem dyckBitIsU (a:DyckStep) (h:dyckFlag U a=1) : a=U := by cases a with | U=>rfl | D=>cases h

theorem dyckBitIsD (a:DyckStep) (h:dyckFlag U a=0) : a=D := by cases a with | U=>cases h | D=>rfl

theorem dyckReadHead (l:List DyckStep) (h:l≠[]) : dyckRead l 0=l.head h := by cases l with | nil=>exact False.elim (h rfl) | cons a l=>rfl

theorem dyckReadLast (l:List DyckStep) (h:l≠[]) : dyckRead l (l.length-1)=l.getLast h := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => exact ih (fun h=>nomatch h)

abbrev DyckInitU (c d:Nat) := Cell c d 0 0
abbrev DyckInitD (e f:Nat) := Cell e f 0 0
abbrev DyckBitBound (a b L:Nat) := ∀ i x,NLt i L→Cell a b i x→NLe x 1
abbrev DyckStep0 (a b c d e f L:Nat) := ∀ i u v,NLt i L→Cell a b i 0→Cell c d i u→Cell e f i v→NPair (Cell c d (i+1) u) (Cell e f (i+1) (v+1))
abbrev DyckStep1 (a b c d e f L:Nat) := ∀ i u v,NLt i L→Cell a b i 1→Cell c d i u→Cell e f i v→NPair (Cell c d (i+1) (u+1)) (Cell e f (i+1) v)
abbrev DyckPrefix (c d e f L:Nat) := ∀ i u v,NLe i L→Cell c d i u→Cell e f i v→NLe v u
abbrev DyckFinal (c d e f L:Nat) := ∀ u v,Cell c d L u→Cell e f L v→u=v
abbrev DyckBitLaw := ∀ x,NLe x 1→(x=0→False)→x=1
abbrev DyckLengthLaw := ∀ a b c d e f L u v,DyckInitU c d→DyckInitD e f→DyckBitBound a b L→DyckStep0 a b c d e f L→DyckStep1 a b c d e f L→DyckFinal c d e f L→Cell c d L u→Cell e f L v→2*u=L
abbrev DyckEqualLaw := ∀ c d e f L u v,DyckFinal c d e f L→Cell c d L u→Cell e f L v→u=v
abbrev DyckHeadLaw := ∀ a b c d e f L x,DyckInitU c d→DyckInitD e f→DyckBitBound a b L→DyckStep0 a b c d e f L→DyckStep1 a b c d e f L→DyckPrefix c d e f L→NLt 0 L→Cell a b 0 x→x=1
abbrev DyckLastLaw := ∀ a b c d e f L i x,DyckInitU c d→DyckInitD e f→DyckBitBound a b L→DyckStep0 a b c d e f L→DyckStep1 a b c d e f L→DyckPrefix c d e f L→DyckFinal c d e f L→i+1=L→Cell a b i x→x=0
abbrev DyckBitCells (a b:Nat) (p:DyckWord) := ∀ i,NLt i p.toList.length→Cell a b i (dyckBit p.toList i)
abbrev DyckUpCells (c d:Nat) (p:DyckWord) := ∀ i,NLe i p.toList.length→Cell c d i (dyckUp p.toList i)
abbrev DyckDownCells (e f:Nat) (p:DyckWord) := ∀ i,NLe i p.toList.length→Cell e f i (dyckDown p.toList i)

theorem dyckWordWitness (app:AppendLaw) (p:DyckWord) (no:∀ a b c d e f,
    DyckInitU c d→DyckInitD e f→DyckBitBound a b p.toList.length→DyckStep0 a b c d e f p.toList.length→DyckStep1 a b c d e f p.toList.length→DyckPrefix c d e f p.toList.length→DyckFinal c d e f p.toList.length→DyckBitCells a b p→DyckUpCells c d p→DyckDownCells e f p→False) : False := by
  let L:=p.toList.length
  apply tableExists app (dyckBit p.toList) L
  intro a na; apply na; intro b bits
  apply tableExists app (dyckUp p.toList) (L+1)
  intro c nc; apply nc; intro d ups
  apply tableExists app (dyckDown p.toList) (L+1)
  intro e ne; apply ne; intro f downs
  have uc : DyckUpCells c d p := fun i hi=>ups i ((nLtIff _ _).mpr (Nat.lt_succ_of_le ((nLeIff _ _).mp hi)))
  have dc : DyckDownCells e f p := fun i hi=>downs i ((nLtIff _ _).mpr (Nat.lt_succ_of_le ((nLeIff _ _).mp hi)))
  have u0 : DyckInitU c d := uc 0 ((nLeIff _ _).mpr (Nat.zero_le _))
  have d0 : DyckInitD e f := dc 0 ((nLeIff _ _).mpr (Nat.zero_le _))
  have bound : DyckBitBound a b L := by
    intro i x hi hx
    exact Eq.mpr (congrArg (fun t=>NLe t 1) (cellUnique hx (bits i hi))) ((nLeIff _ _).mpr (dyckBitBound p.toList i))
  have step0 : DyckStep0 a b c d e f L := by
    intro i u v hi hb hu hv no'
    have h := (nLtIff _ _).mp hi
    have b := (cellUnique hb (bits i hi)).symm
    have bd := dyckBitIsD _ b
    have eu := cellUnique hu (uc i ((nLeIff _ _).mpr (Nat.le_of_lt h)))
    have ed := cellUnique hv (dc i ((nLeIff _ _).mpr (Nat.le_of_lt h)))
    have up := dyckCountPrefixStep U p.toList i h
    have down := dyckCountPrefixStep D p.toList i h
    change dyckUp p.toList (i+1)=dyckUp p.toList i+dyckFlag U (dyckRead p.toList i) at up
    change dyckDown p.toList (i+1)=dyckDown p.toList i+dyckFlag D (dyckRead p.toList i) at down
    rw [bd,← eu] at up
    rw [bd,← ed] at down
    exact no' (Eq.mp (congrArg (Cell c d (i+1)) up) (uc (i+1) hi)) (Eq.mp (congrArg (Cell e f (i+1)) down) (dc (i+1) hi))
  have step1 : DyckStep1 a b c d e f L := by
    intro i u v hi hb hu hv no'
    have h := (nLtIff _ _).mp hi
    have b := (cellUnique hb (bits i hi)).symm
    have bu := dyckBitIsU _ b
    have eu := cellUnique hu (uc i ((nLeIff _ _).mpr (Nat.le_of_lt h)))
    have ed := cellUnique hv (dc i ((nLeIff _ _).mpr (Nat.le_of_lt h)))
    have up := dyckCountPrefixStep U p.toList i h
    have down := dyckCountPrefixStep D p.toList i h
    change dyckUp p.toList (i+1)=dyckUp p.toList i+dyckFlag U (dyckRead p.toList i) at up
    change dyckDown p.toList (i+1)=dyckDown p.toList i+dyckFlag D (dyckRead p.toList i) at down
    rw [bu,← eu] at up
    rw [bu,← ed] at down
    exact no' (Eq.mp (congrArg (Cell c d (i+1)) up) (uc (i+1) hi)) (Eq.mp (congrArg (Cell e f (i+1)) down) (dc (i+1) hi))
  have pfx : DyckPrefix c d e f L := by
    intro i u v hi hu hv
    rw [cellUnique hu (uc i hi),cellUnique hv (dc i hi)]
    exact (nLeIff _ _).mpr (p.count_D_le_count_U i)
  have final : DyckFinal c d e f L := by
    intro u v hu hv
    have hl := (nLeIff _ _).mpr (Nat.le_refl L)
    have ex := cellUnique hu (uc L hl)
    have ey := cellUnique hv (dc L hl)
    unfold dyckUp at ex; unfold dyckDown at ey
    rw [dyckTakeFull] at ex ey
    exact ex.trans (p.count_U_eq_count_D.trans ey.symm)
  exact no a b c d e f u0 d0 bound step0 step1 pfx final bits uc dc

theorem dyckStepDichotomy (law:DyckBitLaw) (s:DyckStep) : s=U∨s=D := by
  let : Decidable (s=D) := match s with | U=>isFalse (fun h=>DyckStep.noConfusion h) | D=>isTrue rfl
  by_cases h:s=D
  · exact Or.inr h
  · have hb : dyckFlag U s≤1 := by cases s with | U=>exact Nat.le_refl _ | D=>exact Nat.zero_le _
    exact Or.inl (dyckBitIsU _ (law _ ((nLeIff _ _).mpr hb) (fun e=>h (dyckBitIsD _ e))))

theorem dyckLengthValue (app:AppendLaw) (law:DyckLengthLaw) (p:DyckWord) : 2*p.semilength=p.toList.length := by
  apply Decidable.byContradiction; intro bad
  apply dyckWordWitness app p
  intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
  let L:=p.toList.length
  have leL := (nLeIff L L).mpr (Nat.le_refl _)
  have up:=ups L leL
  have down:=downs L leL
  unfold dyckUp at up; unfold dyckDown at down
  rw [dyckTakeFull] at up down
  exact bad (law a b c d e f L _ _ u0 d0 bound step0 step1 final up down)

theorem dyckEqualValue (app:AppendLaw) (law:DyckEqualLaw) (p:DyckWord) : p.semilength=p.toList.count D := by
  apply Decidable.byContradiction; intro bad
  apply dyckWordWitness app p
  intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
  let L:=p.toList.length
  have leL := (nLeIff L L).mpr (Nat.le_refl _)
  have up:=ups L leL
  have down:=downs L leL
  unfold dyckUp at up; unfold dyckDown at down
  rw [dyckTakeFull] at up down
  exact bad (law c d e f L _ _ final up down)

theorem dyckHeadValue (app:AppendLaw) (law:DyckHeadLaw) (p:DyckWord) (h:p.toList≠[]) : p.toList.head h=U := by
  have pos : 0<p.toList.length := by cases hl:p.toList with | nil=>exact False.elim (h hl) | cons a l=>exact Nat.zero_lt_succ _
  have e : dyckBit p.toList 0=1 := by
    apply Decidable.byContradiction; intro bad
    apply dyckWordWitness app p
    intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
    have hp := (nLtIff _ _).mpr pos
    exact bad (law a b c d e f p.toList.length _ u0 d0 bound step0 step1 pfx hp (bits 0 hp))
  exact (dyckReadHead p.toList h).symm.trans (dyckBitIsU _ e)

theorem dyckLastValue (app:AppendLaw) (law:DyckLastLaw) (p:DyckWord) (h:p.toList≠[]) : p.toList.getLast h=D := by
  have pos : 0<p.toList.length := by cases hl:p.toList with | nil=>exact False.elim (h hl) | cons a l=>exact Nat.zero_lt_succ _
  have he : p.toList.length-1+1=p.toList.length := (Nat.add_comm _ _).trans (addSub pos)
  have e : dyckBit p.toList (p.toList.length-1)=0 := by
    apply Decidable.byContradiction; intro bad
    apply dyckWordWitness app p
    intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
    have hp := (nLtIff _ _).mpr (Eq.mp (congrArg (Nat.lt (p.toList.length-1)) he) (Nat.lt_succ_self _))
    exact bad (law a b c d e f p.toList.length _ _ u0 d0 bound step0 step1 pfx final he (bits _ hp))
  exact (dyckReadLast p.toList h).symm.trans (dyckBitIsD _ e)
def cleanDyckZero : DyckWord := ⟨[],rfl,fun i=>by cases i <;> exact Nat.le_refl 0⟩

theorem dyckLengthZero (app:AppendLaw) (law:DyckLengthLaw) (p:DyckWord) (h:p.toList.length=0) : p.semilength=0 := by
  have e := (dyckLengthValue app law p).trans h
  cases hs:p.semilength with
  | zero => rfl
  | succ n =>
    have pos := Nat.mul_pos (Nat.zero_lt_succ 1) (Nat.zero_lt_succ n)
    rw [hs] at e
    exact False.elim (Nat.ne_of_gt pos e)

theorem dyckSemiZeroValue (app:AppendLaw) (law:DyckLengthLaw) : cleanDyckZero.semilength=0 := dyckLengthZero app law cleanDyckZero rfl

theorem dyckNilValue (app:AppendLaw) (law:DyckLengthLaw) (p:DyckWord) : p.toList=[] ↔ p=cleanDyckZero := by
  constructor
  · intro h
    have e := dyckLengthZero app law p (congrArg List.length h)
    have len := (dyckLengthValue app law p).symm.trans ((congrArg (2*·) e).trans (Nat.mul_zero _))
    cases p with
    | mk l hu hd =>
      cases l with
      | nil => rfl
      | cons a l => exact False.elim (Nat.noConfusion len)
  · intro e; cases e; rfl

theorem dyckNeNilValue (app:AppendLaw) (law:DyckLengthLaw) (p:DyckWord) : p.toList≠[] ↔ p≠cleanDyckZero := ⟨fun h e=>h ((dyckNilValue app law p).mpr e),fun h e=>h ((dyckNilValue app law p).mp e)⟩
theorem dyckListExt (p q:DyckWord) (h:p.toList=q.toList) : p=q := by
  cases p with
  | mk l hu hd =>
    cases q with
    | mk r vu vd => cases h; rfl

def dyckStepDecEq (a b:DyckStep) : Decidable (a=b) := by
  cases a <;> cases b
  · exact isTrue rfl
  · exact isFalse (fun e=>DyckStep.noConfusion e)
  · exact isFalse (fun e=>DyckStep.noConfusion e)
  · exact isTrue rfl

def dyckListEqDec : (l r : List DyckStep)→Decidable (l=r)
 | [], []=>isTrue rfl
 | [], _::_=>isFalse (fun e=>nomatch e)
 | _::_, []=>isFalse (fun e=>nomatch e)
 | a::l,b::r=>match dyckStepDecEq a b,dyckListEqDec l r with
   | isTrue h,isTrue t=>isTrue (by cases h; cases t; rfl)
   | isFalse h,_=>isFalse (fun e=>h (List.cons.inj e).1)
   | _,isFalse h=>isFalse (fun e=>h (List.cons.inj e).2)

def dyckEqDec (p q:DyckWord) : Decidable (p=q) := match dyckListEqDec p.toList q.toList with
 | isTrue h=>isTrue (dyckListExt p q h)
 | isFalse h=>isFalse (fun e=>h (congrArg DyckWord.toList e))
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
open DyckStep

def dyckSearchFrom (p:Nat→Bool) : Nat→Nat→Nat
 | a,0=>a
 | a,n+1=>bif p a then a else dyckSearchFrom p (a+1) n

structure DyckSearchSpec (p:Nat→Bool) (a n k:Nat) : Prop where
  low : a≤k
  high : k≤a+n
  miss : ∀ i,a≤i→i<k→p i=false
  hit : k<a+n→p k=true

theorem dyckSearchSpec (p:Nat→Bool) (a n:Nat) : DyckSearchSpec p a n (dyckSearchFrom p a n) := by
  induction n generalizing a with
  | zero =>
    exact ⟨Nat.le_refl _,Nat.le_refl _,fun i hi hk=>False.elim (Nat.not_lt_of_ge hi hk),fun h=>False.elim (Nat.lt_irrefl _ h)⟩
  | succ n ih =>
    cases hp:p a with
    | true =>
      change DyckSearchSpec p a (n+1) (bif p a then a else dyckSearchFrom p (a+1) n)
      rw [hp]
      exact ⟨Nat.le_refl _,Nat.le_add_right _ _,fun i hi hk=>False.elim (Nat.not_lt_of_ge hi hk),fun _=>hp⟩
    | false =>
      change DyckSearchSpec p a (n+1) (bif p a then a else dyckSearchFrom p (a+1) n)
      rw [hp]
      have h:=ih (a+1)
      have e : a+1+n=a+(n+1) := (Nat.add_assoc _ _ _).trans (congrArg (a+·) (Nat.add_comm 1 n))
      refine ⟨Nat.le_trans (Nat.le_succ _) h.low,Eq.mp (congrArg (dyckSearchFrom p (a+1) n≤·) e) h.high,?_,fun k=>h.hit (Eq.mpr (congrArg (Nat.lt (dyckSearchFrom p (a+1) n)) e) k)⟩
      intro i hi hk
      by_cases eq:i=a
      · exact eq.symm ▸ hp
      · exact h.miss i (Nat.lt_of_le_of_ne hi (fun e=>eq e.symm)) hk

theorem dyckRangeSnoc (a n : Nat) : List.range' a (n+1)=List.range' a n++[a+n] := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change a::List.range' (a+1) (n+1)=(a::List.range' (a+1) n)++[a+(n+1)]
    exact congrArg (List.cons a) ((ih (a+1)).trans (congrArg (fun t=>List.range' (a+1) n++[t]) ((Nat.add_assoc _ _ _).trans (congrArg (a+·) (Nat.add_comm _ _)))))

theorem dyckRangeLoopAppend (k:Nat) (l:List Nat) : List.range.loop k l=List.range' 0 k++l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    change List.range.loop k (k::l)=List.range' 0 (k+1)++l
    have e:=dyckRangeSnoc 0 k
    have eq:=e.trans (congrArg (fun t=>List.range' 0 k++[t]) (Nat.zero_add k))
    rw [ih,eq]
    induction (List.range' 0 k) with
    | nil => rfl
    | cons a l ih => exact congrArg (List.cons a) ih

theorem dyckRangeRange' (k:Nat) : List.range k=List.range' 0 k := (dyckRangeLoopAppend k []).trans (by induction (List.range' 0 k) with | nil => rfl | cons a l ih => exact congrArg (List.cons a) ih)

theorem dyckFindIdxGo (p:Nat→Bool) (a n:Nat) : List.findIdx.go p (List.range' a n) a=dyckSearchFrom p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    change (bif p a then a else List.findIdx.go p (List.range' (a+1) n) (a+1))=(bif p a then a else dyckSearchFrom p (a+1) n)
    rw [ih (a+1)]

abbrev dyckRetPred (p:DyckWord) (i:Nat) := decide (dyckUp p.toList (i+1)=dyckDown p.toList (i+1))

theorem dyckFirstEq (p:DyckWord) : p.firstReturn=dyckSearchFrom (dyckRetPred p) 0 p.toList.length := by
  change List.findIdx.go (dyckRetPred p) (List.range p.toList.length) 0=_
  rw [dyckRangeRange',dyckFindIdxGo]

theorem dyckFirstSpec (p:DyckWord) : DyckSearchSpec (dyckRetPred p) 0 p.toList.length p.firstReturn := Eq.mpr (congrArg (DyckSearchSpec (dyckRetPred p) 0 p.toList.length) (dyckFirstEq p)) (dyckSearchSpec _ _ _)

abbrev DyckRetBefore (c d e f r:Nat) := ∀ i u v,NLt i r→Cell c d (i+1) u→Cell e f (i+1) v→u≠v
abbrev DyckRetAt (c d e f L r:Nat) := ∀ u v,NLt r L→Cell c d (r+1) u→Cell e f (r+1) v→u=v
abbrev DyckReturnZeroLaw := ∀ (r:Nat),NLe r 0 → r = 0
abbrev DyckReturnPosLaw := ∀ a b c d e f L r,DyckInitU c d→DyckInitD e f→DyckBitBound a b L→DyckStep0 a b c d e f L→DyckStep1 a b c d e f L→DyckPrefix c d e f L→NLe r L→DyckRetBefore c d e f r→DyckRetAt c d e f L r→NLt 0 L→NLt 0 r
abbrev DyckReturnLtLaw := ∀ c d e f L r,DyckFinal c d e f L→NLe r L→DyckRetBefore c d e f r→DyckRetAt c d e f L r→NLt 0 L→NLt r L
abbrev DyckReturnHitLaw := ∀ c d e f L r u v,DyckFinal c d e f L→NLe r L→DyckRetBefore c d e f r→DyckRetAt c d e f L r→NLt 0 L→Cell c d (r+1) u→Cell e f (r+1) v→u=v
abbrev DyckReturnBeforeLaw := ∀ c d e f L r i u v,DyckPrefix c d e f L→NLe r L→DyckRetBefore c d e f r→NLt i r→Cell c d (i+1) u→Cell e f (i+1) v→NLt v u

theorem dyckSearchWitness (p:DyckWord) (c d e f:Nat) (ups:DyckUpCells c d p) (downs:DyckDownCells e f p) :
    NLe p.firstReturn p.toList.length ∧ DyckRetBefore c d e f p.firstReturn ∧ DyckRetAt c d e f p.toList.length p.firstReturn := by
  have h:=dyckFirstSpec p
  refine ⟨(nLeIff _ _).mpr (Eq.mp (congrArg (p.firstReturn≤·) (Nat.zero_add _)) h.high),?_,?_⟩
  · intro i u v hi hu hv eq
    have iLt:= (nLtIff _ _).mp hi
    have ile := (nLeIff _ _).mpr (Nat.le_trans iLt (Eq.mp (congrArg (p.firstReturn≤·) (Nat.zero_add _)) h.high))
    have eu := cellUnique hu (ups (i+1) ile)
    have ev := cellUnique hv (downs (i+1) ile)
    have e : dyckUp p.toList (i+1)=dyckDown p.toList (i+1) := eu.symm.trans (eq.trans ev)
    exact Bool.noConfusion ((h.miss i (Nat.zero_le _) iLt).symm.trans (show dyckRetPred p i=true from decide_eq_true e))
  · intro u v hr hu hv
    have rLe := (nLeIff _ _).mpr ((nLtIff _ _).mp hr)
    have eu := cellUnique hu (ups (p.firstReturn+1) rLe)
    have ev := cellUnique hv (downs (p.firstReturn+1) rLe)
    have rt := h.hit (Eq.mpr (congrArg (Nat.lt p.firstReturn) (Nat.zero_add _)) ((nLtIff _ _).mp hr))
    exact eu.trans ((of_decide_eq_true rt).trans ev.symm)

theorem dyckNonemptyLength (p:DyckWord) (h:p≠cleanDyckZero) : 0<p.toList.length := by
  cases hl:p.toList with
  | nil => exact False.elim (h (dyckListExt p cleanDyckZero hl))
  | cons a l => exact Nat.zero_lt_succ _

theorem dyckReturnZeroValue (law:DyckReturnZeroLaw) : cleanDyckZero.firstReturn=0 := by
  have hs:=dyckFirstSpec cleanDyckZero
  exact law _ ((nLeIff _ _).mpr hs.high)

theorem dyckReturnPosValue (app:AppendLaw) (law:DyckReturnPosLaw) (p:DyckWord) (h:p≠cleanDyckZero) : 0<p.firstReturn := by
  apply Decidable.byContradiction; intro bad
  apply dyckWordWitness app p
  intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
  have sr:=dyckSearchWitness p c d e f ups downs
  exact bad ((nLtIff _ _).mp (law a b c d e f _ _ u0 d0 bound step0 step1 pfx sr.1 sr.2.1 sr.2.2 ((nLtIff _ _).mpr (dyckNonemptyLength p h))))

theorem dyckReturnLtValue (app:AppendLaw) (law:DyckReturnLtLaw) (p:DyckWord) (h:p≠cleanDyckZero) : p.firstReturn<p.toList.length := by
  apply Decidable.byContradiction; intro bad
  apply dyckWordWitness app p
  intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
  have sr:=dyckSearchWitness p c d e f ups downs
  exact bad ((nLtIff _ _).mp (law c d e f _ _ final sr.1 sr.2.1 sr.2.2 ((nLtIff _ _).mpr (dyckNonemptyLength p h))))

theorem dyckReturnHitValue (app:AppendLaw) (ltLaw:DyckReturnLtLaw) (law:DyckReturnHitLaw) (p:DyckWord) (h:p≠cleanDyckZero) : dyckUp p.toList (p.firstReturn+1)=dyckDown p.toList (p.firstReturn+1) := by
  apply Decidable.byContradiction; intro bad
  apply dyckWordWitness app p
  intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
  have sr:=dyckSearchWitness p c d e f ups downs
  have hl := law c d e f p.toList.length p.firstReturn (dyckUp p.toList (p.firstReturn+1)) (dyckDown p.toList (p.firstReturn+1)) final sr.1 sr.2.1 sr.2.2 ((nLtIff _ _).mpr (dyckNonemptyLength p h))
  have leR := (nLtIff _ _).mpr (dyckReturnLtValue app ltLaw p h)
  exact bad (hl (ups _ leR) (downs _ leR))

theorem dyckReturnBeforeValue (app:AppendLaw) (law:DyckReturnBeforeLaw) (p:DyckWord) (i:Nat) (hi:i<p.firstReturn) : dyckDown p.toList (i+1)<dyckUp p.toList (i+1) := by
  apply Decidable.byContradiction; intro bad
  apply dyckWordWitness app p
  intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
  have sr:=dyckSearchWitness p c d e f ups downs
  have h := (nLeIff _ _).mpr (Nat.le_trans hi ((nLeIff _ _).mp sr.1))
  exact bad ((nLtIff _ _).mp (law c d e f _ _ i _ _ pfx sr.1 sr.2.1 ((nLtIff _ _).mpr hi) (ups _ h) (downs _ h)))
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
open DyckStep

theorem dyckCountAppend (s:DyckStep) (l r:List DyckStep) : (l++r).count s=l.count s+r.count s := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih =>
    change (a::(l++r)).count s=(a::l).count s+r.count s
    rw [dyckCountCons,dyckCountCons,ih,Nat.add_assoc,Nat.add_assoc,Nat.add_comm (r.count s) (dyckFlag s a)]

theorem dyckTakeApp (l r:List DyckStep) (i:Nat) : (l++r).take i=l.take i++r.take (i-l.length) := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a l ih =>
    cases i with
    | zero => rw [Nat.zero_sub]; cases r <;> rfl
    | succ i =>
      change a::(l++r).take i=a::(l.take i++r.take (i+1-(l.length+1)))
      rw [Nat.succ_sub_succ,ih]

def cleanDyckAdd (p q:DyckWord) : DyckWord where
  toList:=p.toList++q.toList
  count_U_eq_count_D:=by rw [dyckCountAppend,dyckCountAppend,p.count_U_eq_count_D,q.count_U_eq_count_D]
  count_D_le_count_U i:=by
    rw [dyckTakeApp,dyckCountAppend,dyckCountAppend]
    exact Nat.add_le_add (p.count_D_le_count_U _) (q.count_D_le_count_U _)

theorem dyckTakeLength (l:List DyckStep) (i:Nat) : (l.take i).length≤i := by
  induction l generalizing i with
  | nil => cases i <;> exact Nat.zero_le _
  | cons a l ih =>
    cases i with
    | zero => exact Nat.le_refl _
    | succ i => exact Nat.succ_le_succ (ih i)

theorem dyckTakeSingleton (s:DyckStep) (i:Nat) : ([D].take i).count s≤1 := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i => cases i <;> cases s <;> first | exact Nat.zero_le _ | exact Nat.le_refl _

def cleanDyckNest (p:DyckWord) : DyckWord where
  toList:=U::(p.toList++[D])
  count_U_eq_count_D:=by
    rw [dyckCountCons,dyckCountCons,dyckCountAppend,dyckCountAppend,p.count_U_eq_count_D]
    change (p.toList.count D+0)+1=(p.toList.count D+1)+0
    rfl
  count_D_le_count_U i:=by
    cases i with
    | zero => exact Nat.le_refl _
    | succ i =>
      change (U::(p.toList++[D]).take i).count D≤(U::(p.toList++[D]).take i).count U
      rw [dyckCountCons,dyckCountCons,dyckTakeApp,dyckCountAppend,dyckCountAppend]
      change (p.toList.take i).count D + ([D].take (i-p.toList.length)).count D ≤ (p.toList.take i).count U + ([D].take (i-p.toList.length)).count U + 1
      have l:=Nat.add_le_add (p.count_D_le_count_U i) (dyckTakeSingleton D (i-p.toList.length))
      exact Nat.le_trans l (Nat.add_le_add_right (Nat.le_add_right _ _) 1)

theorem dyckMapCount (s:DyckStep) (l:List DyckStep) : sumNat (l.map (dyckFlag s))=l.count s := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change dyckFlag s a+sumNat (l.map (dyckFlag s))=(a::l).count s
    rw [ih,dyckCountCons,Nat.add_comm]

theorem dyckCountGoApp (s:DyckStep) (l r:List DyckStep) (h:Nat) :
    List.countP.go (fun a=>a==s) (l++r) h=List.countP.go (fun a=>a==s) r (List.countP.go (fun a=>a==s) l h) := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih => cases a <;> cases s <;> first | exact ih (h+1) | exact ih h

theorem dyckMapScanGo (s:DyckStep) (l:List DyckStep) (h:Nat) :
    scan (l.map (dyckFlag s)) h (l.map (dyckFlag s)).length=List.countP.go (fun a=>a==s) l h := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih =>
    change scan (dyckFlag s a::l.map (dyckFlag s)) h ((l.map (dyckFlag s)).length+1)=_
    rw [scanCons]
    cases a <;> cases s <;> first | exact ih (h+1) | exact ih h

abbrev DyckOffsetLaw := ∀ a b c d n h s t,Cell a b 0 h→Cell c d 0 0→Cell a b n s→Cell c d n t→OffsetStep a b c d n→s=h+t

theorem dyckAppendValue (app:AppendLaw) (law:DyckOffsetLaw) (s:DyckStep) (l r:List DyckStep) : (l++r).count s=l.count s+r.count s := by
  apply Decidable.byContradiction; intro bad
  let h:=l.count s
  let row:=r.map (dyckFlag s)
  apply withOffsetTables app row h
  intro a b c d first first' last last' step
  have eq:=law a b c d row.length h (scan row h row.length) (scan row 0 row.length) first first' last last' step
  have e1:scan row 0 row.length=r.count s := dyckMapScanGo s r 0
  have e2:scan row h row.length=(l++r).count s := (dyckMapScanGo s r h).trans (dyckCountGoApp s l r 0).symm
  exact bad (e2.symm.trans (eq.trans (congrArg (h+·) e1)))
theorem dyckAddSemiValue (app:AppendLaw) (law:DyckOffsetLaw) (p q:DyckWord) : (cleanDyckAdd p q).semilength=p.semilength+q.semilength := dyckAppendValue app law U p.toList q.toList

theorem dyckNestSemiValue (app:AppendLaw) (law:DyckOffsetLaw) (p:DyckWord) : (cleanDyckNest p).semilength=p.semilength+1 := by
  change (U::(p.toList++[D])).count U=p.toList.count U+1
  rw [dyckCountCons,dyckAppendValue app law]
  rfl

theorem dyckNestNeZeroValue (app:AppendLaw) (law:DyckOffsetLaw) (p:DyckWord) : cleanDyckNest p≠cleanDyckZero := by
  intro e
  have h: p.semilength+1=0 := (dyckNestSemiValue app law p).symm.trans (congrArg DyckWord.semilength e)
  exact Nat.noConfusion h
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
open DyckStep

theorem dyckLengthAppend (l r:List DyckStep) : (l++r).length=l.length+r.length := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

abbrev DyckNestedLaw := ∀ c d e f L i u v,DyckPrefix c d e f L → NLe i L → Cell c d i u → Cell e f i v → NLt v (u+1)

def cleanDyckNested (p:DyckWord) : Prop := p≠cleanDyckZero ∧ ∀ ⦃i:Nat⦄,0<i → i<p.toList.length → dyckDown p.toList i<dyckUp p.toList i

theorem dyckNestedCount (p:DyckWord) (i:Nat) (hi:i≤p.toList.length) (s:DyckStep) :
    ((cleanDyckNest p).toList.take (i+1)).count s=(p.toList.take i).count s+dyckFlag s U := by
  change (U::(p.toList++[D]).take i).count s=_
  rw [dyckCountCons,dyckTakeApp,dyckCountAppend,subZero hi]
  rfl

theorem dyckNestedValue (app:AppendLaw) (off:DyckOffsetLaw) (law:DyckNestedLaw) (p:DyckWord) : cleanDyckNested (cleanDyckNest p) := by
  constructor
  · exact dyckNestNeZeroValue app off p
  · intro i hi hL
    cases i with
    | zero => exact False.elim (Nat.not_lt_zero _ hi)
    | succ i =>
      have hl:(cleanDyckNest p).toList.length=(p.toList.length+1)+1 := congrArg Nat.succ (dyckLengthAppend p.toList [D])
      have ik:i≤p.toList.length := Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ (Eq.mp (congrArg (Nat.lt (i+1)) hl) hL))
      change ((cleanDyckNest p).toList.take (i+1)).count D < ((cleanDyckNest p).toList.take (i+1)).count U
      rw [dyckNestedCount p i ik D,dyckNestedCount p i ik U]
      change dyckDown p.toList i < dyckUp p.toList i+1
      apply Decidable.byContradiction; intro bad
      apply dyckWordWitness app p
      intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
      have leI: NLe i p.toList.length := (nLeIff _ _).mpr ik
      exact bad ((nLtIff _ _).mp (law c d e f _ i _ _ pfx leI (ups i leI) (downs i leI)))
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
open DyckStep

theorem dyckDropLastRebuild (l:List DyckStep) (h:l≠[]) : l.dropLast++[l.getLast h]=l := by
  induction l with
  | nil => exact False.elim (h rfl)
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => exact congrArg (List.cons a) (ih (fun e=>nomatch e))

theorem dyckDropLastTake (l:List DyckStep) : l.dropLast=l.take (l.length-1) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => exact congrArg (List.cons a) ih

theorem dyckHeadCore (p:DyckWord) (h:p.toList≠[]) : p.toList.head h=U := by
  rcases p with ⟨l,bal,pre⟩
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l =>
    cases a with
    | U => rfl
    | D => exact False.elim (Nat.not_succ_le_zero _ (pre 1))

theorem dyckLastCore (p:DyckWord) (h:p.toList≠[]) : p.toList.getLast h=D := by
  cases e:p.toList.getLast h with
  | D => rfl
  | U =>
    have hbuild:=dyckDropLastRebuild p.toList h
    rw [e] at hbuild
    have hbal:=p.count_U_eq_count_D
    rw [←hbuild,dyckCountAppend,dyckCountAppend] at hbal
    have hp:=p.count_D_le_count_U (p.toList.length-1)
    rw [←dyckDropLastTake] at hp
    change p.toList.dropLast.count U+1=p.toList.dropLast.count D at hbal
    exact False.elim (Nat.not_lt_of_ge hp (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hbal))

theorem dyckNonemptyFromNeZero (p:DyckWord) (h:p≠cleanDyckZero) : p.toList≠[] := fun e=>h (dyckListExt p cleanDyckZero e)

theorem dyckEndsValue (l:List DyckStep) (h:l≠[]) (hd:l.head h=U) (tl:l.getLast h=D) : U::(l.dropLast.tail++[D])=l := by
  cases l with
  | nil => exact False.elim (h rfl)
  | cons a l =>
    change a=U at hd
    cases hd
    cases l with
    | nil => cases tl
    | cons b l =>
      change (b::l).getLast (fun e=>nomatch e)=D at tl
      change U::((b::l).dropLast++[D])=U::b::l
      exact congrArg (List.cons U) ((congrArg (fun x=>(b::l).dropLast++[x]) tl.symm).trans (dyckDropLastRebuild (b::l) (fun e=>nomatch e)))

theorem dyckDecomposeCore (p:DyckWord) (h:p≠cleanDyckZero) : U::(p.toList.dropLast.tail++[D])=p.toList :=
  dyckEndsValue p.toList (dyckNonemptyFromNeZero p h) (dyckHeadCore p _) (dyckLastCore p _)

theorem dyckDecomposeValue (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (p:DyckWord) (h:p≠cleanDyckZero) : U::(p.toList.dropLast.tail++[D])=p.toList :=
  dyckEndsValue p.toList (dyckNonemptyFromNeZero p h) (dyckHeadValue app head p _) (dyckLastValue app last p _)

theorem dyckTakeAll (l:List DyckStep) (i:Nat) (hi:l.length≤i) : l.take i=l := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a l ih =>
    cases i with
    | zero => exact False.elim (Nat.not_succ_le_zero _ hi)
    | succ i => exact congrArg (List.cons a) (ih i (Nat.le_of_succ_le_succ hi))

def cleanDyckDenest (p:DyckWord) (hn:cleanDyckNested p) : DyckWord where
  toList:=p.toList.dropLast.tail
  count_U_eq_count_D:=by
    have he:=p.count_U_eq_count_D
    rw [←dyckDecomposeCore p hn.1,dyckCountCons,dyckCountCons,dyckCountAppend,dyckCountAppend] at he
    change (p.toList.dropLast.tail.count U+0)+1=(p.toList.dropLast.tail.count D+1)+0 at he
    exact Nat.succ.inj he
  count_D_le_count_U i:=by
    let l:=p.toList.dropLast.tail
    by_cases h:l.length≤i
    · rw [dyckTakeAll l i h]
      have he:=p.count_U_eq_count_D
      rw [←dyckDecomposeCore p hn.1,dyckCountCons,dyckCountCons,dyckCountAppend,dyckCountAppend] at he
      change (l.count U+0)+1=(l.count D+1)+0 at he
      exact Nat.le_of_eq (Nat.succ.inj he).symm
    · have hi:i<l.length := Nat.lt_of_not_ge h
      have he:p.toList=U::(l++[D]) := (dyckDecomposeCore p hn.1).symm
      have hl:p.toList.length=l.length+1+1 := (congrArg List.length he).trans (congrArg Nat.succ (dyckLengthAppend l [D]))
      have hL:i+1<p.toList.length := Eq.mpr (congrArg (Nat.lt (i+1)) hl) (Nat.lt_trans (Nat.succ_lt_succ hi) (Nat.lt_succ_self _))
      have hp := hn.2 (Nat.zero_lt_succ i) hL
      change (p.toList.take (i+1)).count D<(p.toList.take (i+1)).count U at hp
      rw [he] at hp
      change (U::(l++[D]).take i).count D<(U::(l++[D]).take i).count U at hp
      rw [dyckCountCons,dyckCountCons,dyckTakeApp,dyckCountAppend,dyckCountAppend,subZero (Nat.le_of_lt hi)] at hp
      change (l.take i).count D < (l.take i).count U+1 at hp
      exact Nat.le_of_lt_succ hp

theorem dyckNestDenestValue (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (p:DyckWord) (hn:cleanDyckNested p) : cleanDyckNest (cleanDyckDenest p hn)=p :=
  dyckListExt _ _ (dyckDecomposeValue app head last p hn.1)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
open DyckStep

theorem dyckNestedCore (p:DyckWord) : cleanDyckNested (cleanDyckNest p) := by
  constructor
  · intro h; have e:=congrArg DyckWord.toList h; cases e
  · intro i hi hL
    cases i with
    | zero => exact False.elim (Nat.not_lt_zero _ hi)
    | succ i =>
      have hl:(cleanDyckNest p).toList.length=(p.toList.length+1)+1 := congrArg Nat.succ (dyckLengthAppend p.toList [D])
      have ik:i≤p.toList.length := Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ (Eq.mp (congrArg (Nat.lt (i+1)) hl) hL))
      change ((cleanDyckNest p).toList.take (i+1)).count D < ((cleanDyckNest p).toList.take (i+1)).count U
      rw [dyckNestedCount p i ik D,dyckNestedCount p i ik U]
      exact Nat.lt_succ_of_le (p.count_D_le_count_U i)

abbrev dyckDenestNest (p:DyckWord) := cleanDyckDenest (cleanDyckNest p) (dyckNestedCore p)

theorem dyckDropLastLen (l:List DyckStep) : l.dropLast.length=l.length-1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l => exact congrArg Nat.succ ih

theorem dyckTailLen (l:List DyckStep) : l.tail.length=l.length-1 := by cases l <;> rfl

theorem dyckDenestNestLength (p:DyckWord) : (dyckDenestNest p).toList.length=p.toList.length := by
  change (U::(p.toList++[D])).dropLast.tail.length=p.toList.length
  rw [dyckTailLen,dyckDropLastLen]
  change ((p.toList++[D]).length+1)-1-1=p.toList.length
  rw [dyckLengthAppend]
  rfl

theorem dyckReadAppendLeft (l r:List DyckStep) (i:Nat) (h:i<l.length) : dyckRead (l++r) i=dyckRead l i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem dyckReadDropLast (l:List DyckStep) (i:Nat) (h:i<l.dropLast.length) : dyckRead l.dropLast i=dyckRead l i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>
    cases l with
    | nil=>exact False.elim (Nat.not_lt_zero _ h)
    | cons b l=>
      cases i with
      | zero=>rfl
      | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem dyckReadTail (l:List DyckStep) (i:Nat) : dyckRead l.tail i=dyckRead l (i+1) := by cases l <;> rfl

theorem dyckBitExt (l r:List DyckStep) (hlen:l.length=r.length) (h:∀ i,i<l.length→dyckBit l i=dyckBit r i) : l=r := by
  induction l generalizing r with
  | nil=>cases r with | nil=>rfl | cons a r=>cases hlen
  | cons a l ih=>
    cases r with
    | nil=>cases hlen
    | cons b r=>
      have e0:=h 0 (Nat.zero_lt_succ _)
      have eq:a=b := by cases a <;> cases b <;> first | rfl | exact False.elim (Nat.noConfusion e0)
      subst b
      exact congrArg (List.cons a) (ih r (Nat.succ.inj hlen) (fun i hi=>h (i+1) (Nat.succ_lt_succ hi)))

abbrev DyckShiftLaw := ∀ a b c d e f L i u v,
  (∀ j x,NLt j L→Cell a b j x→Cell c d (j+1) x) →
  (∀ j x,NLt j L→Cell e f j x→Cell c d (j+1) x) → NLt i L→Cell a b i u→Cell e f i v→u=v

theorem dyckDenestNestValue (app:AppendLaw) (law:DyckShiftLaw) (p:DyckWord) : dyckDenestNest p=p := by
  apply dyckListExt
  let mid:=p.toList
  let nested:=(cleanDyckNest p).toList
  let denested:=(dyckDenestNest p).toList
  have len:=dyckDenestNestLength p
  apply dyckBitExt denested mid len
  intro i hi
  apply Decidable.byContradiction; intro bad
  let L:=mid.length
  have hl:nested.length=L+1+1 := congrArg Nat.succ (dyckLengthAppend mid [D])
  apply tableExists app (dyckBit mid) L
  intro a na; apply na; intro b atab
  apply tableExists app (dyckBit nested) nested.length
  intro c nc; apply nc; intro d ct
  apply tableExists app (dyckBit denested) L
  intro e ne; apply ne; intro f et
  have sh1:∀ j x,NLt j L→Cell a b j x→Cell c d (j+1) x := by
    intro j x hj hx
    have jlt: j<mid.length := (nLtIff _ _).mp hj
    have jnest : j+1<nested.length := Eq.mpr (congrArg (Nat.lt (j+1)) hl) (Nat.lt_trans (Nat.succ_lt_succ jlt) (Nat.lt_succ_self _))
    have fit:=cellUnique hx (atab j hj)
    have sh:dyckBit nested (j+1)=dyckBit mid j := congrArg (dyckFlag U) (dyckReadAppendLeft mid [D] j jlt)
    exact fit.symm ▸ sh ▸ ct (j+1) ((nLtIff _ _).mpr jnest)
  have sh2:∀ j x,NLt j L→Cell e f j x→Cell c d (j+1) x := by
    intro j x hj hx
    have jlt:j<L := (nLtIff _ _).mp hj
    have jnest : j+1<nested.length := Eq.mpr (congrArg (Nat.lt (j+1)) hl) (Nat.lt_trans (Nat.succ_lt_succ jlt) (Nat.lt_succ_self _))
    have jdl:j+1<nested.dropLast.length := by
      rw [dyckDropLastLen,hl]
      exact Nat.succ_lt_succ jlt
    have fit:=cellUnique hx (et j hj)
    have sh:dyckBit denested j=dyckBit nested (j+1) := congrArg (dyckFlag U) ((dyckReadTail nested.dropLast j).trans (dyckReadDropLast nested (j+1) jdl))
    exact fit.symm ▸ sh.symm ▸ ct (j+1) ((nLtIff _ _).mpr jnest)
  have live:NLt i L := (nLtIff _ _).mpr (Eq.mp (congrArg (Nat.lt i) len) hi)
  exact bad (law a b c d e f L i _ _ sh1 sh2 live (atab i live) (et i live)).symm
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
open DyckStep
-- Full formula matching the PA receipt, including both proposed and actual searches.
abbrev DyckReturnUniq := ∀ c d e f L r R,NLe r L → DyckRetBefore c d e f r → DyckRetAt c d e f L r → NLt R L → DyckRetBefore c d e f R → DyckRetAt c d e f L R → r=R

theorem dyckFirstUniqueValue (app:AppendLaw) (law:DyckReturnUniq) (p:DyckWord) (r:Nat) (hr:r<p.toList.length)
    (miss:∀ i:Nat,i<r→dyckUp p.toList (i+1)≠dyckDown p.toList (i+1))
    (hit:dyckUp p.toList (r+1)=dyckDown p.toList (r+1)) : p.firstReturn=r := by
  apply Decidable.byContradiction; intro bad
  apply dyckWordWitness app p
  intro a b c d e f u0 d0 bound step0 step1 pfx final bits ups downs
  have sr:=dyckSearchWitness p c d e f ups downs
  have missCell:DyckRetBefore c d e f r := by
    intro i u v hi hu hv he
    have ile: NLe (i+1) p.toList.length := (nLeIff _ _).mpr (Nat.le_trans ((nLtIff _ _).mp hi) (Nat.le_of_lt hr))
    exact miss i ((nLtIff _ _).mp hi) ((cellUnique hu (ups (i+1) ile)).symm.trans (he.trans (cellUnique hv (downs (i+1) ile))))
  have hitCell:DyckRetAt c d e f p.toList.length r := by
    intro u v hrr hu hv
    have ile:NLe (r+1) p.toList.length := (nLtIff _ _).mpr hr
    exact (cellUnique hu (ups (r+1) ile)).trans (hit.trans (cellUnique hv (downs (r+1) ile)).symm)
  exact bad (law c d e f _ _ r sr.1 sr.2.1 sr.2.2 ((nLtIff _ _).mpr hr) missCell hitCell)

theorem dyckAppendNil (l:List DyckStep) : l++[]=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem dyckTakeAppendBound (l r:List DyckStep) (i:Nat) (h:i≤l.length) : (l++r).take i=l.take i := by
  rw [dyckTakeApp,subZero h]
  cases r <;> exact dyckAppendNil _

theorem dyckFirstAddValue (app:AppendLaw) (ll:DyckReturnLtLaw) (hh:DyckReturnHitLaw) (bb:DyckReturnBeforeLaw) (uniq:DyckReturnUniq) (p q:DyckWord) :
    (cleanDyckAdd p q).firstReturn=if p=cleanDyckZero then q.firstReturn else p.firstReturn := by
  by_cases h:p=cleanDyckZero
  · rw [if_pos h]
    cases h
    rfl
  · rw [if_neg h]
    have hret:=dyckReturnLtValue app ll p h
    apply dyckFirstUniqueValue app uniq
    · change p.firstReturn<(p.toList++q.toList).length
      rw [dyckLengthAppend]
      exact Nat.lt_of_lt_of_le hret (Nat.le_add_right _ _)
    · intro i hi
      change ((p.toList++q.toList).take (i+1)).count U≠((p.toList++q.toList).take (i+1)).count D
      rw [dyckTakeAppendBound p.toList q.toList _ (Nat.le_trans hi (Nat.le_of_lt hret))]
      exact (Nat.ne_of_lt (dyckReturnBeforeValue app bb p i hi)).symm
    · change ((p.toList++q.toList).take (p.firstReturn+1)).count U=((p.toList++q.toList).take (p.firstReturn+1)).count D
      rw [dyckTakeAppendBound p.toList q.toList _ hret]
      exact dyckReturnHitValue app ll hh p h

theorem dyckFirstNestValue (app:AppendLaw) (uniq:DyckReturnUniq) (p:DyckWord) :
    (cleanDyckNest p).firstReturn=p.toList.length+1 := by
  have hl:(cleanDyckNest p).toList.length=p.toList.length+1+1 := congrArg Nat.succ (dyckLengthAppend p.toList [D])
  apply dyckFirstUniqueValue app uniq
  · exact Eq.mpr (congrArg (Nat.lt (p.toList.length+1)) hl) (Nat.lt_succ_self _)
  · intro i hi
    change ((cleanDyckNest p).toList.take (i+1)).count U≠((cleanDyckNest p).toList.take (i+1)).count D
    rw [dyckNestedCount p i (Nat.le_of_lt_succ hi) U,dyckNestedCount p i (Nat.le_of_lt_succ hi) D]
    exact (Nat.ne_of_lt (Nat.lt_succ_of_le (p.count_D_le_count_U i))).symm
  · change ((cleanDyckNest p).toList.take (p.toList.length+1+1)).count U=((cleanDyckNest p).toList.take (p.toList.length+1+1)).count D
    rw [←hl,dyckTakeFull]
    exact (cleanDyckNest p).count_U_eq_count_D
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
open DyckStep

theorem dyckTakeTakeBound (l:List DyckStep) (i k:Nat) (h:k≤i) : (l.take i).take k=l.take k := by
  induction l generalizing i k with
  | nil=>cases i <;> cases k <;> rfl
  | cons a l ih=>
    cases i with
    | zero=>cases k with | zero=>rfl | succ k=>exact False.elim (Nat.not_succ_le_zero _ h)
    | succ i=>
      cases k with
      | zero=>rfl
      | succ k=>exact congrArg (List.cons a) (ih i k (Nat.le_of_succ_le_succ h))

theorem dyckTakeLenExact (l:List DyckStep) (i:Nat) (h:i≤l.length) : (l.take i).length=i := by
  induction l generalizing i with
  | nil=>cases i with | zero=>rfl | succ i=>exact False.elim (Nat.not_succ_le_zero _ h)
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact congrArg Nat.succ (ih i (Nat.le_of_succ_le_succ h))

theorem dyckTakeDrop (l:List DyckStep) (i:Nat) : l.take i++l.drop i=l := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact congrArg (List.cons a) (ih i)

theorem dyckTakeDropPrefix (l:List DyckStep) (i k:Nat) : l.take i++(l.drop i).take k=l.take (i+k) := by
  induction l generalizing i k with
  | nil=>cases i <;> cases k <;> rfl
  | cons a l ih=>
    cases i with
    | zero=>rw [Nat.zero_add]; rfl
    | succ i=>
      rw [Nat.succ_add]
      exact congrArg (List.cons a) (ih i k)

def cleanDyckTake (p:DyckWord) (i:Nat) (h:dyckUp p.toList i=dyckDown p.toList i) : DyckWord where
  toList:=p.toList.take i
  count_U_eq_count_D:=h
  count_D_le_count_U k:=by
    cases Nat.le_total k i with
    | inl hi=>rw [dyckTakeTakeBound p.toList i k hi]; exact p.count_D_le_count_U k
    | inr hi=>rw [dyckTakeAll (p.toList.take i) k (Nat.le_trans (dyckTakeLength p.toList i) hi)]; exact p.count_D_le_count_U i

theorem dyckLeftAddCancel (a b c:Nat) (h:a+b=a+c) : b=c := by
  induction a with
  | zero => exact (Nat.zero_add b).symm.trans (h.trans (Nat.zero_add c))
  | succ a ih => exact ih (Nat.succ.inj ((Nat.succ_add a b).symm.trans (h.trans (Nat.succ_add a c))))

theorem dyckLeftAddLeCancel (a b c:Nat) (h:a+b≤a+c) : b≤c := by
  induction a with
  | zero => rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih => rw [Nat.succ_add,Nat.succ_add] at h; exact ih (Nat.le_of_succ_le_succ h)

def cleanDyckDrop (p:DyckWord) (i:Nat) (h:dyckUp p.toList i=dyckDown p.toList i) : DyckWord where
  toList:=p.toList.drop i
  count_U_eq_count_D:=by
    have eql:=p.count_U_eq_count_D
    rw [←dyckTakeDrop p.toList i,dyckCountAppend,dyckCountAppend] at eql
    exact dyckLeftAddCancel _ _ _ ((congrArg (fun x=>x+(p.toList.drop i).count U) h).symm.trans eql)
  count_D_le_count_U k:=by
    have hp:=p.count_D_le_count_U (i+k)
    rw [←dyckTakeDropPrefix p.toList i k,dyckCountAppend,dyckCountAppend] at hp
    rw [show (p.toList.take i).count U=(p.toList.take i).count D from h] at hp
    exact dyckLeftAddLeCancel _ _ _ hp

theorem dyckFirstLtCore (p:DyckWord) (h:p≠cleanDyckZero) : p.firstReturn<p.toList.length := by
  have hs:=dyckFirstSpec p
  apply Decidable.byContradiction; intro no
  have eq:p.firstReturn=p.toList.length := Nat.le_antisymm (Eq.mp (congrArg (Nat.le p.firstReturn) (Nat.zero_add _)) hs.high) (Nat.le_of_not_gt no)
  have pos:=dyckNonemptyLength p h
  have eq1:p.toList.length-1+1=p.toList.length := (Nat.add_comm _ _).trans (addSub pos)
  have lt:p.toList.length-1<p.firstReturn := Eq.mpr (congrArg (Nat.lt (p.toList.length-1)) eq) (Eq.mp (congrArg (Nat.lt (p.toList.length-1)) eq1) (Nat.lt_succ_self _))
  have miss:=hs.miss (p.toList.length-1) (Nat.zero_le _) lt
  have hit:dyckRetPred p (p.toList.length-1)=true := by
    apply decide_eq_true
    change (p.toList.take (p.toList.length-1+1)).count U=(p.toList.take (p.toList.length-1+1)).count D
    rw [eq1,dyckTakeFull]
    exact p.count_U_eq_count_D
  exact Bool.noConfusion (miss.symm.trans hit)

theorem dyckFirstHitCore (p:DyckWord) (h:p≠cleanDyckZero) : dyckUp p.toList (p.firstReturn+1)=dyckDown p.toList (p.firstReturn+1) :=
  of_decide_eq_true ((dyckFirstSpec p).hit (Eq.mpr (congrArg (Nat.lt p.firstReturn) (Nat.zero_add _)) (dyckFirstLtCore p h)))

theorem dyckFirstBeforeCore (p:DyckWord) (i:Nat) (h:i<p.firstReturn) : dyckDown p.toList (i+1)<dyckUp p.toList (i+1) := by
  have miss:dyckRetPred p i=false := (dyckFirstSpec p).miss i (Nat.zero_le _) h
  have ne:dyckUp p.toList (i+1)≠dyckDown p.toList (i+1) := fun eq=>Bool.noConfusion (miss.symm.trans (decide_eq_true eq))
  exact Nat.lt_of_le_of_ne (p.count_D_le_count_U (i+1)) ne.symm

theorem dyckFirstTakeNested (p:DyckWord) (h:p≠cleanDyckZero) : cleanDyckNested (cleanDyckTake p (p.firstReturn+1) (dyckFirstHitCore p h)) := by
  constructor
  · intro e
    have el:=congrArg (fun q:DyckWord=>q.toList.length) e
    change (p.toList.take (p.firstReturn+1)).length=0 at el
    rw [dyckTakeLenExact _ _ (dyckFirstLtCore p h)] at el
    exact Nat.noConfusion el
  · intro i hi hl
    change i<(p.toList.take (p.firstReturn+1)).length at hl
    rw [dyckTakeLenExact _ _ (dyckFirstLtCore p h)] at hl
    change ((p.toList.take (p.firstReturn+1)).take i).count D<((p.toList.take (p.firstReturn+1)).take i).count U
    rw [dyckTakeTakeBound _ _ _ (Nat.le_of_lt hl)]
    cases i with
    | zero=>exact False.elim (Nat.not_lt_zero _ hi)
    | succ i=>exact dyckFirstBeforeCore p i (Nat.lt_of_succ_lt_succ hl)

def cleanDyckInside (p:DyckWord) : DyckWord :=
  if h:p=cleanDyckZero then cleanDyckZero else cleanDyckDenest (cleanDyckTake p (p.firstReturn+1) (dyckFirstHitCore p h)) (dyckFirstTakeNested p h)

def cleanDyckOutside (p:DyckWord) : DyckWord :=
  if h:p=cleanDyckZero then cleanDyckZero else cleanDyckDrop p (p.firstReturn+1) (dyckFirstHitCore p h)
theorem dyckPartDecompositionValue (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (p:DyckWord) (h:p≠cleanDyckZero) :
    cleanDyckAdd (cleanDyckNest (cleanDyckInside p)) (cleanDyckOutside p)=p := by
  unfold cleanDyckInside cleanDyckOutside
  rw [dif_neg h,dif_neg h,dyckNestDenestValue app head last]
  exact dyckListExt _ _ (dyckTakeDrop p.toList (p.firstReturn+1))

theorem dyckPartSemiValue (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (p:DyckWord) (h:p≠cleanDyckZero) :
    (cleanDyckInside p).semilength+(cleanDyckOutside p).semilength+1=p.semilength := by
  have eq:=congrArg DyckWord.semilength (dyckPartDecompositionValue app head last p h)
  rw [dyckAddSemiValue app off,dyckNestSemiValue app off] at eq
  have e:(cleanDyckInside p).semilength+(cleanDyckOutside p).semilength+1=((cleanDyckInside p).semilength+1)+(cleanDyckOutside p).semilength :=
    (Nat.add_assoc _ _ _).trans ((congrArg ((cleanDyckInside p).semilength+·) (Nat.add_comm _ _)).trans (Nat.add_assoc _ _ _).symm)
  exact e.trans eq

abbrev DyckPartBoundLaw := ∀ i o n,i+o+1=n→NPair (NLt i n) (NLt o n)

theorem dyckPartBoundValues (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (law:DyckPartBoundLaw) (p:DyckWord) (h:p≠cleanDyckZero) :
    (cleanDyckInside p).semilength<p.semilength ∧ (cleanDyckOutside p).semilength<p.semilength := by
  have he:=dyckPartSemiValue app head last off p h
  have pair:=law _ _ _ he
  constructor
  · apply Decidable.byContradiction; intro bad
    exact pair (fun a b=>bad ((nLtIff _ _).mp a))
  · apply Decidable.byContradiction; intro bad
    exact pair (fun a b=>bad ((nLtIff _ _).mp b))

theorem dyckSemiZeroEq (app:AppendLaw) (law:DyckLengthLaw) (p:DyckWord) (h:p.semilength=0) : p=cleanDyckZero := by
  have l:=dyckLengthValue app law p
  rw [h,Nat.mul_zero] at l
  apply dyckListExt
  cases eq:p.toList with
  | nil=>rfl
  | cons a l2=>exact False.elim (Nat.noConfusion (Eq.mp (congrArg (fun l=>0=l.length) eq) l))

theorem dyckInsideZeroValue (app:AppendLaw) (law:DyckLengthLaw) : cleanDyckInside cleanDyckZero=cleanDyckZero := by
  apply dyckSemiZeroEq app law
  unfold cleanDyckInside
  rw [dif_pos rfl]
  rfl

theorem dyckOutsideZeroValue (app:AppendLaw) (law:DyckLengthLaw) : cleanDyckOutside cleanDyckZero=cleanDyckZero := by
  apply dyckSemiZeroEq app law
  unfold cleanDyckOutside
  rw [dif_pos rfl]
  rfl
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
open DyckStep

theorem dyckAddNeZero (p q:DyckWord) (h:p≠cleanDyckZero) : cleanDyckAdd p q≠cleanDyckZero := by
  intro e
  have he:=congrArg DyckWord.toList e
  change p.toList++q.toList=[] at he
  cases hp:p.toList with
  | nil=>exact h (dyckListExt p cleanDyckZero hp)
  | cons a l=> rw [hp] at he; cases he

theorem dyckDropAppendBound (l r:List DyckStep) (i:Nat) (hi:i≤l.length) : (l++r).drop i=l.drop i++r := by
  induction l generalizing i with
  | nil=>cases i with | zero=>cases r <;> rfl | succ i=>exact False.elim (Nat.not_succ_le_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.le_of_succ_le_succ hi)

theorem dyckDropAll (l:List DyckStep) (i:Nat) (hi:l.length≤i) : l.drop i=[] := by
  induction l generalizing i with
  | nil=>cases i <;> rfl
  | cons a l ih=>cases i with | zero=>exact False.elim (Nat.not_succ_le_zero _ hi) | succ i=>exact ih i (Nat.le_of_succ_le_succ hi)

theorem dyckInsideAddValue (app:AppendLaw) (ll:DyckReturnLtLaw) (hh:DyckReturnHitLaw) (bb:DyckReturnBeforeLaw) (uniq:DyckReturnUniq) (p q:DyckWord) (h:p≠cleanDyckZero) :
    cleanDyckInside (cleanDyckAdd p q)=cleanDyckInside p := by
  have hr:=dyckFirstAddValue app ll hh bb uniq p q
  rw [if_neg h] at hr
  unfold cleanDyckInside
  rw [dif_neg (dyckAddNeZero p q h),dif_neg h]
  apply dyckListExt
  change ((p.toList++q.toList).take ((cleanDyckAdd p q).firstReturn+1)).dropLast.tail=(p.toList.take (p.firstReturn+1)).dropLast.tail
  rw [hr,dyckTakeAppendBound p.toList q.toList _ (dyckReturnLtValue app ll p h)]

theorem dyckOutsideAddValue (app:AppendLaw) (ll:DyckReturnLtLaw) (hh:DyckReturnHitLaw) (bb:DyckReturnBeforeLaw) (uniq:DyckReturnUniq) (p q:DyckWord) (h:p≠cleanDyckZero) :
    cleanDyckOutside (cleanDyckAdd p q)=cleanDyckAdd (cleanDyckOutside p) q := by
  have hr:=dyckFirstAddValue app ll hh bb uniq p q
  rw [if_neg h] at hr
  unfold cleanDyckOutside
  rw [dif_neg (dyckAddNeZero p q h),dif_neg h]
  apply dyckListExt
  change (p.toList++q.toList).drop ((cleanDyckAdd p q).firstReturn+1)=p.toList.drop (p.firstReturn+1)++q.toList
  rw [hr,dyckDropAppendBound p.toList q.toList _ (dyckReturnLtValue app ll p h)]

theorem dyckInsideNestValue (app:AppendLaw) (uniq:DyckReturnUniq) (shift:DyckShiftLaw) (p:DyckWord) : cleanDyckInside (cleanDyckNest p)=p := by
  have hr:=dyckFirstNestValue app uniq p
  have hl:(cleanDyckNest p).toList.length=p.toList.length+1+1 := congrArg Nat.succ (dyckLengthAppend p.toList [D])
  unfold cleanDyckInside
  rw [dif_neg (dyckNestedCore p).1]
  apply dyckListExt
  change ((cleanDyckNest p).toList.take ((cleanDyckNest p).firstReturn+1)).dropLast.tail=p.toList
  rw [hr,←hl,dyckTakeFull]
  exact congrArg DyckWord.toList (dyckDenestNestValue app shift p)

theorem dyckOutsideNestValue (app:AppendLaw) (uniq:DyckReturnUniq) (p:DyckWord) : cleanDyckOutside (cleanDyckNest p)=cleanDyckZero := by
  have hr:=dyckFirstNestValue app uniq p
  have hl:(cleanDyckNest p).toList.length=p.toList.length+1+1 := congrArg Nat.succ (dyckLengthAppend p.toList [D])
  unfold cleanDyckOutside
  rw [dif_neg (dyckNestedCore p).1]
  apply dyckListExt
  change (cleanDyckNest p).toList.drop ((cleanDyckNest p).firstReturn+1)=[]
  rw [hr,←hl]
  exact dyckDropAll _ _ (Nat.le_refl _)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
open DyckStep BinaryTree

theorem dyckPartDecompCore (p:DyckWord) (h:p≠cleanDyckZero) : cleanDyckAdd (cleanDyckNest (cleanDyckInside p)) (cleanDyckOutside p)=p := by
  unfold cleanDyckInside cleanDyckOutside
  rw [dif_neg h,dif_neg h]
  apply dyckListExt
  change (U::(((p.toList.take (p.firstReturn+1)).dropLast.tail)++[D]))++p.toList.drop (p.firstReturn+1)=p.toList
  have e:=dyckDecomposeCore (cleanDyckTake p (p.firstReturn+1) (dyckFirstHitCore p h)) (dyckFirstTakeNested p h).1
  change U::(((p.toList.take (p.firstReturn+1)).dropLast.tail)++[D])=p.toList.take (p.firstReturn+1) at e
  rw [e,dyckTakeDrop]

theorem dyckPartSemiCore (p:DyckWord) (h:p≠cleanDyckZero) : (cleanDyckInside p).semilength+(cleanDyckOutside p).semilength+1=p.semilength := by
  have e:=congrArg DyckWord.semilength (dyckPartDecompCore p h)
  change ((U::((cleanDyckInside p).toList++[D]))++(cleanDyckOutside p).toList).count U=p.semilength at e
  rw [dyckCountAppend,dyckCountCons,dyckCountAppend] at e
  change ((cleanDyckInside p).semilength+0+1)+(cleanDyckOutside p).semilength=p.semilength at e
  exact ((Nat.add_assoc _ _ _).trans ((congrArg ((cleanDyckInside p).semilength+·) (Nat.add_comm _ _)).trans (Nat.add_assoc _ _ _).symm)).trans e

theorem dyckPartInsideLtCore (p:DyckWord) (h:p≠cleanDyckZero) : (cleanDyckInside p).semilength<p.semilength := by
  rw [←dyckPartSemiCore p h]
  exact Nat.succ_le_succ (Nat.le_add_right _ _)

theorem dyckPartOutsideLtCore (p:DyckWord) (h:p≠cleanDyckZero) : (cleanDyckOutside p).semilength<p.semilength := by
  rw [←dyckPartSemiCore p h]
  exact Nat.succ_le_succ (Nat.le_add_left _ _)

def cleanDyckToTree (p:DyckWord) : BinaryTree Unit :=
  if p=cleanDyckZero then BinaryTree.nil else BinaryTree.node () (cleanDyckToTree (cleanDyckInside p)) (cleanDyckToTree (cleanDyckOutside p))
termination_by p.semilength
decreasing_by exacts [dyckPartInsideLtCore _ ‹_›,dyckPartOutsideLtCore _ ‹_›]

def cleanDyckOfTree : BinaryTree Unit→DyckWord
  | .nil=>cleanDyckZero
  | .node _ l r=>cleanDyckAdd (cleanDyckNest (cleanDyckOfTree l)) (cleanDyckOfTree r)
def dyckTreeF (p:DyckWord) (rec:∀ y:DyckWord,y.semilength<p.semilength→BinaryTree Unit) : BinaryTree Unit :=
  if h:p=cleanDyckZero then BinaryTree.nil else BinaryTree.node () (rec (cleanDyckInside p) (dyckPartInsideLtCore p h)) (rec (cleanDyckOutside p) (dyckPartOutsideLtCore p h))

abbrev dyckTreeGo (fuel:Nat) (p:DyckWord) (h:p.semilength<fuel) : BinaryTree Unit := WellFounded.Nat.fix.go DyckWord.semilength dyckTreeF fuel p h

theorem dyckNodeCongr (a b c d:BinaryTree Unit) (h:a=b) (i:c=d) : BinaryTree.node () a c=BinaryTree.node () b d := by cases h; cases i; rfl

theorem dyckTreeGoCongr (n m:Nat) (p:DyckWord) (hn:p.semilength<n) (hm:p.semilength<m) : dyckTreeGo n p hn=dyckTreeGo m p hm := by
  induction n generalizing m p with
  | zero=>exact False.elim (Nat.not_lt_zero _ hn)
  | succ n ih=>
    cases m with
    | zero=>exact False.elim (Nat.not_lt_zero _ hm)
    | succ m=>
      change dyckTreeF p (fun y h=>dyckTreeGo n y (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ hn)))=dyckTreeF p (fun y h=>dyckTreeGo m y (Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ hm)))
      unfold dyckTreeF
      by_cases h:p=cleanDyckZero
      · rw [dif_pos h,dif_pos h]
      · rw [dif_neg h,dif_neg h]
        exact dyckNodeCongr _ _ _ _ (ih m (cleanDyckInside p) _ _) (ih m (cleanDyckOutside p) _ _)

theorem dyckTreeGoNative (n:Nat) (p:DyckWord) (hn:p.semilength<n) : dyckTreeGo n p hn=cleanDyckToTree p := by
  delta cleanDyckToTree
  change dyckTreeGo n p hn=WellFounded.Nat.fix DyckWord.semilength dyckTreeF p
  delta WellFounded.Nat.fix
  apply dyckTreeGoCongr

theorem dyckTreeUnfold (p:DyckWord) : cleanDyckToTree p=if p=cleanDyckZero then BinaryTree.nil else BinaryTree.node () (cleanDyckToTree (cleanDyckInside p)) (cleanDyckToTree (cleanDyckOutside p)) := by
  rw [←dyckTreeGoNative (p.semilength+1) p (Nat.lt_succ_self _)]
  change dyckTreeF p (fun y h=>dyckTreeGo p.semilength y h)=_
  unfold dyckTreeF
  by_cases h:p=cleanDyckZero
  · rw [dif_pos h,if_pos h]
  · rw [dif_neg h,if_neg h]
    exact dyckNodeCongr _ _ _ _ (dyckTreeGoNative _ _ _) (dyckTreeGoNative _ _ _)
theorem dyckOfToFuel (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (n:Nat) (p:DyckWord) (hp:p.semilength≤n) : cleanDyckOfTree (cleanDyckToTree p)=p := by
  induction n generalizing p with
  | zero=>
    by_cases h:p=cleanDyckZero
    · cases h; rw [dyckTreeUnfold,if_pos rfl]; rfl
    · exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (dyckPartBoundValues app head last off bounds p h).1 hp))
  | succ n ih=>
    by_cases h:p=cleanDyckZero
    · cases h; rw [dyckTreeUnfold,if_pos rfl]; rfl
    · rw [dyckTreeUnfold,if_neg h]
      change cleanDyckAdd (cleanDyckNest (cleanDyckOfTree (cleanDyckToTree (cleanDyckInside p)))) (cleanDyckOfTree (cleanDyckToTree (cleanDyckOutside p)))=p
      have bd:=dyckPartBoundValues app head last off bounds p h
      rw [ih (cleanDyckInside p) (Nat.le_of_succ_le_succ (Nat.le_trans bd.1 hp)),ih (cleanDyckOutside p) (Nat.le_of_succ_le_succ (Nat.le_trans bd.2 hp))]
      exact dyckPartDecompositionValue app head last p h

theorem dyckOfToValue (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (p:DyckWord) : cleanDyckOfTree (cleanDyckToTree p)=p :=
  dyckOfToFuel app head last off bounds p.semilength p (Nat.le_refl _)

theorem dyckToOfValue (app:AppendLaw) (ll:DyckReturnLtLaw) (hh:DyckReturnHitLaw) (bb:DyckReturnBeforeLaw) (uniq:DyckReturnUniq) (shift:DyckShiftLaw) (t:BinaryTree Unit) : cleanDyckToTree (cleanDyckOfTree t)=t := by
  induction t with
  | nil=>change cleanDyckToTree cleanDyckZero=BinaryTree.nil; rw [dyckTreeUnfold,if_pos rfl]
  | node v l r il ir=>
    cases v
    let a:=cleanDyckOfTree l
    let b:=cleanDyckOfTree r
    have nz:cleanDyckNest a≠cleanDyckZero := (dyckNestedCore a).1
    have nz2:cleanDyckAdd (cleanDyckNest a) b≠cleanDyckZero := dyckAddNeZero _ _ nz
    change cleanDyckToTree (cleanDyckAdd (cleanDyckNest a) b)=BinaryTree.node () l r
    rw [dyckTreeUnfold,if_neg nz2,dyckInsideAddValue app ll hh bb uniq _ _ nz,dyckInsideNestValue app uniq shift a,
       dyckOutsideAddValue app ll hh bb uniq _ _ nz,dyckOutsideNestValue app uniq a]
    exact dyckNodeCongr _ _ _ _ il ir

def dyckTreeDecEq : (a b:BinaryTree Unit)→Decidable (a=b)
  | .nil,.nil=>isTrue rfl
  | .nil,.node _ _ _=>isFalse (fun h=>nomatch h)
  | .node _ _ _,.nil=>isFalse (fun h=>nomatch h)
  | .node () l r,.node () l2 r2=>
    match dyckTreeDecEq l l2,dyckTreeDecEq r r2 with
    | isTrue hl,isTrue hr=>isTrue (dyckNodeCongr _ _ _ _ hl hr)
    | isFalse hl,_=>isFalse (fun h=>hl (by cases h; rfl))
    | _,isFalse hr=>isFalse (fun h=>hr (by cases h; rfl))
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
open DyckStep BinaryTree
abbrev DyckTreeRow := Nat×Nat

def dyckRowRead : List DyckTreeRow→Nat→DyckTreeRow
  | [],_ => (0,0)
  | a::_,0=>a
  | _::l,i+1=>dyckRowRead l i

theorem dyckRowLengthApp (l r:List DyckTreeRow) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem dyckRowReadLeft (l r:List DyckTreeRow) (i:Nat) (h:i<l.length) : dyckRowRead (l++r) i=dyckRowRead l i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with | zero=>rfl | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem dyckRowReadShift (l r:List DyckTreeRow) (i:Nat) : dyckRowRead (l++r) (l.length+i)=dyckRowRead r i := by
  induction l with
  | nil=>change dyckRowRead r (0+i)=_; rw [Nat.zero_add]
  | cons a l ih=>change dyckRowRead (a::(l++r)) (l.length+1+i)=_; rw [Nat.succ_add]; exact ih

abbrev dyckRowJoin (a b:DyckTreeRow) : DyckTreeRow := (a.1+b.1+1,a.2+b.2+1)
abbrev DyckRowsValid (l:List DyckTreeRow) := ∀ i:Nat,i<l.length→dyckRowRead l i=(0,0) ∨ ∃ j k:Nat,j<i ∧ k<i ∧ dyckRowRead l i=dyckRowJoin (dyckRowRead l j) (dyckRowRead l k)

theorem dyckRowsValidAppend (l r:List DyckTreeRow) (hl:DyckRowsValid l) (hr:DyckRowsValid r) : DyckRowsValid (l++r) := by
  intro i hi
  by_cases il:i<l.length
  · rw [dyckRowReadLeft l r i il]
    cases hl i il with
    | inl e=>exact Or.inl e
    | inr h=>
      obtain ⟨j,k,hj,hk,e⟩:=h
      refine Or.inr ⟨j,k,hj,hk,?_⟩
      rw [dyckRowReadLeft l r j (Nat.lt_trans hj il),dyckRowReadLeft l r k (Nat.lt_trans hk il)]
      exact e
  · let v:=i-l.length
    have e:l.length+v=i := addSub (Nat.le_of_not_gt il)
    have iv:v<r.length := by
      rw [dyckRowLengthApp,←e] at hi
      exact dyckLeftAddLeCancel l.length (v+1) r.length hi
    rw [←e,dyckRowReadShift]
    cases hr v iv with
    | inl h=>exact Or.inl h
    | inr h=>
      obtain ⟨j,k,hj,hk,eq⟩:=h
      refine Or.inr ⟨l.length+j,l.length+k,Nat.add_lt_add_left hj _,Nat.add_lt_add_left hk _,?_⟩
      rw [dyckRowReadShift,dyckRowReadShift]
      exact eq

theorem dyckRowsValidSnoc (l:List DyckTreeRow) (v:DyckTreeRow) (hl:DyckRowsValid l) (j k:Nat) (hj:j<l.length) (hk:k<l.length) (e:v=dyckRowJoin (dyckRowRead l j) (dyckRowRead l k)) : DyckRowsValid (l++[v]) := by
  intro i hi
  by_cases il:i<l.length
  · rw [dyckRowReadLeft l [v] i il]
    cases hl i il with
    | inl h=>exact Or.inl h
    | inr h=>
      obtain ⟨u,w,hu,hw,he⟩:=h
      refine Or.inr ⟨u,w,hu,hw,?_⟩
      rw [dyckRowReadLeft l [v] u (Nat.lt_trans hu il),dyckRowReadLeft l [v] w (Nat.lt_trans hw il)]
      exact he
  · have he:i=l.length := Nat.le_antisymm (Nat.le_of_lt_succ (Eq.mp (congrArg (Nat.lt i) (dyckRowLengthApp l [v])) hi)) (Nat.le_of_not_gt il)
    rw [he]
    refine Or.inr ⟨j,k,hj,hk,?_⟩
    rw [dyckRowReadLeft l [v] j hj,dyckRowReadLeft l [v] k hk]
    exact (dyckRowReadShift l [v] 0).trans e

abbrev DyckTreeRowsWitness (p:DyckWord) := ∃ l:List DyckTreeRow,∃ n:Nat,l.length=n+1 ∧ DyckRowsValid l ∧ dyckRowRead l n=(p.semilength,(cleanDyckToTree p).numNodes)

theorem dyckRowPairEq (a b c d:Nat) (h:a=b) (g:c=d) : (a,c)=(b,d) := by cases h; cases g; rfl

theorem dyckTreeRowsZero : DyckTreeRowsWitness cleanDyckZero := by
  refine ⟨[(0,0)],0,rfl,?_,?_⟩
  · intro i hi
    cases i with
    | zero=>exact Or.inl rfl
    | succ i=>exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hi))
  · rw [dyckTreeUnfold,if_pos rfl]; rfl

theorem dyckTreeRowsJoin (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (p:DyckWord) (h:p≠cleanDyckZero) (wl:DyckTreeRowsWitness (cleanDyckInside p)) (wr:DyckTreeRowsWitness (cleanDyckOutside p)) : DyckTreeRowsWitness p := by
  obtain ⟨l,n,ln,lv,le⟩:=wl
  obtain ⟨r,m,rm,rv,re⟩:=wr
  let rows:=l++r
  let endRow:DyckTreeRow:=(p.semilength,(cleanDyckToTree p).numNodes)
  have rl:rows.length=l.length+r.length := dyckRowLengthApp l r
  have nn:n<l.length := Eq.mpr (congrArg (Nat.lt n) ln) (Nat.lt_succ_self _)
  have mm:m<r.length := Eq.mpr (congrArg (Nat.lt m) rm) (Nat.lt_succ_self _)
  have nL:n<rows.length := Eq.mpr (congrArg (Nat.lt n) rl) (Nat.lt_of_lt_of_le nn (Nat.le_add_right _ _))
  have mL:l.length+m<rows.length := Eq.mpr (congrArg (Nat.lt (l.length+m)) rl) (Nat.add_lt_add_left mm _)
  have ej:dyckRowRead rows n=( (cleanDyckInside p).semilength,(cleanDyckToTree (cleanDyckInside p)).numNodes) := (dyckRowReadLeft l r n nn).trans le
  have ek:dyckRowRead rows (l.length+m)=((cleanDyckOutside p).semilength,(cleanDyckToTree (cleanDyckOutside p)).numNodes) := (dyckRowReadShift l r m).trans re
  have er:endRow=dyckRowJoin (dyckRowRead rows n) (dyckRowRead rows (l.length+m)) := by
    rw [ej,ek]
    apply dyckRowPairEq
    · exact (dyckPartSemiValue app head last off p h).symm
    · change (cleanDyckToTree p).numNodes=(cleanDyckToTree (cleanDyckInside p)).numNodes+(cleanDyckToTree (cleanDyckOutside p)).numNodes+1
      rw [dyckTreeUnfold p,if_neg h]; rfl
  refine ⟨rows++[endRow],rows.length,dyckRowLengthApp rows [endRow],dyckRowsValidSnoc rows endRow (dyckRowsValidAppend l r lv rv) n (l.length+m) nL mL er,?_⟩
  exact dyckRowReadShift rows [endRow] 0

theorem dyckTreeRowsFuel (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (n:Nat) (p:DyckWord) (hp:p.semilength≤n) : DyckTreeRowsWitness p := by
  induction n generalizing p with
  | zero=>
    by_cases h:p=cleanDyckZero
    · cases h; exact dyckTreeRowsZero
    · exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (dyckPartBoundValues app head last off bounds p h).1 hp))
  | succ n ih=>
    by_cases h:p=cleanDyckZero
    · cases h; exact dyckTreeRowsZero
    · have bd:=dyckPartBoundValues app head last off bounds p h
      exact dyckTreeRowsJoin app head last off p h (ih (cleanDyckInside p) (Nat.le_of_succ_le_succ (Nat.le_trans bd.1 hp))) (ih (cleanDyckOutside p) (Nat.le_of_succ_le_succ (Nat.le_trans bd.2 hp)))

abbrev DyckMeasureBranch (a b c d i u v:Nat) : Prop := NEx fun j=>NEx fun k=>NEx fun x1=>NEx fun x2=>NEx fun y1=>NEx fun y2=>
    NPair (NLt j i) (NPair (NLt k i) (NPair (Cell a b j x1) (NPair (Cell c d j x2) (NPair (Cell a b k y1) (NPair (Cell c d k y2) (NPair (u=x1+y1+1) (v=x2+y2+1)))))))
abbrev DyckMeasureValid (a b c d L:Nat) := ∀ i u v,NLe i L→Cell a b i u→Cell c d i v→(NPair (u=0) (v=0)→False)→DyckMeasureBranch a b c d i u v
abbrev DyckMeasureLaw := ∀ a b c d L u v,DyckMeasureValid a b c d L→Cell a b L u→Cell c d L v→u=v

theorem dyckNPairIntro {P Q:Prop} (p:P) (q:Q) : NPair P Q := fun no=>no p q

theorem dyckNExIntro {P:Nat→Prop} (i:Nat) (h:P i) : NEx P := fun no=>no i h

theorem dyckNumNodesValue (app:AppendLaw) (head:DyckHeadLaw) (last:DyckLastLaw) (off:DyckOffsetLaw) (bounds:DyckPartBoundLaw) (law:DyckMeasureLaw) (p:DyckWord) : (cleanDyckToTree p).numNodes=p.semilength := by
  obtain ⟨l,n,ln,lv,le⟩:=dyckTreeRowsFuel app head last off bounds p.semilength p (Nat.le_refl _)
  let A:=fun i=>(dyckRowRead l i).1
  let B:=fun i=>(dyckRowRead l i).2
  apply Decidable.byContradiction; intro bad
  apply tableExists app A l.length
  intro a na; apply na; intro b atab
  apply tableExists app B l.length
  intro c nc; apply nc; intro d btab
  have nl:NLt n l.length := (nLtIff _ _).mpr (Eq.mpr (congrArg (Nat.lt n) ln) (Nat.lt_succ_self _))
  have xa:Cell a b n p.semilength := Eq.mp (congrArg (Cell a b n) (congrArg Prod.fst le)) (atab n nl)
  have xb:Cell c d n (cleanDyckToTree p).numNodes := Eq.mp (congrArg (Cell c d n) (congrArg Prod.snd le)) (btab n nl)
  have valid:DyckMeasureValid a b c d n := by
    intro i u v hi hu hv notZero
    have il:i<l.length := Eq.mpr (congrArg (Nat.lt i) ln) (Nat.lt_succ_of_le ((nLeIff _ _).mp hi))
    have ilp:NLt i l.length := (nLtIff _ _).mpr il
    have eu:=cellUnique hu (atab i ilp)
    have ev:=cellUnique hv (btab i ilp)
    cases lv i il with
    | inl e=>exact False.elim (notZero (dyckNPairIntro (eu.trans (congrArg Prod.fst e)) (ev.trans (congrArg Prod.snd e))))
    | inr h=>
      obtain ⟨j,k,hj,hk,e⟩:=h
      have jlp:NLt j l.length := (nLtIff _ _).mpr (Nat.lt_trans hj il)
      have klp:NLt k l.length := (nLtIff _ _).mpr (Nat.lt_trans hk il)
      refine dyckNExIntro j ?_
      refine dyckNExIntro k ?_
      refine dyckNExIntro (A j) ?_
      refine dyckNExIntro (B j) ?_
      refine dyckNExIntro (A k) ?_
      refine dyckNExIntro (B k) ?_
      refine dyckNPairIntro ((nLtIff _ _).mpr hj) ?_
      refine dyckNPairIntro ((nLtIff _ _).mpr hk) ?_
      refine dyckNPairIntro (atab j jlp) ?_
      refine dyckNPairIntro (btab j jlp) ?_
      refine dyckNPairIntro (atab k klp) ?_
      refine dyckNPairIntro (btab k klp) ?_
      exact dyckNPairIntro (eu.trans (congrArg Prod.fst e)) (ev.trans (congrArg Prod.snd e))
  exact bad (law a b c d n _ _ valid xa xb).symm
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem scopeExact_of_to : ∀ p:DyckWord,Peanlib.ScopeListSum.cleanDyckOfTree (Peanlib.ScopeListSum.cleanDyckToTree p)=p := by
  intro p
  let : Decidable (cleanDyckOfTree (cleanDyckToTree p)=p) := dyckEqDec _ _
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro len rest
  apply rest
  intro eqc rest
  apply rest
  intro head rest
  apply rest
  intro last rest
  apply rest
  intro bit rest
  apply rest
  intro off rest
  apply rest
  intro bounds rest
  apply rest
  intro retzero rest
  apply rest
  intro retpos rest
  apply rest
  intro ll rest
  apply rest
  intro hh rest
  apply rest
  intro bb rest
  apply rest
  intro uniq rest
  apply rest
  intro shift measure
  exact bad (dyckOfToValue app head last off bounds p)

theorem scopeExact_to_of : ∀ t:BinaryTree Unit,Peanlib.ScopeListSum.cleanDyckToTree (Peanlib.ScopeListSum.cleanDyckOfTree t)=t := by
  intro t
  let : Decidable (cleanDyckToTree (cleanDyckOfTree t)=t) := dyckTreeDecEq _ _
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro len rest
  apply rest
  intro eqc rest
  apply rest
  intro head rest
  apply rest
  intro last rest
  apply rest
  intro bit rest
  apply rest
  intro off rest
  apply rest
  intro bounds rest
  apply rest
  intro retzero rest
  apply rest
  intro retpos rest
  apply rest
  intro ll rest
  apply rest
  intro hh rest
  apply rest
  intro bb rest
  apply rest
  intro uniq rest
  apply rest
  intro shift measure
  exact bad (dyckToOfValue app ll hh bb uniq shift t)

theorem scopeExact_num_nodes : ∀ p:DyckWord,(Peanlib.ScopeListSum.cleanDyckToTree p).numNodes=p.semilength := by
  intro p
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app rest
  apply rest
  intro len rest
  apply rest
  intro eqc rest
  apply rest
  intro head rest
  apply rest
  intro last rest
  apply rest
  intro bit rest
  apply rest
  intro off rest
  apply rest
  intro bounds rest
  apply rest
  intro retzero rest
  apply rest
  intro retpos rest
  apply rest
  intro ll rest
  apply rest
  intro hh rest
  apply rest
  intro bb rest
  apply rest
  intro uniq rest
  apply rest
  intro shift measure
  exact bad (dyckNumNodesValue app head last off bounds measure p)

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_of_to
#print axioms Peanlib.ScopeListSum.scopeExact_to_of
#print axioms Peanlib.ScopeListSum.scopeExact_num_nodes
