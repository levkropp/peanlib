import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Data.List.Basic
import LLNativePriorLinked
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

def llStepNat (q x:Nat) : Nat := (Nat.pow x 2+(q-2))%q

def cleanLLNat (q:Nat) : Nat→Nat
  | 0=>4%q
  | n+1=>llStepNat q (cleanLLNat q n)

def cleanLLAux (z q:Nat) : Nat→Nat
  | 0=>z
  | n+1=>llStepNat q (cleanLLAux z q n)

def cleanLLGo (q:Nat) : Nat→Nat→Nat
  | 0,z=>z
  | n+1,z=>cleanLLGo q n (llStepNat q z)

def cleanLLTail (q n:Nat) : Nat := cleanLLGo q n (4%q)

theorem llGoStep (q n z:Nat) : cleanLLGo q (n+1) z=llStepNat q (cleanLLGo q n z) := by
  induction n generalizing z with
  | zero=>rfl
  | succ n ih=>exact ih (llStepNat q z)

theorem llSquare (x:Nat) : Nat.pow x 2=x*x := congrArg (fun z=>z*x) (Nat.one_mul x)

theorem llStepSquare (q x:Nat) : llStepNat q x=(x*x+(q-2))%q := by unfold llStepNat; rw [llSquare]

abbrev LLStepPA (a b N q d:Nat) := ∀ i x,NLt i N→Cell a b i x→NEx fun y=>NPair (RGraphPA (x*x+d) q y) (Cell a b (i+1) y)
abbrev LLTraceUnique := ∀ a b c d N q sft v u w,Cell a b 0 v→Cell c d 0 v→LLStepPA a b N q sft→LLStepPA c d N q sft→Cell a b N u→Cell c d N w→u=w

theorem llTraceWitness (app:AppendLaw) (q:Nat) (f:Nat→Nat) (h:∀ i,f (i+1)=llStepNat q (f i)) (N:Nat) (no:∀ a b,Cell a b 0 (f 0)→LLStepPA a b N q (q-2)→Cell a b N (f N)→False) : False := by
  apply tableExists app f (N+1)
  intro a na; apply na; intro b tb
  have a0:=tb 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have aN:=tb N ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have step:LLStepPA a b N q (q-2) := by
    intro i x hi hx
    have ilt: i<N := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tb i ((nLtIff _ _).mpr (Nat.lt_trans ilt (Nat.lt_succ_self _))))
    intro reject
    apply reject (f (i+1))
    intro deny
    have er:f (i+1)=(x*x+(q-2))%q := (h i).trans ((llStepSquare q (f i)).trans (congrArg (fun x=>(x*x+(q-2))%q) ex.symm))
    exact deny (Eq.mpr (congrArg (RGraphPA (x*x+(q-2)) q) er) (remGraphPA _ _)) (tb (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ ilt)))
  exact no a b a0 step aN

theorem llTraceEqValue (app:AppendLaw) (law:LLTraceUnique) (q N:Nat) (f g:Nat→Nat) (base:f 0=g 0) (hf:∀ i,f (i+1)=llStepNat q (f i)) (hg:∀ i,g (i+1)=llStepNat q (g i)) : f N=g N := by
  apply Decidable.byContradiction; intro bad
  apply llTraceWitness app q f hf N
  intro a b a0 s1 aN
  apply llTraceWitness app q g hg N
  intro c d c0 s2 cN
  exact bad (law a b c d N q (q-2) (f 0) (f N) (g N) a0 (Eq.mpr (congrArg (Cell c d 0) base) c0) s1 s2 aN cN)

theorem llAuxEqValue (app:AppendLaw) (law:LLTraceUnique) (q n:Nat) : cleanLLAux (4%q) q n=cleanLLNat q n := llTraceEqValue app law q n (cleanLLAux (4%q) q) (cleanLLNat q) rfl (fun _=>rfl) (fun _=>rfl)

theorem llTailEqValue (app:AppendLaw) (law:LLTraceUnique) (q n:Nat) : cleanLLTail q n=cleanLLNat q n := llTraceEqValue app law q n (cleanLLTail q) (cleanLLNat q) rfl (fun k=>llGoStep q k (4%q)) (fun _=>rfl)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem llSubNonNeg (a b:Nat) : Int.NonNeg (Int.subNatNat b a) ↔ a≤b := by
  constructor
  · intro h
    by_cases hb:a≤b
    · exact hb
    · have lt:b<a := Nat.lt_of_not_ge hb
      obtain ⟨k,e⟩:=Nat.le.dest lt
      have e2:b+(k+1)=a := by rw [Nat.add_succ,←Nat.succ_add]; exact e
      have he:a-b=k+1 := (readSub e2).symm
      unfold Int.subNatNat at h
      rw [he] at h
      cases h
  · intro h
    unfold Int.subNatNat
    rw [subZero h]
    exact Int.NonNeg.mk _

theorem llIntLeNat (a b:Nat) : (Int.ofNat a≤Int.ofNat b) ↔ a≤b := by
  cases a with
  | zero=>exact ⟨fun _=>Nat.zero_le _,fun _=>Int.NonNeg.mk _⟩
  | succ a=>exact llSubNonNeg (a+1) b

theorem llIntLtNat (a b:Nat) : (Int.ofNat a<Int.ofNat b) ↔ a<b := llIntLeNat (a+1) b


abbrev llQ (p:Nat) := Nat.pow 2 p-1
def llIntModulus (p:Nat) : Int := Int.sub (Int.pow 2 p) 1

def cleanLLSigned (p:Nat) : Nat→Int
  | 0=>Int.emod 4 (llIntModulus p)
  | i+1=>Int.emod (Int.sub (Int.pow (cleanLLSigned p i) 2) 2) (llIntModulus p)

theorem llQAddOne (p:Nat) : llQ p+1=Nat.pow 2 p := (Nat.add_comm _ _).trans (addSub (Nat.succ_le_of_lt (Nat.pow_pos (Nat.zero_lt_succ 1))))

theorem llIntModulusEq (p:Nat) : llIntModulus p=Int.ofNat (llQ p) := by
  change Int.subNatNat (Nat.pow 2 p) 1=_
  unfold Int.subNatNat
  have h:1≤Nat.pow 2 p := Nat.succ_le_of_lt (Nat.pow_pos (Nat.zero_lt_succ 1))
  rw [subZero h]

abbrev LLPowerStep (a b n:Nat) := ∀ i x,NLt i n→Cell a b i x→Cell a b (i+1) (x*2)
abbrev LLPower (n z:Nat) := NEx fun a=>NEx fun b=>NPair (Cell a b 0 1) (NPair (LLPowerStep a b n) (Cell a b n z))
abbrev LLModulusPos := ∀ p q,LLPower p (q+1)→NLt 0 p→NLt 0 q
abbrev LLModulusGe2 := ∀ p q,LLPower p (q+1)→NLe 2 p→NLe 2 q
abbrev LLRemBound := ∀ n q r,RGraphPA n q r→NLt 0 q→NLt r q
abbrev LLSub (x y z:Nat) := NPair (NLe y x→y+z=x) (NLe x y→z=0)
abbrev LLNegBound := ∀ n q r t,RGraphPA n q r→NLt 0 q→LLSub q (r+1) t→NLt t q
abbrev LLSmallRem := ∀ n q r,RGraphPA n q r → NLt n q → r = n
abbrev LLModShift := ∀ x q t d y z,NLe 2 q→NLe 2 (x*x)→LLSub (x*x) 2 t→LLSub q 2 d→RGraphPA t q y→RGraphPA (x*x+d) q z→y=z

theorem llSubWitness (x y:Nat) : LLSub x y (x-y) := fun no=>no (fun h=>addSub ((nLeIff _ _).mp h)) (fun h=>subZero ((nLeIff _ _).mp h))

theorem llPowerWitness (app:AppendLaw) (p:Nat) : LLPower p (llQ p+1) := by
  intro bad
  apply tableExists app (Nat.pow 2) (p+1)
  intro a na; apply na; intro b tb
  have a0:Cell a b 0 1 := tb 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have ap:Cell a b p (llQ p+1) := Eq.mpr (congrArg (Cell a b p) (llQAddOne p)) (tb p ((nLtIff _ _).mpr (Nat.lt_succ_self _)))
  have step:LLPowerStep a b p := by
    intro i x hi hx
    have ilt:i<p := (nLtIff _ _).mp hi
    have e:=cellUnique hx (tb i ((nLtIff _ _).mpr (Nat.lt_trans ilt (Nat.lt_succ_self _))))
    exact Eq.mpr (congrArg (fun t=>Cell a b (i+1) (t*2)) e) (tb (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ ilt)))
  exact bad a (fun bad=>bad b (fun no=>no a0 (fun no=>no step ap)))

theorem llQPosValue (app:AppendLaw) (law:LLModulusPos) (p:Nat) (hp:p≠0) : 0<llQ p :=
  (nLtIff _ _).mp (law p (llQ p) (llPowerWitness app p) ((nLtIff _ _).mpr (Nat.pos_of_ne_zero hp)))

theorem llQGe2Value (app:AppendLaw) (law:LLModulusGe2) (p:Nat) (hp:2≤p) : 2≤llQ p :=
  (nLeIff _ _).mp (law p (llQ p) (llPowerWitness app p) ((nLeIff _ _).mpr hp))

theorem llIntPosValue (app:AppendLaw) (law:LLModulusPos) (p:Nat) (hp:p≠0) : 0<llIntModulus p := by
  rw [llIntModulusEq]
  exact (llIntLtNat 0 _).mpr (llQPosValue app law p hp)

theorem llIntNeZeroValue (app:AppendLaw) (law:LLModulusPos) (p:Nat) (hp:p≠0) : llIntModulus p≠0 := by
  intro e
  have h:=llQPosValue app law p hp
  rw [llIntModulusEq] at e
  exact Nat.ne_of_gt h (Int.ofNat.inj e)

theorem llSubIntNat (a b:Nat) (h:b≤a) : Int.subNatNat a b=Int.ofNat (a-b) := by
  unfold Int.subNatNat
  rw [subZero h]

theorem llEmodNonneg (bound:LLRemBound) (negBound:LLNegBound) (q:Nat) (hq:0<q) (z:Int) : ∃ r:Nat,Int.emod z (Int.ofNat q)=Int.ofNat r ∧ r<q := by
  cases z with
  | ofNat a=>exact ⟨a%q,rfl,(nLtIff _ _).mp (bound a q _ (remGraphPA a q) ((nLtIff _ _).mpr hq))⟩
  | negSucc a=>
    let r:=a%q
    have rl := (nLtIff _ _).mp (bound a q r (remGraphPA a q) ((nLtIff _ _).mpr hq))
    exact ⟨q-(r+1),llSubIntNat q (r+1) rl,(nLtIff _ _).mp (negBound a q r _ (remGraphPA a q) ((nLtIff _ _).mpr hq) (llSubWitness q (r+1)))⟩

theorem llSignedRep (app:AppendLaw) (pos:LLModulusPos) (bound:LLRemBound) (negBound:LLNegBound) (p i:Nat) (hp:p≠0) : ∃ r:Nat,cleanLLSigned p i=Int.ofNat r ∧ r<llQ p := by
  have qpos:=llQPosValue app pos p hp
  cases i with
  | zero=>
    change ∃ r:Nat,Int.emod 4 (llIntModulus p)=Int.ofNat r ∧ r<llQ p
    rw [llIntModulusEq]
    exact llEmodNonneg bound negBound _ qpos 4
  | succ i=>
    change ∃ r:Nat,Int.emod (Int.sub (Int.pow (cleanLLSigned p i) 2) 2) (llIntModulus p)=Int.ofNat r ∧ r<llQ p
    rw [llIntModulusEq]
    exact llEmodNonneg bound negBound _ qpos (Int.sub (Int.pow (cleanLLSigned p i) 2) 2)

theorem llSignedNonnegValue (app:AppendLaw) (pos:LLModulusPos) (bound:LLRemBound) (negBound:LLNegBound) (p i:Nat) (hp:p≠0) : 0≤cleanLLSigned p i := by
  obtain ⟨r,e,hr⟩:=llSignedRep app pos bound negBound p i hp
  rw [e]
  exact (llIntLeNat 0 r).mpr (Nat.zero_le _)

theorem llSignedLtValue (app:AppendLaw) (pos:LLModulusPos) (bound:LLRemBound) (negBound:LLNegBound) (p i:Nat) (hp:p≠0) : cleanLLSigned p i<llIntModulus p := by
  obtain ⟨r,e,hr⟩:=llSignedRep app pos bound negBound p i hp
  rw [e,llIntModulusEq]
  exact (llIntLtNat r _).mpr hr

theorem llIntRemZero (z:Int) : Int.emod z 0=z := by
  cases z with
  | ofNat a=>change Int.ofNat (a%0)=_; rw [remZero]
  | negSucc a=>change Int.subNatNat 0 (a%0+1)=_; rw [remZero]; rfl

theorem llSmallRemValue (small:LLSmallRem) (a q:Nat) (h:a<q) : a%q=a := small a q _ (remGraphPA a q) ((nLtIff _ _).mpr h)

theorem llSignedModValue (app:AppendLaw) (pos:LLModulusPos) (bound:LLRemBound) (negBound:LLNegBound) (small:LLSmallRem) (p i:Nat) : Int.emod (cleanLLSigned p i) (llIntModulus p)=cleanLLSigned p i := by
  by_cases hp:p=0
  · cases hp; exact llIntRemZero _
  · obtain ⟨r,e,hr⟩:=llSignedRep app pos bound negBound p i hp
    rw [e,llIntModulusEq]
    exact congrArg Int.ofNat (llSmallRemValue small r _ hr)

theorem llSquareNatGe2 (x:Nat) (h:2≤x) : 2≤x*x := Nat.le_trans (Nat.le_add_right 2 2) (Nat.mul_le_mul h h)

theorem llIntStepNat (_bound:LLRemBound) (negBound:LLNegBound) (small:LLSmallRem) (shift:LLModShift) (q x:Nat) (hq:2≤q) :
    Int.emod (Int.sub (Int.pow (Int.ofNat x) 2) 2) (Int.ofNat q)=Int.ofNat (llStepNat q x) := by
  have qpos:0<q := Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hq
  rw [llStepSquare]
  cases x with
  | zero=>
    have h1:1<q := hq
    have e1:=llSmallRemValue small 1 q h1
    have bnd: q-2<q := (nLtIff _ _).mp (negBound 1 q 1 _ (Eq.mp (congrArg (RGraphPA 1 q) e1) (remGraphPA 1 q)) ((nLtIff _ _).mpr qpos) (llSubWitness q 2))
    rw [Nat.zero_mul,Nat.zero_add]
    change Int.subNatNat q (1%q+1)=Int.ofNat ((q-2)%q)
    rw [e1,llSubIntNat _ _ hq,llSmallRemValue small _ _ bnd]
  | succ x=>
    cases x with
    | zero=>
      have e0:=llSmallRemValue small 0 q qpos
      have bnd:q-1<q := (nLtIff _ _).mp (negBound 0 q 0 _ (Eq.mp (congrArg (RGraphPA 0 q) e0) (remGraphPA 0 q)) ((nLtIff _ _).mpr qpos) (llSubWitness q 1))
      have e:1+(q-2)=q-1 := readSub (by rw [←Nat.add_assoc]; exact addSub hq)
      change Int.subNatNat q (0%q+1)=Int.ofNat ((1+(q-2))%q)
      rw [e0,llSubIntNat _ _ (Nat.le_trans (Nat.le_add_right 1 1) hq),e,llSmallRemValue small _ _ bnd]
    | succ x=>
      let z:=x+2
      have nz:2≤z*z := llSquareNatGe2 z (Nat.le_add_left 2 x)
      change Int.emod (Int.subNatNat (Nat.pow z 2) 2) (Int.ofNat q)=Int.ofNat ((z*z+(q-2))%q)
      rw [llSquare,llSubIntNat _ _ nz]
      exact congrArg Int.ofNat (shift z q (z*z-2) (q-2) _ _ ((nLeIff _ _).mpr hq) ((nLeIff _ _).mpr nz) (llSubWitness (z*z) 2) (llSubWitness q 2) (remGraphPA (z*z-2) q) (remGraphPA (z*z+(q-2)) q))

theorem llSignedNatEqValue (app:AppendLaw) (uniq:LLTraceUnique) (pos:LLModulusPos) (ge2:LLModulusGe2) (bound:LLRemBound) (negBound:LLNegBound) (small:LLSmallRem) (shift:LLModShift) (p n:Nat) (hp:2≤p) : Int.ofNat (cleanLLNat (llQ p) n)=cleanLLSigned p n := by
  let f:=fun i=>Int.toNat (cleanLLSigned p i)
  have pnz:p≠0 := fun e=>Nat.not_succ_le_zero _ (e ▸ hp)
  have repr:∀ i,cleanLLSigned p i=Int.ofNat (f i) := by
    intro i
    obtain ⟨r,e,hr⟩:=llSignedRep app pos bound negBound p i pnz
    exact e.trans (congrArg Int.ofNat (congrArg Int.toNat e).symm)
  have step:∀ i,f (i+1)=llStepNat (llQ p) (f i) := by
    intro i
    change Int.toNat (Int.emod (Int.sub (Int.pow (cleanLLSigned p i) 2) 2) (llIntModulus p))=_
    rw [repr i,llIntModulusEq,llIntStepNat bound negBound small shift _ _ (llQGe2Value app ge2 p hp)]
    rfl
  have base:cleanLLNat (llQ p) 0=f 0 := by
    change 4%llQ p=Int.toNat (Int.emod 4 (llIntModulus p))
    rw [llIntModulusEq]; rfl
  exact (congrArg Int.ofNat (llTraceEqValue app uniq (llQ p) n (cleanLLNat (llQ p)) f base (fun _=>rfl) step)).trans (repr n).symm
def llNonNegDec (x:Int) : Decidable (Int.NonNeg x) := match x with
  | .ofNat n=>isTrue (.mk n)
  | .negSucc _n=>isFalse (fun h=>nomatch h)

def llIntLeDec (a b:Int) : Decidable (a≤b) := llNonNegDec (b-a)
def llIntLtDec (a b:Int) : Decidable (a<b) := llIntLeDec (a+1) b
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

def llZCast (n:Nat) : Nat→ZMod n := Nat.casesOn n Int.ofNat (fun m a=>⟨a%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def llZZero (n:Nat) : ZMod n := Nat.casesOn n (Int.ofNat 0) (fun m=>⟨0,Nat.succ_pos m⟩)
def llZOne (n:Nat) : ZMod n := Nat.casesOn n (Int.ofNat 1) (fun m=>⟨1%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def llZMul (n:Nat) : ZMod n→ZMod n→ZMod n := Nat.casesOn n Int.mul (fun m a b=>⟨(a.val*b.val)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def llZSub (n:Nat) : ZMod n→ZMod n→ZMod n := Nat.casesOn n Int.sub (fun m a b=>⟨((m.succ-b.val)+a.val)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def llZPow (n:Nat) : Nat→ZMod n→ZMod n := Nat.casesOn n (fun k a=>Int.pow a k) (fun m=> @npowRec (Fin m.succ) ⟨llZOne m.succ⟩ ⟨llZMul m.succ⟩)
def llZInt (n:Nat) : Int→ZMod n := Nat.casesOn n id (fun m a=> if 0≤a then ⟨a.natAbs%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩ else ⟨(m.succ-a.natAbs%m.succ)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)

def cleanLLZModQ (q:Nat) : Nat→ZMod q
  | 0=>llZCast q 4
  | i+1=>llZSub q (llZPow q 2 (cleanLLZModQ q i)) (llZCast q 2)

def cleanLLZMod (p:Nat) := cleanLLZModQ (llQ p)

def cleanLLPlain : Nat→Int
  | 0=>4
  | i+1=>Int.sub (Int.pow (cleanLLPlain i) 2) 2

def llPlainNat : Nat→Nat
  | 0=>4
  | i+1=>Nat.pow (llPlainNat i) 2-2

abbrev LLAddReduce := ∀ x r d q u v,RGraphPA x q r→RGraphPA (x+d) q u→RGraphPA (r+d) q v→u=v
abbrev LLSquareReduce := ∀ x r d q u v,RGraphPA x q r→RGraphPA (x*x+d) q u→RGraphPA (r*r+d) q v→u=v
abbrev LLPlainStep (a b N:Nat) := ∀ i x,NLt i N→Cell a b i x→NEx fun y=>NPair (LLSub (x*x) 2 y) (NPair (NLe 2 (x*x)) (Cell a b (i+1) y))
abbrev LLPlainModTrace := ∀ a b c d N q sft initial u v,NLe 2 q→LLSub q 2 sft→RGraphPA 4 q initial→Cell a b 0 4→Cell c d 0 initial→LLPlainStep a b N→LLStepPA c d N q sft→Cell a b N u→Cell c d N v→RGraphPA u q v
abbrev LLModulusGe3 := ∀ p q,LLPower p (q+1)→NLe 2 p→NLe 3 q
abbrev LLRemUnique := ∀ x q a b,RGraphPA x q a→RGraphPA x q b→a=b

theorem llZIntOfNat (q x:Nat) : llZInt q (Int.ofNat x)=llZCast q x := by
  cases q with
  | zero=>rfl
  | succ q=>
    change (if 0≤Int.ofNat x then (⟨x%q.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin q.succ) else ⟨(q.succ-x%q.succ)%q.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)=⟨x%q.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩
    exact if_pos (show (0:Int)≤Int.ofNat x from (llIntLeNat 0 x).mpr (Nat.zero_le _))

theorem llFinExt {n:Nat} (a b:Fin n) (h:a.val=b.val) : a=b := by cases a; cases b; cases h; rfl

def llZDecEq (q:Nat) : (a b:ZMod q)→Decidable (a=b) := by
  cases q with
  | zero=>exact fun a b=>inferInstance
  | succ q=>
    intro a b
    match Nat.decEq a.val b.val with
    | isTrue h=>exact isTrue (llFinExt a b h)
    | isFalse h=>exact isFalse (fun e=>h (congrArg Fin.val e))

theorem llZValPowTwo (small:LLSmallRem) (m:Nat) (h:3≤m+1) (a:ZMod (m+1)) : (llZPow (m+1) 2 a).val=(a.val*a.val)%(m+1) := by
  change (((1%(m+1)*a.val)%(m+1))*a.val)%(m+1)=_
  have h1:1<m+1 := Nat.lt_of_lt_of_le (by decide:1<3) h
  rw [llSmallRemValue small 1 _ h1,Nat.one_mul,llSmallRemValue small a.val _ a.isLt]

theorem llZValStep (small:LLSmallRem) (red:LLAddReduce) (m:Nat) (h:3≤m+1) (a:ZMod (m+1)) :
    (llZSub (m+1) (llZPow (m+1) 2 a) (llZCast (m+1) 2)).val=llStepNat (m+1) a.val := by
  have h2:2<m+1 := h
  have t2:=llSmallRemValue small 2 _ h2
  have pw:=llZValPowTwo small m h a
  rw [llStepSquare]
  change ((m+1-2%(m+1))+(llZPow (m+1) 2 a).val)%(m+1)=_
  rw [t2,pw,Nat.add_comm (m+1-2)]
  exact (red (a.val*a.val) ((a.val*a.val)%(m+1)) (m+1-2) (m+1) _ _ (remGraphPA _ _) (remGraphPA _ _) (remGraphPA _ _)).symm

theorem llZModValValue (app:AppendLaw) (uniq:LLTraceUnique) (small:LLSmallRem) (red:LLAddReduce) (m i:Nat) (h:3≤m+1) :
    (cleanLLZModQ (m+1) i).val=cleanLLNat (m+1) i :=
  llTraceEqValue app uniq (m+1) i (fun k=>(cleanLLZModQ (m+1) k).val) (cleanLLNat (m+1)) rfl (fun k=>llZValStep small red m h (cleanLLZModQ (m+1) k)) (fun _=>rfl)

theorem llNatBound (m i:Nat) (hm:0<m) : cleanLLNat m i<m := by
  cases i with | zero=>exact Nat.mod_lt _ hm | succ i=>exact Nat.mod_lt _ hm

theorem llZModNatValue (app:AppendLaw) (uniq:LLTraceUnique) (small:LLSmallRem) (red:LLAddReduce) (q i:Nat) (h:3≤q) : cleanLLZModQ q i=llZCast q (cleanLLNat q i) := by
  cases q with
  | zero=>exact False.elim (Nat.not_succ_le_zero _ h)
  | succ m=>
    apply llFinExt
    change (cleanLLZModQ (m+1) i).val=cleanLLNat (m+1) i%(m+1)
    exact (llZModValValue app uniq small red m i h).trans ((llSmallRemValue small _ _ (llNatBound (m+1) i (Nat.zero_lt_succ _))).symm)

theorem llAddLeCancel (a b c:Nat) (h:a+b≤a+c) : b≤c := by
  induction a with
  | zero=>rw [Nat.zero_add,Nat.zero_add] at h; exact h
  | succ a ih=>rw [Nat.succ_add,Nat.succ_add] at h; exact ih (Nat.le_of_succ_le_succ h)

theorem llPlainGe4 (n:Nat) : 4≤llPlainNat n := by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>
    change 4≤Nat.pow (llPlainNat n) 2-2
    rw [llSquare]
    have h:6≤llPlainNat n*llPlainNat n := Nat.le_trans (by decide:6≤4*4) (Nat.mul_le_mul ih ih)
    have h2:2≤llPlainNat n*llPlainNat n := Nat.le_trans (by decide:2≤6) h
    exact llAddLeCancel 2 4 _ (Eq.mpr (congrArg (Nat.le 6) (addSub h2)) h)

theorem llPlainIntEq (i:Nat) : cleanLLPlain i=Int.ofNat (llPlainNat i) := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    change Int.sub (Int.pow (cleanLLPlain i) 2) 2=Int.ofNat (Nat.pow (llPlainNat i) 2-2)
    rw [ih]
    change Int.subNatNat (Nat.pow (llPlainNat i) 2) 2=_
    rw [llSquare]
    exact llSubIntNat _ _ (llSquareNatGe2 _ (Nat.le_trans (by decide:2≤4) (llPlainGe4 i)))

theorem llPlainTraceWitness (app:AppendLaw) (N:Nat) (no:∀ a b,Cell a b 0 4→LLPlainStep a b N→Cell a b N (llPlainNat N)→False) : False := by
  apply tableExists app llPlainNat (N+1)
  intro a na; apply na; intro b tb
  have first:Cell a b 0 4 := tb 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have final:=tb N ((nLtIff _ _).mpr (Nat.lt_succ_self _))
  have st:LLPlainStep a b N := by
    intro i x hi hx
    have ilt:i<N := (nLtIff _ _).mp hi
    have e:=cellUnique hx (tb i ((nLtIff _ _).mpr (Nat.lt_trans ilt (Nat.lt_succ_self _))))
    have ff:llPlainNat (i+1)=x*x-2 := by change Nat.pow (llPlainNat i) 2-2=_; rw [llSquare,←e]
    have hh:2≤x*x := llSquareNatGe2 x (Nat.le_trans (by decide:2≤4) (e ▸ llPlainGe4 i))
    intro reject; apply reject (llPlainNat (i+1)); intro go
    exact go (Eq.mpr (congrArg (LLSub (x*x) 2) ff) (llSubWitness _ _)) (fun no=>no ((nLeIff _ _).mpr hh) (tb (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ ilt))))
  exact no a b first st final

theorem llPlainModValue (app:AppendLaw) (trace:LLPlainModTrace) (rem:LLRemUnique) (q n:Nat) (hq:2≤q) : llPlainNat n%q=cleanLLNat q n := by
  apply Decidable.byContradiction; intro bad
  apply llPlainTraceWitness app n
  intro a b a0 sa aN
  apply llTraceWitness app q (cleanLLNat q) (fun _=>rfl) n
  intro c d c0 sc cN
  have e:=trace a b c d n q (q-2) (4%q) (llPlainNat n) (cleanLLNat q n) ((nLeIff _ _).mpr hq) (llSubWitness q 2) (remGraphPA 4 q) a0 c0 sa sc aN cN
  exact bad (rem (llPlainNat n) q _ _ (remGraphPA _ _) e)

theorem llQGe3Value (app:AppendLaw) (law:LLModulusGe3) (p:Nat) (hp:2≤p) : 3≤llQ p := (nLeIff _ _).mp (law p (llQ p) (llPowerWitness app p) ((nLeIff _ _).mpr hp))

theorem llZModEqPlainValue (app:AppendLaw) (uniq:LLTraceUnique) (small:LLSmallRem) (red:LLAddReduce) (trace:LLPlainModTrace) (rem:LLRemUnique) (ge3:LLModulusGe3) (p i:Nat) (hp:2≤p) :
    cleanLLZMod p i=llZInt (llQ p) (cleanLLPlain i) := by
  have qh:=llQGe3Value app ge3 p hp
  have q2:2≤llQ p := Nat.le_trans (by decide:2≤3) qh
  have eq:=llPlainModValue app trace rem (llQ p) i q2
  rw [llPlainIntEq,llZIntOfNat]
  calc
    cleanLLZMod p i=llZCast (llQ p) (cleanLLNat (llQ p) i) := llZModNatValue app uniq small red _ i qh
    _=llZCast (llQ p) (llPlainNat i) := by
      cases E:llQ p with
      | zero=>exact False.elim (Nat.not_succ_le_zero _ (E ▸ qh))
      | succ m=>
        apply llFinExt
        change cleanLLNat (m+1) i%(m+1)=llPlainNat i%(m+1)
        rw [E] at eq
        rw [←eq]
        exact llSmallRemValue small _ _ (Nat.mod_lt _ (Nat.zero_lt_succ _))

theorem llZModEqSignedValue (app:AppendLaw) (uniq:LLTraceUnique) (pos:LLModulusPos) (ge2:LLModulusGe2) (bound:LLRemBound) (negBound:LLNegBound) (small:LLSmallRem) (shift:LLModShift) (red:LLAddReduce) (ge3:LLModulusGe3) (p i:Nat) :
    cleanLLZMod p i=llZInt (llQ p) (cleanLLSigned p i) := by
  cases p with
  | zero=>
    change cleanLLZModQ 0 i=cleanLLSigned 0 i
    induction i with
    | zero=>rfl
    | succ i ih=>
      change Int.sub (Int.pow (cleanLLZModQ 0 i) 2) 2=Int.emod (Int.sub (Int.pow (cleanLLSigned 0 i) 2) 2) 0
      rw [ih,llIntRemZero]
  | succ p=>
    cases p with
    | zero=>
      change cleanLLZModQ 1 i=llZInt 1 (cleanLLSigned 1 i)
      apply llFinExt
      exact Nat.le_antisymm (Nat.le_trans (Nat.le_of_lt_succ (cleanLLZModQ 1 i).isLt) (Nat.zero_le _)) (Nat.le_trans (Nat.le_of_lt_succ (llZInt 1 (cleanLLSigned 1 i)).isLt) (Nat.zero_le _))
    | succ p=>
      have hp:2≤p+2:=Nat.le_add_left 2 p
      have qh:=llQGe3Value app ge3 (p+2) hp
      rw [←llSignedNatEqValue app uniq pos ge2 bound negBound small shift (p+2) i hp,llZIntOfNat]
      exact llZModNatValue app uniq small red _ i qh
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

def cleanLLResidue (p:Nat) : ZMod (llQ p) := cleanLLZMod p (p-2)
def cleanLLTest (p:Nat) : Prop := cleanLLResidue p=llZZero (llQ p)

theorem llZCastZeroIff (small:LLSmallRem) (q r:Nat) (h:r<q) : llZCast q r=llZZero q ↔ r=0 := by
  cases q with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ q=>
    constructor
    · intro e
      have h2:=congrArg Fin.val e
      change r%(q+1)=0 at h2
      exact (llSmallRemValue small r _ h).symm.trans h2
    · intro e; cases e; rfl

theorem llResidueZeroValue (app:AppendLaw) (uniq:LLTraceUnique) (pos:LLModulusPos) (ge2:LLModulusGe2) (bound:LLRemBound) (negBound:LLNegBound) (small:LLSmallRem) (shift:LLModShift) (red:LLAddReduce) (ge3:LLModulusGe3) (p:Nat) (hp:1<p) :
    cleanLLResidue p=llZZero (llQ p) ↔ cleanLLSigned p (p-2)=0 := by
  have pnz:p≠0:=fun e=>Nat.not_lt_zero _ (e ▸ hp)
  have eq:=llZModEqSignedValue app uniq pos ge2 bound negBound small shift red ge3 p (p-2)
  obtain ⟨r,rep,hr⟩:=llSignedRep app pos bound negBound p (p-2) pnz
  unfold cleanLLResidue
  rw [eq,rep,llZIntOfNat]
  constructor
  · intro e; exact congrArg Int.ofNat ((llZCastZeroIff small _ _ hr).mp e)
  · intro e; exact (llZCastZeroIff small _ _ hr).mpr (Int.ofNat.inj e)

theorem llTestTrueValue (app:AppendLaw) (uniq:LLTraceUnique) (pos:LLModulusPos) (ge2:LLModulusGe2) (bound:LLRemBound) (negBound:LLNegBound) (small:LLSmallRem) (shift:LLModShift) (red:LLAddReduce) (ge3:LLModulusGe3) (p:Nat) (hp:Nat.blt 1 p=true) (h:cleanLLTail (llQ p) (p-2)=0) : cleanLLTest p := by
  have h2:1<p := Nat.le_of_ble_eq_true hp
  have tn:=llTailEqValue app uniq (llQ p) (p-2)
  have nn:cleanLLNat (llQ p) (p-2)=0 := tn.symm.trans h
  have sn:=llSignedNatEqValue app uniq pos ge2 bound negBound small shift p (p-2) h2
  exact (llResidueZeroValue app uniq pos ge2 bound negBound small shift red ge3 p h2).mpr (sn.symm.trans (congrArg Int.ofNat nn))

theorem llTestFalseValue (app:AppendLaw) (uniq:LLTraceUnique) (pos:LLModulusPos) (ge2:LLModulusGe2) (bound:LLRemBound) (negBound:LLNegBound) (small:LLSmallRem) (shift:LLModShift) (red:LLAddReduce) (ge3:LLModulusGe3) (p:Nat) (hp:Nat.blt 1 p=true) (h:Nat.ble 1 (cleanLLTail (llQ p) (p-2))=true) : ¬cleanLLTest p := by
  intro test
  have h2:1<p := Nat.le_of_ble_eq_true hp
  have h1:1≤cleanLLTail (llQ p) (p-2) := Nat.le_of_ble_eq_true h
  have sn:=llSignedNatEqValue app uniq pos ge2 bound negBound small shift p (p-2) h2
  have sz:cleanLLSigned p (p-2)=0 := (llResidueZeroValue app uniq pos ge2 bound negBound small shift red ge3 p h2).mp test
  have nz:cleanLLNat (llQ p) (p-2)=0 := Int.ofNat.inj (sn.trans sz)
  have tz:= (llTailEqValue app uniq (llQ p) (p-2)).trans nz
  exact Nat.not_succ_le_zero 0 (Eq.mp (congrArg (Nat.le 1) tz) h1)
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem scopeExact_zmod_plain : ∀ p i:Nat,Peanlib.ScopeListSum.cleanLLZMod (p+2) i=Peanlib.ScopeListSum.llZInt (Peanlib.ScopeListSum.llQ (p+2)) (Peanlib.ScopeListSum.cleanLLPlain i) := by
  intro p i
  let : Decidable (cleanLLZMod (p+2) i=llZInt (llQ (p+2)) (cleanLLPlain i)) := llZDecEq _ _ _
  apply Decidable.byContradiction
  intro bad
  apply LLNativePriorLinked.exportedNegative
  intro app rest
  apply rest
  intro uniq rest
  apply rest
  intro pos rest
  apply rest
  intro ge2 rest
  apply rest
  intro bound rest
  apply rest
  intro negBound rest
  apply rest
  intro small rest
  apply rest
  intro shift rest
  apply rest
  intro red rest
  apply rest
  intro sqr rest
  apply rest
  intro plain rest
  apply rest
  intro ge3 rem
  exact bad (llZModEqPlainValue app uniq small red plain rem ge3 (p+2) i (Nat.le_add_left 2 p))


theorem scopeExact_zmod_signed : ∀ p i:Nat,Peanlib.ScopeListSum.cleanLLZMod p i=Peanlib.ScopeListSum.llZInt (Peanlib.ScopeListSum.llQ p) (Peanlib.ScopeListSum.cleanLLSigned p i) := by
  intro p i
  let : Decidable (cleanLLZMod p i=llZInt (llQ p) (cleanLLSigned p i)) := llZDecEq _ _ _
  apply Decidable.byContradiction
  intro bad
  apply LLNativePriorLinked.exportedNegative
  intro app rest
  apply rest
  intro uniq rest
  apply rest
  intro pos rest
  apply rest
  intro ge2 rest
  apply rest
  intro bound rest
  apply rest
  intro negBound rest
  apply rest
  intro small rest
  apply rest
  intro shift rest
  apply rest
  intro red rest
  apply rest
  intro sqr rest
  apply rest
  intro plain rest
  apply rest
  intro ge3 rem
  exact bad (llZModEqSignedValue app uniq pos ge2 bound negBound small shift red ge3 p i)


theorem scopeExact_residue_zero : ∀ p:Nat,1<p→(Peanlib.ScopeListSum.cleanLLResidue p=Peanlib.ScopeListSum.llZZero (Peanlib.ScopeListSum.llQ p)↔Peanlib.ScopeListSum.cleanLLSigned p (p-2)=0) := by
  intro p hp
  constructor
  · intro h
    apply Decidable.byContradiction
    intro bad
    apply LLNativePriorLinked.exportedNegative
    intro app rest
    apply rest
    intro uniq rest
    apply rest
    intro pos rest
    apply rest
    intro ge2 rest
    apply rest
    intro bound rest
    apply rest
    intro negBound rest
    apply rest
    intro small rest
    apply rest
    intro shift rest
    apply rest
    intro red rest
    apply rest
    intro sqr rest
    apply rest
    intro plain rest
    apply rest
    intro ge3 rem
    exact bad ((llResidueZeroValue app uniq pos ge2 bound negBound small shift red ge3 p hp).mp h)
  · intro h
    let : Decidable (cleanLLResidue p=llZZero (llQ p)) := llZDecEq _ _ _
    apply Decidable.byContradiction
    intro bad
    apply LLNativePriorLinked.exportedNegative
    intro app rest
    apply rest
    intro uniq rest
    apply rest
    intro pos rest
    apply rest
    intro ge2 rest
    apply rest
    intro bound rest
    apply rest
    intro negBound rest
    apply rest
    intro small rest
    apply rest
    intro shift rest
    apply rest
    intro red rest
    apply rest
    intro sqr rest
    apply rest
    intro plain rest
    apply rest
    intro ge3 rem
    exact bad ((llResidueZeroValue app uniq pos ge2 bound negBound small shift red ge3 p hp).mpr h)


theorem scopeExact_test_true : ∀ p:Nat,Nat.blt 1 p=true→Peanlib.ScopeListSum.cleanLLTail (Peanlib.ScopeListSum.llQ p) (p-2)=0→Peanlib.ScopeListSum.cleanLLTest p := by
  intro p hp h
  let : Decidable (cleanLLTest p) := llZDecEq _ _ _
  apply Decidable.byContradiction
  intro bad
  apply LLNativePriorLinked.exportedNegative
  intro app rest
  apply rest
  intro uniq rest
  apply rest
  intro pos rest
  apply rest
  intro ge2 rest
  apply rest
  intro bound rest
  apply rest
  intro negBound rest
  apply rest
  intro small rest
  apply rest
  intro shift rest
  apply rest
  intro red rest
  apply rest
  intro sqr rest
  apply rest
  intro plain rest
  apply rest
  intro ge3 rem
  exact bad (llTestTrueValue app uniq pos ge2 bound negBound small shift red ge3 p hp h)


theorem scopeExact_test_false : ∀ p:Nat,Nat.blt 1 p=true→Nat.ble 1 (Peanlib.ScopeListSum.cleanLLTail (Peanlib.ScopeListSum.llQ p) (p-2))=true→(Peanlib.ScopeListSum.cleanLLTest p→False) := by
  intro p hp h test
  apply LLNativePriorLinked.exportedNegative
  intro app rest
  apply rest
  intro uniq rest
  apply rest
  intro pos rest
  apply rest
  intro ge2 rest
  apply rest
  intro bound rest
  apply rest
  intro negBound rest
  apply rest
  intro small rest
  apply rest
  intro shift rest
  apply rest
  intro red rest
  apply rest
  intro sqr rest
  apply rest
  intro plain rest
  apply rest
  intro ge3 rem
  exact llTestFalseValue app uniq pos ge2 bound negBound small shift red ge3 p hp h test


end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_zmod_plain
#print axioms Peanlib.ScopeListSum.scopeExact_zmod_signed
#print axioms Peanlib.ScopeListSum.scopeExact_residue_zero
#print axioms Peanlib.ScopeListSum.scopeExact_test_true
#print axioms Peanlib.ScopeListSum.scopeExact_test_false
