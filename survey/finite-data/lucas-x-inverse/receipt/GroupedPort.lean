import Mathlib.NumberTheory.LucasLehmer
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

def llZAdd (n:Nat) : ZMod n→ZMod n→ZMod n := Nat.casesOn n Int.add (fun m a b=>⟨(a.val+b.val)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)
def llZNeg (n:Nat) : ZMod n→ZMod n := Nat.casesOn n Int.neg (fun m a=>⟨(m.succ-a.val)%m.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩)

def llXZero (q:Nat) : LucasLehmer.X q := (llZZero q,llZZero q)
def llXOne (q:Nat) : LucasLehmer.X q := (llZOne q,llZZero q)
def llXAdd (q:Nat) (x y:LucasLehmer.X q) : LucasLehmer.X q := (llZAdd q x.1 y.1,llZAdd q x.2 y.2)
def llXNeg (q:Nat) (x:LucasLehmer.X q) : LucasLehmer.X q := (llZNeg q x.1,llZNeg q x.2)
def llXMul (q:Nat) (x y:LucasLehmer.X q) : LucasLehmer.X q := (llZAdd q (llZMul q x.1 y.1) (llZMul q (llZMul q (llZCast q 3) x.2) y.2),llZAdd q (llZMul q x.1 y.2) (llZMul q x.2 y.1))
def llXNatCast (q n:Nat) : LucasLehmer.X q := (llZCast q n,llZZero q)
def llXIntCast (q:Nat) (z:Int) : LucasLehmer.X q := (llZInt q z,llZZero q)

def llIntCode : Int→Nat | .ofNat n=>2*n | .negSucc n=>2*n+1
def llZCode (q:Nat) : ZMod q→Nat := Nat.casesOn q llIntCode (fun _m v=>v.val)

abbrev LLXEvenCode := ∀ a b,2*a=2*b→a=b
abbrev LLXOddCode := ∀ a b,2*a+1=2*b+1→a=b
abbrev LLXCodeDisjoint := ∀ a b,2*a=2*b+1→False
abbrev LLXPairProject := ∀ c d x y u v,Cell c d 0 x→Cell c d 1 y→Cell c d 0 u→Cell c d 1 v→NPair (x=u) (y=v)

theorem llIntCodeEq (even:LLXEvenCode) (odd:LLXOddCode) (dis:LLXCodeDisjoint) (a b:Int) (h:llIntCode a=llIntCode b) : a=b := by
  cases a with
  | ofNat a=>
    cases b with
    | ofNat b=>exact congrArg Int.ofNat (even a b h)
    | negSucc b=>exact False.elim (dis a b h)
  | negSucc a=>
    cases b with
    | ofNat b=>exact False.elim (dis b a h.symm)
    | negSucc b=>exact congrArg Int.negSucc (odd a b h)

theorem llZCodeEq (even:LLXEvenCode) (odd:LLXOddCode) (dis:LLXCodeDisjoint) (q:Nat) (a b:ZMod q) (h:llZCode q a=llZCode q b) : a=b := by
  cases q with
  | zero=>exact llIntCodeEq even odd dis a b h
  | succ q=>exact llFinExt a b h

theorem llXProdEq {q:Nat} (a b:LucasLehmer.X q) (h:a.1=b.1) (k:a.2=b.2) : a=b := by cases a; cases b; cases h; cases k; rfl

def llXDecEq (q:Nat) (a b:LucasLehmer.X q) : Decidable (a=b) :=
  match llZDecEq q a.1 b.1, llZDecEq q a.2 b.2 with
  | isTrue h,isTrue k=>isTrue (llXProdEq a b h k)
  | isFalse h,_=>isFalse (fun e=>h (congrArg Prod.fst e))
  | _,isFalse k=>isFalse (fun e=>k (congrArg Prod.snd e))

theorem llXCoordsValue (app:AppendLaw) (even:LLXEvenCode) (odd:LLXOddCode) (dis:LLXCodeDisjoint) (law:LLXPairProject) (q:Nat) (x:LucasLehmer.X q) (a b:ZMod q) (h1:x.1=a) (h2:x.2=b) : x.1=a∧x.2=b := by
  let : Decidable (x.1=a∧x.2=b) := @instDecidableAnd _ _ (llZDecEq q x.1 a) (llZDecEq q x.2 b)
  apply Decidable.byContradiction; intro bad
  let f:=fun i:Nat=>if i=0 then llZCode q x.1 else llZCode q x.2
  apply tableExists app f 2
  intro c nc; apply nc; intro d tab
  have first:Cell c d 0 (llZCode q x.1) := tab 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))
  have second:Cell c d 1 (llZCode q x.2) := tab 1 ((nLtIff _ _).mpr (Nat.lt_succ_self 1))
  have other1:=Eq.mp (congrArg (fun z=>Cell c d 0 (llZCode q z)) h1) first
  have other2:=Eq.mp (congrArg (fun z=>Cell c d 1 (llZCode q z)) h2) second
  exact law c d _ _ _ _ first second other1 other2 (fun e g=>bad ⟨llZCodeEq even odd dis q _ _ e,llZCodeEq even odd dis q _ _ g⟩)

theorem llXExtValue (app:AppendLaw) (even:LLXEvenCode) (odd:LLXOddCode) (dis:LLXCodeDisjoint) (law:LLXPairProject) (q:Nat) (a b:LucasLehmer.X q) (h1:a.1=b.1) (h2:a.2=b.2) : a=b := by
  have eq:=llXCoordsValue app even odd dis law q a b.1 b.2 h1 h2
  exact llXProdEq a b eq.1 eq.2
end Peanlib.ScopeListSum

/- Axiom-free algebra for the difference of two naturals. The endpoint is
   Lean's Int with its usual addition, multiplication, order and natAbs. -/
namespace Peanis.Analysis.Difference
set_option backward.match.sparseCases false

abbrev value := Int.subNatNat

theorem pos (a : Nat) : value a 0 = Int.ofNat a :=
  Int.subNatNat_of_sub_eq_zero (Nat.zero_sub a)

theorem neg (a : Nat) : value 0 (a+1) = Int.negSucc a :=
  Int.subNatNat_of_sub_eq_succ rfl

theorem negative (a : Nat) : value 0 a = Int.negOfNat a := by
  cases a with
  | zero => rfl
  | succ n => exact neg n

theorem as_sub (a b : Nat) : value a b = (a : Int) - (b : Int) := by
  cases b with
  | zero => exact pos a
  | succ _ => rfl

theorem cancel (a b : Nat) : value (a+1) (b+1) = value a b := by
  unfold value Int.subNatNat
  rw [Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem cancel_right (a b c : Nat) : value (a+c) (b+c) = value a b := by
  induction c with
  | zero => rfl
  | succ c ih => exact (cancel (a+c) (b+c)).trans ih

private theorem balance {P : Nat → Nat → Prop}
    (positive : ∀ a, P a 0) (negative : ∀ b, P 0 (b+1))
    (step : ∀ a b, P a b → P (a+1) (b+1)) : ∀ a b, P a b := by
  intro a
  induction a with
  | zero => intro b; cases b with
    | zero => exact positive 0
    | succ b => exact negative b
  | succ a ih => intro b; cases b with
    | zero => exact positive _
    | succ b => exact step _ _ (ih b)

theorem flip : ∀ a b, value b a = -value a b := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,negative]
    rfl
  · intro b
    rw [pos,neg]
    rfl
  · intro a b h
    rw [cancel,cancel,h]

private theorem addNat (c : Nat) : ∀ a b,
    value (a+c) b = value a b + Int.ofNat c := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,pos]
    rfl
  · intro b
    rw [neg,Nat.zero_add]
    rfl
  · intro a b h
    rw [Nat.succ_add,cancel,cancel,h]

private theorem subSucc (d : Nat) : ∀ a b,
    value a (b+(d+1)) = value a b + Int.negSucc d := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,Nat.zero_add]
    rfl
  · intro b
    rw [neg,Nat.succ_add,neg]
    rfl
  · intro a b h
    rw [Nat.succ_add,cancel,cancel,h]

theorem add (a b : Nat) : ∀ c d,
    value (a+c) (b+d) = value a b + value c d := by
  refine balance ?_ ?_ ?_
  · intro c
    rw [pos]
    exact addNat c a b
  · intro d
    rw [neg]
    exact subSucc d a b
  · intro c d h
    rw [Nat.add_succ,Nat.add_succ,cancel,cancel,h]

theorem scale (k : Nat) : ∀ a b,
    value (a*k) (b*k) = value a b * Int.ofNat k := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [Nat.zero_mul,pos,pos]
    rfl
  · intro b
    rw [Nat.zero_mul,neg,negative]
    rfl
  · intro a b h
    rw [Nat.succ_mul,Nat.succ_mul,cancel_right,cancel,h]

private theorem mulNeg (d : Nat) : ∀ a b,
    value (b*(d+1)) (a*(d+1)) = value a b * Int.negSucc d := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [Nat.zero_mul,pos,negative]
    rfl
  · intro b
    rw [Nat.zero_mul,neg,pos]
    rfl
  · intro a b h
    rw [Nat.succ_mul,Nat.succ_mul,cancel_right,cancel,h]

theorem mul (a b : Nat) : ∀ c d,
    value (a*c + b*d) (b*c + a*d) = value a b * value c d := by
  refine balance ?_ ?_ ?_
  · intro c
    rw [pos,Nat.mul_zero,Nat.mul_zero]
    exact scale c a b
  · intro d
    rw [neg,Nat.mul_zero,Nat.mul_zero,Nat.zero_add,Nat.zero_add]
    exact mulNeg d a b
  · intro c d h
    rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ,
      Nat.add_add_add_comm (a*c) a, Nat.add_add_add_comm (b*c) b,
      Nat.add_comm b a,cancel_right,cancel,h]

theorem nonneg : ∀ a b, (value a b).NonNeg ↔ b ≤ a := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos]
    exact ⟨fun _ => Nat.zero_le _,fun _ => Int.NonNeg.mk a⟩
  · intro b
    rw [neg]
    exact ⟨(fun h => nomatch h),fun h => False.elim (Nat.not_succ_le_zero _ h)⟩
  · intro a b h
    rw [cancel]
    exact h.trans Nat.succ_le_succ_iff.symm

theorem le (a b c d : Nat) : value a b ≤ value c d ↔ a+d ≤ b+c := by
  change (value c d + -value a b).NonNeg ↔ _
  rw [← flip,← add,Nat.add_comm d a,Nat.add_comm c b]
  exact nonneg _ _

theorem eq (a b c d : Nat) : value a b = value c d ↔ a+d = b+c := by
  constructor
  · intro h
    have h₀ : value a b ≤ value a b := (le a b a b).mpr (Nat.le_of_eq (Nat.add_comm _ _))
    have hl : value a b ≤ value c d := h ▸ h₀
    have hr : value c d ≤ value a b := h ▸ h₀
    apply Nat.le_antisymm ((le _ _ _ _).mp hl)
    rw [Nat.add_comm b c,Nat.add_comm a d]
    exact (le _ _ _ _).mp hr
  · intro h
    have e := congrArg (fun u => value u (b+d)) h
    change value (a+d) (b+d) = value (b+c) (b+d) at e
    rw [cancel_right, Nat.add_comm b c, Nat.add_comm b d, cancel_right] at e
    exact e

theorem abs_le (r : Nat) : ∀ a b,
    (value a b).natAbs ≤ r ↔ a ≤ b+r ∧ b ≤ a+r := by
  refine balance ?_ ?_ ?_
  · intro a
    rw [pos,Nat.zero_add]
    exact ⟨fun h => ⟨h,Nat.zero_le _⟩,fun h => h.1⟩
  · intro b
    rw [neg,Nat.zero_add]
    exact ⟨fun h => ⟨Nat.zero_le _,h⟩,fun h => h.2⟩
  · intro a b h
    rw [cancel,Nat.succ_add,Nat.succ_add]
    exact h.trans (and_congr Nat.succ_le_succ_iff.symm Nat.succ_le_succ_iff.symm)

theorem abs_scale (x : Int) (t : Nat) : (x * (t : Int)).natAbs = x.natAbs * t := by
  cases x with
  | ofNat a => rfl
  | negSucc a =>
    change (-Int.ofNat ((a+1)*t)).natAbs = (a+1)*t
    exact Int.natAbs_neg _

end Peanis.Analysis.Difference

namespace Peanlib.ScopeListSum
open Peanis.Analysis.Difference

inductive LLRingExpr where
 | atom : Nat→LLRingExpr
 | lit : Nat→LLRingExpr
 | plus : LLRingExpr→LLRingExpr→LLRingExpr
 | times : LLRingExpr→LLRingExpr→LLRingExpr
abbrev LLPairExpr := LLRingExpr×LLRingExpr
abbrev LLRawCode := Nat×Nat
abbrev llCodeEq (a b:LLRawCode) := a.1+b.2=a.2+b.1
abbrev llRawAdd (a b:LLRawCode) : LLRawCode := (a.1+b.1,a.2+b.2)
abbrev llRawMul (a b:LLRawCode) : LLRawCode := (a.1*b.1+a.2*b.2,a.1*b.2+a.2*b.1)

def llEncodeInt : Int→LLRawCode | .ofNat n=>(n,0) | .negSucc n=>(0,n+1)
abbrev llDecodeInt (a:LLRawCode) : Int := Peanis.Analysis.Difference.value a.1 a.2

theorem llDecodeEncode (x:Int) : llDecodeInt (llEncodeInt x)=x := by cases x with | ofNat n=>exact Peanis.Analysis.Difference.pos n | negSucc n=>exact Peanis.Analysis.Difference.neg n

def llEvalNat (env:Nat→Nat) : LLRingExpr→Nat
 | .atom i=>env i
 | .lit n=>n
 | .plus a b=>llEvalNat env a+llEvalNat env b
 | .times a b=>llEvalNat env a*llEvalNat env b

def llEvalCode (env:Nat→LLRawCode) : LLRingExpr→LLRawCode
 | .atom i=>env i
 | .lit n=>(n,0)
 | .plus a b=>llRawAdd (llEvalCode env a) (llEvalCode env b)
 | .times a b=>llRawMul (llEvalCode env a) (llEvalCode env b)

def llEvalZ (q:Nat) (env:Nat→ZMod q) : LLRingExpr→ZMod q
 | .atom i=>env i
 | .lit n=>llZCast q n
 | .plus a b=>llZAdd q (llEvalZ q env a) (llEvalZ q env b)
 | .times a b=>llZMul q (llEvalZ q env a) (llEvalZ q env b)

theorem llEvalCodeNat (env:Nat→Nat) (e:LLRingExpr) : llEvalCode (fun i=>(env i,0)) e=(llEvalNat env e,0) := by
  induction e with
  | atom i=>rfl
  | lit n=>rfl
  | plus a b ia ib=>change llRawAdd (llEvalCode _ a) (llEvalCode _ b)=_; rw [ia,ib]; rfl
  | times a b ia ib=>
    change llRawMul (llEvalCode _ a) (llEvalCode _ b)=_
    rw [ia,ib]
    change (llEvalNat env a*llEvalNat env b+0*0,llEvalNat env a*0+0*llEvalNat env b)=(llEvalNat env a*llEvalNat env b,0)
    rw [Nat.mul_zero,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]

theorem llEvalCodeInt (env:Nat→Int) (e:LLRingExpr) : llDecodeInt (llEvalCode (fun i=>llEncodeInt (env i)) e)=llEvalZ 0 env e := by
  induction e with
  | atom i=>exact llDecodeEncode (env i)
  | lit n=>exact Peanis.Analysis.Difference.pos n
  | plus a b ia ib=>
    change llDecodeInt (llRawAdd (llEvalCode _ a) (llEvalCode _ b))=Int.add (llEvalZ 0 env a) (llEvalZ 0 env b)
    exact (Peanis.Analysis.Difference.add _ _ _ _).trans (congrArg (fun x=>Int.add x (llDecodeInt (llEvalCode (fun i=>llEncodeInt (env i)) b))) ia |>.trans (congrArg (Int.add (llEvalZ 0 env a)) ib))
  | times a b ia ib=>
    change llDecodeInt (llRawMul (llEvalCode _ a) (llEvalCode _ b))=Int.mul (llEvalZ 0 env a) (llEvalZ 0 env b)
    let l:=llEvalCode (fun i=>llEncodeInt (env i)) a
    let r:=llEvalCode (fun i=>llEncodeInt (env i)) b
    change Peanis.Analysis.Difference.value (l.1*r.1+l.2*r.2) (l.1*r.2+l.2*r.1)=_
    rw [Nat.add_comm (l.1*r.2) (l.2*r.1)]
    exact (Peanis.Analysis.Difference.mul _ _ _ _).trans (congrArg (fun x=>Int.mul x (llDecodeInt r)) ia |>.trans (congrArg (Int.mul (llEvalZ 0 env a)) ib))

abbrev LLXModAdd := ∀ m a b x y u v,RGraphPA a m x→RGraphPA b m y→RGraphPA (a+b) m u→RGraphPA (x+y) m v→u=v
abbrev LLXModMul := ∀ m a b x y u v,RGraphPA a m x→RGraphPA b m y→RGraphPA (a*b) m u→RGraphPA (x*y) m v→u=v

theorem llEvalNatMod (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (m:Nat) (env:Nat→ZMod (m+1)) (e:LLRingExpr) : (llEvalZ (m+1) env e).val=(llEvalNat (fun i=>(env i).val) e)%(m+1) := by
  let f:=fun i=>(env i).val
  induction e with
  | atom i=>exact (llSmallRemValue small _ _ (env i).isLt).symm
  | lit n=>rfl
  | plus a b ia ib=>
    change ((llEvalZ (m+1) env a).val+(llEvalZ (m+1) env b).val)%(m+1)=(llEvalNat f a+llEvalNat f b)%(m+1)
    rw [ia,ib]
    exact (ad (m+1) (llEvalNat f a) (llEvalNat f b) _ _ _ _ (remGraphPA _ _) (remGraphPA _ _) (remGraphPA _ _) (remGraphPA _ _)).symm
  | times a b ia ib=>
    change ((llEvalZ (m+1) env a).val*(llEvalZ (m+1) env b).val)%(m+1)=(llEvalNat f a*llEvalNat f b)%(m+1)
    rw [ia,ib]
    exact (mu (m+1) (llEvalNat f a) (llEvalNat f b) _ _ _ _ (remGraphPA _ _) (remGraphPA _ _) (remGraphPA _ _) (remGraphPA _ _)).symm

theorem llExprEqValue (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (q:Nat) (env:Nat→ZMod q) (a b:LLRingExpr) (h:∀ f:Nat→LLRawCode,llCodeEq (llEvalCode f a) (llEvalCode f b)) : llEvalZ q env a=llEvalZ q env b := by
  cases q with
  | zero=>
    let f:=fun i=>llEncodeInt (env i)
    have he:llDecodeInt (llEvalCode f a)=llDecodeInt (llEvalCode f b) := (Peanis.Analysis.Difference.eq _ _ _ _).mpr (h f)
    exact (llEvalCodeInt env a).symm.trans (he.trans (llEvalCodeInt env b))
  | succ m=>
    let f:=fun i=>(env i).val
    have hc:=h (fun i=>(f i,0))
    rw [llEvalCodeNat f a,llEvalCodeNat f b] at hc
    change llEvalNat f a+0=0+llEvalNat f b at hc
    rw [Nat.add_zero,Nat.zero_add] at hc
    apply llFinExt
    exact (llEvalNatMod ad mu small m env a).trans ((congrArg (fun z=>z%(m+1)) hc).trans (llEvalNatMod ad mu small m env b).symm)

abbrev llXExprAdd (a b:LLPairExpr) : LLPairExpr := (LLRingExpr.plus a.1 b.1,LLRingExpr.plus a.2 b.2)
abbrev llXExprMul (a b:LLPairExpr) : LLPairExpr := (LLRingExpr.plus (LLRingExpr.times a.1 b.1) (LLRingExpr.times (LLRingExpr.times (.lit 3) a.2) b.2),LLRingExpr.plus (LLRingExpr.times a.1 b.2) (LLRingExpr.times a.2 b.1))
abbrev llXExprOne : LLPairExpr := (.lit 1,.lit 0)
abbrev llXExprAlpha : LLPairExpr := (.lit 0,.lit 1)
abbrev llXExprOmega : LLPairExpr := (.lit 2,.lit 1)
abbrev llXExprX : LLPairExpr := (.atom 0,.atom 1)
abbrev llXExprY : LLPairExpr := (.atom 2,.atom 3)
abbrev llXExprZ : LLPairExpr := (.atom 4,.atom 5)
abbrev llXExprSq (a:LLPairExpr) := llXExprMul (llXExprMul llXExprOne a) a
abbrev llXExprEval (q:Nat) (env:Nat→ZMod q) (a:LLPairExpr) : LucasLehmer.X q := (llEvalZ q env a.1,llEvalZ q env a.2)
abbrev llXExprEqCode (f:Nat→LLRawCode) (a b:LLPairExpr) := NPair (llCodeEq (llEvalCode f a.1) (llEvalCode f b.1)) (llCodeEq (llEvalCode f a.2) (llEvalCode f b.2))

theorem llXExprEqValue (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (q:Nat) (env:Nat→ZMod q) (a b:LLPairExpr) (h:∀ f:Nat→LLRawCode,llXExprEqCode f a b) : llXExprEval q env a=llXExprEval q env b := by
  have h1:∀ f:Nat→LLRawCode,llCodeEq (llEvalCode f a.1) (llEvalCode f b.1) := by
    intro f; apply Decidable.byContradiction; intro bad; exact (h f) (fun e _=>bad e)
  have h2:∀ f:Nat→LLRawCode,llCodeEq (llEvalCode f a.2) (llEvalCode f b.2) := by
    intro f; apply Decidable.byContradiction; intro bad; exact (h f) (fun _ e=>bad e)
  exact llXProdEq _ _ (llExprEqValue ad mu small q env a.1 b.1 h1) (llExprEqValue ad mu small q env a.2 b.2 h2)

def llCodeEnv (p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5:Nat) : Nat→LLRawCode
 | 0=>(p0,n0) | 1=>(p1,n1) | 2=>(p2,n2) | 3=>(p3,n3) | 4=>(p4,n4) | _=>(p5,n5)

def llZEnv (q:Nat) (x y z:LucasLehmer.X q) : Nat→ZMod q
 | 0=>x.1 | 1=>x.2 | 2=>y.1 | 3=>y.2 | 4=>z.1 | _=>z.2

abbrev LLXLeftLaw := ∀ p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5,llXExprEqCode (llCodeEnv p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5) (llXExprMul llXExprX (llXExprAdd llXExprY llXExprZ)) (llXExprAdd (llXExprMul llXExprX llXExprY) (llXExprMul llXExprX llXExprZ))
abbrev LLXRightLaw := ∀ p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5,llXExprEqCode (llCodeEnv p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5) (llXExprMul (llXExprAdd llXExprX llXExprY) llXExprZ) (llXExprAdd (llXExprMul llXExprX llXExprZ) (llXExprMul llXExprY llXExprZ))
abbrev LLXAlphaLaw := llXExprEqCode (fun _=>(0,0)) (llXExprSq llXExprAlpha) (.lit 3,.lit 0)
abbrev LLXOneAlphaLaw := llXExprEqCode (fun _=>(0,0)) (llXExprSq (llXExprAdd llXExprOne llXExprAlpha)) (llXExprMul (.lit 2,.lit 0) llXExprOmega)

def llXAlpha (q:Nat) : LucasLehmer.X q := (llZCast q 0,llZCast q 1)
def llXOmega (q:Nat) : LucasLehmer.X q := (llZCast q 2,llZCast q 1)
def llXPow (q:Nat) : Nat→LucasLehmer.X q→LucasLehmer.X q := @npowRec (LucasLehmer.X q) ⟨llXOne q⟩ ⟨llXMul q⟩

theorem llXLeftValue (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (law:LLXLeftLaw) (q:Nat) (x y z:LucasLehmer.X q) : llXMul q x (llXAdd q y z)=llXAdd q (llXMul q x y) (llXMul q x z) :=
  llXExprEqValue ad mu small q (llZEnv q x y z) (llXExprMul llXExprX (llXExprAdd llXExprY llXExprZ)) (llXExprAdd (llXExprMul llXExprX llXExprY) (llXExprMul llXExprX llXExprZ)) (fun f=>law (f 0).1 (f 0).2 (f 1).1 (f 1).2 (f 2).1 (f 2).2 (f 3).1 (f 3).2 (f 4).1 (f 4).2 (f 5).1 (f 5).2)

theorem llXRightValue (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (law:LLXRightLaw) (q:Nat) (x y z:LucasLehmer.X q) : llXMul q (llXAdd q x y) z=llXAdd q (llXMul q x z) (llXMul q y z) :=
  llXExprEqValue ad mu small q (llZEnv q x y z) (llXExprMul (llXExprAdd llXExprX llXExprY) llXExprZ) (llXExprAdd (llXExprMul llXExprX llXExprZ) (llXExprMul llXExprY llXExprZ)) (fun f=>law (f 0).1 (f 0).2 (f 1).1 (f 1).2 (f 2).1 (f 2).2 (f 3).1 (f 3).2 (f 4).1 (f 4).2 (f 5).1 (f 5).2)

theorem llZCastZero (q:Nat) : llZCast q 0=llZZero q := by cases q <;> rfl

theorem llZCastOne (q:Nat) : llZCast q 1=llZOne q := by cases q <;> rfl

def llXExprConst (q n:Nat) : LucasLehmer.X q := (llZCast q n,llZCast q 0)
theorem llXExprConstEq (q n:Nat) : llXExprConst q n=llXNatCast q n := llXProdEq _ _ rfl (llZCastZero q)
theorem llXExprOneEq (q:Nat) : llXExprConst q 1=llXOne q := llXProdEq _ _ (llZCastOne q) (llZCastZero q)

theorem llXAlphaValue (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (law:LLXAlphaLaw) (q:Nat) : llXPow q 2 (llXAlpha q)=llXNatCast q 3 := by
  have e:=llXExprEqValue ad mu small q (fun _=>llZZero q) (llXExprSq llXExprAlpha) (.lit 3,.lit 0) (fun _=>law)
  change llXMul q (llXMul q (llXExprConst q 1) (llXAlpha q)) (llXAlpha q)=llXExprConst q 3 at e
  rw [llXExprOneEq,llXExprConstEq] at e
  exact e

theorem llXOneAlphaValue (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (law:LLXOneAlphaLaw) (q:Nat) : llXPow q 2 (llXAdd q (llXOne q) (llXAlpha q))=llXMul q (llXNatCast q 2) (llXOmega q) := by
  have e:=llXExprEqValue ad mu small q (fun _=>llZZero q) (llXExprSq (llXExprAdd llXExprOne llXExprAlpha)) (llXExprMul (.lit 2,.lit 0) llXExprOmega) (fun _=>law)
  change llXMul q (llXMul q (llXExprConst q 1) (llXAdd q (llXExprConst q 1) (llXAlpha q))) (llXAdd q (llXExprConst q 1) (llXAlpha q))=llXMul q (llXExprConst q 2) (llXOmega q) at e
  rw [llXExprOneEq,llXExprConstEq] at e
  exact e
def llXAlphaRaw (q:Nat) : LucasLehmer.X q := (llZZero q,llZOne q)
def llXOmegaRaw (q:Nat) : LucasLehmer.X q := (llZCast q 2,llZOne q)
theorem llXAlphaRawEq (q:Nat) : llXAlphaRaw q=llXAlpha q := llXProdEq _ _ (llZCastZero q).symm (llZCastOne q).symm
theorem llXOmegaRawEq (q:Nat) : llXOmegaRaw q=llXOmega q := llXProdEq _ _ rfl (llZCastOne q).symm
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

def llXOmegaB (q:Nat) : LucasLehmer.X q := (llZCast q 2,llZNeg q (llZOne q))
abbrev LLXOmegaInvLaw := ∀ q d r s,NLe 2 q→LLSub q 1 d→RGraphPA (4+3*d) q r→RGraphPA (2*d+2) q s→NPair (r=1) (s=0)

theorem llZNegOneVal (small:LLSmallRem) (m:Nat) (h:2≤m+1) : (llZNeg (m+1) (llZOne (m+1))).val=m+1-1 := by
  change ((m+1)-(1%(m+1)))%(m+1)=_
  have e:=llSmallRemValue small 1 (m+1) h
  rw [e]
  exact llSmallRemValue small _ _ (Nat.lt_succ_self m)

abbrev llXExprOmegaB : LLPairExpr := (.lit 2,.atom 0)

theorem llXOmegaInvValue (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (law:LLXOmegaInvLaw) (q:Nat) : llXMul q (llXOmega q) (llXOmegaB q)=llXOne q := by
  cases q with
  | zero=>rfl
  | succ m=>
    cases m with
    | zero=>rfl
    | succ m=>
      let q:=m+2
      let env:=fun _ : Nat=>llZNeg q (llZOne q)
      have hq:2≤q:=Nat.le_add_left 2 m
      have neg:=llZNegOneVal small (m+1) hq
      let f:=fun i=>(env i).val
      have e1:=llEvalNatMod ad mu small (m+1) env (llXExprMul llXExprOmega llXExprOmegaB).1
      have e2:=llEvalNatMod ad mu small (m+1) env (llXExprMul llXExprOmega llXExprOmegaB).2
      change (llXMul q (llXOmega q) (llXOmegaB q)).1.val=(4+3*(env 0).val)%q at e1
      change (llXMul q (llXOmega q) (llXOmegaB q)).2.val=(2*(env 0).val+2)%q at e2
      change (env 0).val=q-1 at neg
      rw [neg] at e1 e2
      have pa:=law q (q-1) _ _ ((nLeIff _ _).mpr hq) (llSubWitness q 1) (remGraphPA (4+3*(q-1)) q) (remGraphPA (2*(q-1)+2) q)
      have h1:(4+3*(q-1))%q=1 := by apply Decidable.byContradiction; intro bad; exact pa (fun a _=>bad a)
      have h2:(2*(q-1)+2)%q=0 := by apply Decidable.byContradiction; intro bad; exact pa (fun _ a=>bad a)
      apply llXProdEq
      · apply llFinExt
        change (llXMul q (llXOmega q) (llXOmegaB q)).1.val=1%q
        exact e1.trans (h1.trans (llSmallRemValue small 1 q hq).symm)
      · apply llFinExt
        exact e2.trans h2

theorem llXOmegaBInvValue (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (law:LLXOmegaInvLaw) (q:Nat) : llXMul q (llXOmegaB q) (llXOmega q)=llXOne q := by
  cases q with
  | zero=>rfl
  | succ m=>
    cases m with
    | zero=>rfl
    | succ m=>
      let q:=m+2
      let env:=fun _ : Nat=>llZNeg q (llZOne q)
      have hq:2≤q:=Nat.le_add_left 2 m
      have neg:=llZNegOneVal small (m+1) hq
      have e1:=llEvalNatMod ad mu small (m+1) env (llXExprMul llXExprOmegaB llXExprOmega).1
      have e2:=llEvalNatMod ad mu small (m+1) env (llXExprMul llXExprOmegaB llXExprOmega).2
      change (llXMul q (llXOmegaB q) (llXOmega q)).1.val=(4+3*(env 0).val*1)%q at e1
      change (llXMul q (llXOmegaB q) (llXOmega q)).2.val=(2+(env 0).val*2)%q at e2
      change (env 0).val=q-1 at neg
      rw [neg,Nat.mul_one] at e1
      rw [neg,Nat.mul_comm (q-1) 2,Nat.add_comm 2 (2*(q-1))] at e2
      have pa:=law q (q-1) _ _ ((nLeIff _ _).mpr hq) (llSubWitness q 1) (remGraphPA (4+3*(q-1)) q) (remGraphPA (2*(q-1)+2) q)
      have h1:(4+3*(q-1))%q=1 := by apply Decidable.byContradiction; intro bad; exact pa (fun a _=>bad a)
      have h2:(2*(q-1)+2)%q=0 := by apply Decidable.byContradiction; intro bad; exact pa (fun _ a=>bad a)
      apply llXProdEq
      · apply llFinExt
        change (llXMul q (llXOmegaB q) (llXOmega q)).1.val=1%q
        exact e1.trans (h1.trans (llSmallRemValue small 1 q hq).symm)
      · apply llFinExt
        exact e2.trans h2
end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum
theorem scopeExact_omega_inv : ∀ {q:Nat},Peanlib.ScopeListSum.llXMul q (Peanlib.ScopeListSum.llXOmegaRaw q) (Peanlib.ScopeListSum.llXOmegaB q)=Peanlib.ScopeListSum.llXOne q := by
  intro q
  let : Decidable (llXMul q (llXOmegaRaw q) (llXOmegaB q)=llXOne q) := llXDecEq q _ _
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro ad rest
  apply rest
  intro mu rest
  apply rest
  intro small law
  apply bad
  rw [llXOmegaRawEq]
  exact llXOmegaInvValue ad mu small law q

theorem scopeExact_omega_b_inv : ∀ {q:Nat},Peanlib.ScopeListSum.llXMul q (Peanlib.ScopeListSum.llXOmegaB q) (Peanlib.ScopeListSum.llXOmegaRaw q)=Peanlib.ScopeListSum.llXOne q := by
  intro q
  let : Decidable (llXMul q (llXOmegaB q) (llXOmegaRaw q)=llXOne q) := llXDecEq q _ _
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro ad rest
  apply rest
  intro mu rest
  apply rest
  intro small law
  apply bad
  rw [llXOmegaRawEq]
  exact llXOmegaBInvValue ad mu small law q

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_omega_inv
#print axioms Peanlib.ScopeListSum.scopeExact_omega_b_inv
