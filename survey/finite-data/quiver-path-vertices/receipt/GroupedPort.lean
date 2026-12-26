import Lean.Util.CollectAxioms
import Mathlib.Combinatorics.Quiver.Path.Vertices
import Replay
set_option linter.unusedVariables false
set_option linter.defProp false
set_option linter.auxLemma false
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



namespace Peanlib.QuiverPath
open Peanlib.ScopeListSum
abbrev Cert := type_of% Replay.exportedNegative

theorem addStep (c:Cert) (a b:Nat) : a+(b+1)=a+b+1 := by
  apply Decidable.byContradiction
  intro deny
  exact c (fun step _=>deny (step a b))

theorem succNZ (c:Cert) (n:Nat) : n+1≠0 := fun h=>c (fun _ r=>r (fun nz _=>nz n h))

theorem zeroSum (c:Cert) {a b:Nat} (h:a+b=0) : a=0 ∧ b=0 := by
  apply Decidable.byContradiction
  intro deny
  apply c;intro _ r
  apply r;intro _ r
  apply r;intro zs _
  exact zs a b h (fun ha hb=>deny ⟨ha,hb⟩)

theorem addCancel (c:Cert) {a b d:Nat} (h:a+b=a+d) : b=d := by
  apply Decidable.byContradiction
  intro deny
  apply c;intro _ r
  apply r;intro _ r
  apply r;intro _ r
  apply r;intro cancel _
  exact deny (cancel a b d h)

theorem leZero (c:Cert) {n:Nat} (h:n≤0) : n=0 := by
  apply Decidable.byContradiction
  intro deny
  apply c;intro _ r
  apply r;intro _ r
  apply r;intro _ r
  apply r;intro _ r
  apply r;intro zero _
  exact deny (zero n ((nLeIff _ _).mpr h))

theorem cutStep (c:Cert) {n k:Nat} (h:n≤k+1) : n≤k ∨ n=k+1 := by
  by_cases hk:n≤k
  · exact Or.inl hk
  · apply Or.inr
    apply Decidable.byContradiction
    intro deny
    apply c;intro _ r
    apply r;intro _ r
    apply r;intro _ r
    apply r;intro _ r
    apply r;intro _ r
    apply r;intro cut _
    exact deny (cut n k ((nLeIff _ _).mpr h) (fun p=>hk ((nLeIff _ _).mp p)))

theorem predPA (c:Cert) {n:Nat} (h:n≠0) : n=(n-1)+1 := by
  apply Decidable.byContradiction
  intro deny
  apply c;intro _ r
  apply r;intro _ r
  apply r;intro _ r
  apply r;intro _ r
  apply r;intro _ r
  apply r;intro _ r
  apply r;intro pred _
  apply pred n h
  intro k e
  exact deny (e ▸ rfl)

theorem endIndex (c:Cert) (a b:Nat) : a<a+b+1 := by
  apply (nLtIff _ _).mp
  intro deny
  apply c;intro _ r
  apply r;intro _ r
  apply r;intro _ r
  apply r;intro _ r
  apply r;intro _ r
  apply r;intro _ r
  apply r;intro _ r
  apply r;intro index _
  exact index a b deny

theorem ltSuccLe (c:Cert) {n k:Nat} (h:n<k+1) : n≤k := by
  apply (nLeIff _ _).mp
  intro deny
  apply c;intro _ r
  apply r;intro _ r
  apply r;intro _ r
  apply r;intro _ r
  apply r;intro _ r
  apply r;intro _ r
  apply r;intro _ r
  apply r;intro _ last
  exact last n k ((nLtIff _ _).mpr h) deny
end Peanlib.QuiverPath

namespace Peanlib.QuiverPath
open Quiver
universe u v
variable {V:Type u} [Quiver.{v} V]

theorem lenComp (c:Cert) {a b d:V} (p:Path a b) (q:Path b d) :
    (p.comp q).length=p.length+q.length := by
  induction q with
  | nil=>rfl
  | cons q e ih=>
    change (p.comp q).length+1=p.length+(q.length+1)
    exact (congrArg Nat.succ ih).trans (addStep c _ _).symm

theorem nilNeCons (c:Cert) {a b:V} (p:Path a b) (e:b ⟶ a) : Path.nil≠p.cons e :=
  fun h=>succNZ c _ (congrArg Path.length h).symm

theorem zeroEndpoint (c:Cert) {a b:V} (p:Path a b) (h:p.length=0) : a=b := by
  cases p with
  | nil=>rfl
  | cons p e=>exact False.elim (succNZ c _ h)

theorem zeroNil (c:Cert) {a:V} (p:Path a a) (h:p.length=0) : p=Path.nil := by
  cases p with
  | nil=>rfl
  | cons p e=>exact False.elim (succNZ c _ h)

theorem nilIff (c:Cert) {a:V} (p:Path a a) : p.length=0↔p=Path.nil :=
  ⟨zeroNil c p,fun h=>congrArg Path.length h⟩

theorem compInj (c:Cert) {a b d:V} {p1 p2:Path a b} {q1 q2:Path b d}
    (hq:q1.length=q2.length) : p1.comp q1=p2.comp q2↔p1=p2∧q1=q2 := by
  constructor
  · intro h
    induction q1 with
    | nil=>
      cases q2 with
      | nil=>exact ⟨h,rfl⟩
      | cons q2 e=>exact False.elim (succNZ c _ hq.symm)
    | cons q1 e ih=>
      cases q2 with
      | nil=>exact False.elim (succNZ c _ hq)
      | cons q2 f=>
        change ((p1.comp q1).cons e)=((p2.comp q2).cons f) at h
        obtain ⟨he,hp,hf⟩:=Path.cons.inj h
        subst he
        have hs:e=f:=eq_of_heq hf
        have hp':p1.comp q1=p2.comp q2:=eq_of_heq hp
        obtain ⟨h1,h2⟩:=ih (Nat.succ.inj hq) hp'
        exact ⟨h1,by rw [h2,hs]⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem compInjLeftLen (c:Cert) {a b d:V} {p1 p2:Path a b} {q1 q2:Path b d}
    (hp:p1.length=p2.length) : p1.comp q1=p2.comp q2↔p1=p2∧q1=q2 := by
  constructor
  · intro h
    have hl: p1.length+q1.length=p2.length+q2.length:=(lenComp c p1 q1).symm.trans ((congrArg Path.length h).trans (lenComp c p2 q2))
    rw [hp] at hl
    exact (compInj c (addCancel c hl)).mp h
  · rintro ⟨rfl,rfl⟩
    rfl

theorem compInjLeft (c:Cert) {a b d:V} (q:Path b d) : Function.Injective (fun p:Path a b=>p.comp q) :=
  fun _ _ h=>((compInj c rfl).mp h).1

theorem compInjRight (c:Cert) {a b d:V} (p:Path a b) : Function.Injective (p.comp : Path b d → Path a d) :=
  fun _ _ h=>((compInjLeftLen c rfl).mp h).2

theorem compInjLeftIff (c:Cert) {a b d:V} {p1 p2:Path a b} {q:Path b d} :
    p1.comp q=p2.comp q↔p1=p2 :=
  ⟨fun h=>compInjLeft c q h,fun h=>congrArg (fun p:Path a b=>p.comp q) h⟩

theorem compInjRightIff (c:Cert) {a b d:V} {p:Path a b} {q1 q2:Path b d} :
    p.comp q1=p.comp q2↔q1=q2 :=
  ⟨fun h=>compInjRight c p h,fun h=>congrArg (p.comp : Path b d→Path a d) h⟩

theorem decomposeFirst (c:Cert) {a b:V} (p:Path a b) {n:Nat} (h:p.length=n+1) :
    ∃ (v:V) (e:a ⟶ v) (q:Path v b) (_:q.length=n),p=e.toPath.comp q := by
  induction p generalizing n with
  | nil=>exact False.elim (succNZ c n h.symm)
  | @cons d b p e ih=>
    cases n with
    | zero=>
      have hp:p.length=0:=Nat.succ.inj h
      have ed:a=d:=zeroEndpoint c p hp
      subst d
      have eq:p=Path.nil:=zeroNil c p hp
      subst p
      exact ⟨b,e,Path.nil,rfl,rfl⟩
    | succ n=>
      obtain ⟨v,f,q,hq,hp⟩:=ih (Nat.succ.inj h)
      exact ⟨v,f,q.cons e,congrArg Nat.succ hq,congrArg (fun p=>p.cons e) hp⟩

theorem nonzeroFirst (c:Cert) {a b:V} (p:Path a b) : p.length≠0↔
    ∃ (v:V) (e:a ⟶ v) (q:Path v b),p=e.toPath.comp q∧p.length=q.length+1 := by
  constructor
  · intro h
    obtain ⟨v,e,q,hq,hp⟩:=decomposeFirst c p (predPA c h)
    exact ⟨v,e,q,hp,(predPA c h).trans (congrArg Nat.succ hq).symm⟩
  · rintro ⟨v,e,q,hp,hs⟩
    exact hs ▸ succNZ c _

theorem nonzeroLast (c:Cert) {a b:V} (p:Path a b) : p.length≠0↔∃ (v:V) (q:Path a v) (e:v ⟶ b),p=q.cons e := by
  constructor
  · intro h
    cases p with
    | nil=>exact False.elim (h rfl)
    | @cons v b q e=>exact ⟨v,q,e,rfl⟩
  · rintro ⟨v,q,e,rfl⟩
    exact succNZ c _

theorem splitPath (c:Cert) {a b:V} (p:Path a b) {n:Nat} (h:n≤p.length) :
    ∃ (v:V) (p1:Path a v) (p2:Path v b),p=p1.comp p2∧p1.length=n := by
  induction p generalizing n with
  | nil=>exact ⟨a,Path.nil,Path.nil,rfl,(leZero c h).symm⟩
  | @cons v b p e ih=>
    cases cutStep c h with
    | inl h' =>
      obtain ⟨d,p1,p2,hp,hl⟩:=ih h'
      exact ⟨d,p1,p2.cons e,congrArg (fun p=>p.cons e) hp,hl⟩
    | inr h' =>exact ⟨b,p.cons e,Path.nil,rfl,h'.symm⟩

theorem compNilZero (c:Cert) {a b:V} {p:Path a b} {q:Path b a} (h:p.comp q=Path.nil) : p.length=0∧q.length=0 :=
  zeroSum c ((lenComp c p q).symm.trans (congrArg Path.length h))

theorem compNilIff (c:Cert) {a b:V} {p:Path a b} {q:Path b a} : p.comp q=Path.nil↔p.length=0∧q.length=0 :=
  ⟨compNilZero c,fun h=>zeroNil c _ ((lenComp c p q).trans ((congrArg₂ Nat.add h.1 h.2).trans rfl))⟩
end Peanlib.QuiverPath

namespace Peanlib.QuiverPath
open Quiver
universe u v

def pathRead {α:Type u} : List α→Nat→Option α
  | [],_=>none
  | a::_,0=>some a
  | _::l,i+1=>pathRead l i

theorem listConcat {α:Type u} (l:List α) (a:α) : l.concat a=l++[a] := by
  induction l with
  | nil=>rfl
  | cons b l ih=>exact congrArg (List.cons b) ih

theorem listAppendNil {α:Type u} (l:List α) : l++[]=l := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem listAppendAssoc {α:Type u} (l r s:List α) : (l++r)++s=l++(r++s) := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih

theorem listAppendLen {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem appendReadLeft {α:Type u} (l r:List α) (i:Nat) (h:i<l.length) : pathRead (l++r) i=pathRead l i := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem appendReadRight {α:Type u} (l r:List α) (i:Nat) : pathRead (l++r) (l.length+i)=pathRead r i := by
  induction l with
  | nil=>exact congrArg (pathRead r) (Nat.zero_add i)
  | cons a l ih=>change pathRead (a::(l++r)) (l.length.succ+i)=pathRead r i;rw [Nat.succ_add];exact ih

theorem readGet {α:Type u} (l:List α) (i:Nat) (h:i<l.length) : pathRead l i=some (l.get ⟨i,h⟩) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem readMem {α:Type u} (l:List α) (i:Nat) (x:α) (h:pathRead l i=some x) : x∈l := by
  induction l generalizing i with
  | nil=>cases i <;> cases h
  | cons a l ih=>
    cases i with
    | zero=>exact (Option.some.inj h) ▸ List.Mem.head l
    | succ i=>exact List.Mem.tail a (ih i h)

theorem memRead {α:Type u} {l:List α} {x:α} (h:x∈l) : ∃ i,i<l.length∧pathRead l i=some x := by
  induction h with
  | head l=>exact ⟨0,Nat.zero_lt_succ _,rfl⟩
  | tail a _ ih=>
    obtain ⟨i,hi,e⟩:=ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩

theorem getLastRead (c:Cert) {α:Type u} (l:List α) (n:Nat) (hl:l.length=n+1) (h:l≠[]) :
    pathRead l n=some (l.getLast h) := by
  induction l generalizing n with
  | nil=>exact False.elim (h rfl)
  | cons a l ih=>
    cases l with
    | nil=>have e:n=0:=Nat.succ.inj hl |>.symm;subst n;rfl
    | cons b l=>cases n with
      | zero=>exact False.elim (succNZ c _ (Nat.succ.inj hl))
      | succ n=>exact ih n (Nat.succ.inj hl) (List.cons_ne_nil _ _)

theorem dropLastLen (c:Cert) {α:Type u} (l:List α) (n:Nat) (h:l.length=n+1) : l.dropLast.length=n := by
  induction l generalizing n with
  | nil=>exact False.elim (succNZ c _ h.symm)
  | cons a l ih=>
    cases l with
    | nil=>exact (Nat.succ.inj h)
    | cons b l=>cases n with
      | zero=>exact False.elim (succNZ c _ (Nat.succ.inj h))
      | succ n=>exact congrArg Nat.succ (ih n (Nat.succ.inj h))

theorem dropLastRead (c:Cert) {α:Type u} (l:List α) (n:Nat) (x:α) (hl:l.length=n+1)
    (hr:pathRead l n=some x) : l.dropLast++[x]=l := by
  induction l generalizing n with
  | nil=>exact False.elim (succNZ c _ hl.symm)
  | cons a l ih=>
    cases l with
    | nil=>
      have hn:n=0:=(Nat.succ.inj hl).symm
      subst n
      exact congrArg (fun y=>[y]) (Option.some.inj hr).symm
    | cons b l=>cases n with
      | zero=>exact False.elim (succNZ c _ (Nat.succ.inj hl))
      | succ n=>exact congrArg (List.cons a) (ih n (Nat.succ.inj hl) hr)

variable {V:Type u} [Quiver.{v} V]

theorem verticesOnePlus (c:Cert) {a b:V} (p:Path a b) : p.vertices.length=1+p.length := by
  induction p with
  | nil=>rfl
  | @cons x y p e ih=>
    change (p.vertices.concat y).length=1+(p.length+1)
    rw [listConcat,listAppendLen]
    exact (congrArg Nat.succ ih).trans (addStep c 1 p.length).symm

theorem verticesLen (c:Cert) {a b:V} (p:Path a b) : p.vertices.length=p.length+1 :=
  (verticesOnePlus c p).trans (Nat.add_comm 1 p.length)

theorem verticesPos (c:Cert) {a b:V} (p:Path a b) : 0<p.vertices.length := by
  rw [verticesLen c]
  exact (Nat.zero_add p.length) ▸ endIndex c 0 p.length

theorem verticesNonNil (c:Cert) {a b:V} (p:Path a b) : p.vertices≠[] := by
  intro e
  have h:=verticesPos c p
  rw [e] at h
  exact Nat.not_lt_zero _ h

theorem vertexStartRead (c:Cert) {a b:V} (p:Path a b) : pathRead p.vertices 0=some a := by
  induction p with
  | nil=>rfl
  | @cons x y p e ih=>
    change pathRead (p.vertices.concat y) 0=some a
    rw [listConcat]
    exact (appendReadLeft _ _ _ (verticesPos c p)).trans ih

theorem vertexEndRead (c:Cert) {a b:V} (p:Path a b) : pathRead p.vertices p.length=some b := by
  induction p with
  | nil=>rfl
  | @cons x y p e ih=>
    change pathRead (p.vertices.concat y) (p.length+1)=some y
    rw [listConcat,←verticesLen c p]
    exact appendReadRight p.vertices [y] 0

theorem startMemPA (c:Cert) {a b:V} (p:Path a b) : a∈p.vertices :=
  readMem _ _ _ (vertexStartRead c p)

theorem endMemPA (c:Cert) {a b:V} (p:Path a b) : b∈p.vertices :=
  readMem _ _ _ (vertexEndRead c p)

theorem headOptPA (c:Cert) {a b:V} (p:Path a b) : p.vertices.head?=some a := by
  change (match p.vertices with | []=>none | x::_=>some x)=some a
  have h:=vertexStartRead c p
  generalize he:p.vertices=l at h ⊢
  cases l <;> exact h

theorem headPA (c:Cert) {a b:V} (p:Path a b) (h:p.vertices≠[]) : p.vertices.head h=a := by
  have hp:=vertexStartRead c p
  generalize he:p.vertices=l at h hp ⊢
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons x l=>exact Option.some.inj hp

theorem getZeroPA (c:Cert) {a b:V} (p:Path a b) (h:0<p.vertices.length) : p.vertices.get ⟨0,h⟩=a :=
  Option.some.inj ((readGet p.vertices 0 h).symm.trans (vertexStartRead c p))

theorem getLastPA (c:Cert) {a b:V} (p:Path a b) (h:p.vertices≠[]) : p.vertices.getLast h=b :=
  Option.some.inj ((getLastRead c p.vertices p.length (verticesLen c p) h).symm.trans (vertexEndRead c p))

theorem dropLastPA (c:Cert) {a b:V} (p:Path a b) : p.vertices.dropLast++[b]=p.vertices :=
  dropLastRead c _ _ _ (verticesLen c p) (vertexEndRead c p)

theorem verticesComp (c:Cert) {a b d:V} (p:Path a b) (q:Path b d) :
    (p.comp q).vertices=p.vertices.dropLast++q.vertices := by
  induction q with
  | nil=>exact (dropLastPA c p).symm
  | @cons x y q e ih=>
    change ((p.comp q).vertices.concat y)=p.vertices.dropLast++(q.vertices.concat y)
    rw [listConcat,listConcat,ih,listAppendAssoc]

theorem compVertexAt (c:Cert) {a b d:V} (p:Path a b) (q:Path b d)
    (h:p.length<(p.comp q).vertices.length) : (p.comp q).vertices.get ⟨p.length,h⟩=b := by
  apply Option.some.inj
  rw [←readGet]
  have hl:p.vertices.dropLast.length=p.length:=dropLastLen c _ _ (verticesLen c p)
  rw [verticesComp c,←hl]
  exact (appendReadRight _ _ 0).trans (vertexStartRead c q)

theorem splitAtVertex (c:Cert) {a b:V} (p:Path a b) (i:Nat) (hi:i<p.vertices.length) :
    ∃ (d:V) (p1:Path a d) (p2:Path d b),p=p1.comp p2∧p1.length=i∧d=p.vertices.get ⟨i,hi⟩ := by
  have h':i≤p.length:=ltSuccLe c (verticesLen c p ▸ hi)
  obtain ⟨d,p1,p2,hp,hl⟩:=splitPath c p h'
  subst p
  subst i
  exact ⟨d,p1,p2,rfl,rfl,(compVertexAt c p1 p2 hi).symm⟩

theorem splitAtMem (c:Cert) {a b d:V} (p:Path a b) (h:d∈p.vertices) :
    ∃ (p1:Path a d) (p2:Path d b),p=p1.comp p2 := by
  obtain ⟨i,hi,e⟩:=memRead h
  obtain ⟨x,p1,p2,hp,hl,he⟩:=splitAtVertex c p i hi
  have hd:d=p.vertices.get ⟨i,hi⟩:=Option.some.inj (e.symm.trans (readGet _ _ hi))
  have eq:x=d:=he.trans hd.symm
  cases eq
  exact ⟨p1,p2,hp⟩

theorem memVerticesCons (c:Cert) {a b d:V} (p:Path a b) (e:b ⟶ d) {x:V} :
    x∈(p.cons e).vertices↔x∈p.vertices∨x=d := by
  constructor
  · intro h
    obtain ⟨i,hi,hr⟩:=memRead h
    change i<(p.vertices.concat d).length at hi
    rw [listConcat,listAppendLen] at hi
    have hb:i≤p.vertices.length:=ltSuccLe c hi
    by_cases lt:i<p.vertices.length
    · apply Or.inl
      change pathRead (p.vertices.concat d) i=some x at hr
      rw [listConcat,appendReadLeft _ _ _ lt] at hr
      exact readMem _ _ _ hr
    · apply Or.inr
      have eq:i=p.vertices.length:=Nat.le_antisymm hb (Nat.le_of_not_gt lt)
      subst i
      change pathRead (p.vertices.concat d) p.vertices.length=some x at hr
      rw [listConcat] at hr
      exact Option.some.inj (hr.symm.trans (appendReadRight p.vertices [d] 0))
  · intro h
    cases h with
    | inr eq=>subst x;exact endMemPA c (p.cons e)
    | inl h=>
      obtain ⟨i,hi,hr⟩:=memRead h
      apply readMem _ i _
      change pathRead (p.vertices.concat d) i=some x
      rw [listConcat,appendReadLeft _ _ _ hi]
      exact hr
end Peanlib.QuiverPath

open Quiver Peanlib.QuiverPath
universe u v

namespace Peanlib.ScopeListSum
theorem scopeExact_quiver_b109c1c2646c12f3 : ∀ {V:Type u} [Quiver.{v} V],∀ {a b:V},∀ (p:Path a b),p.vertices.length=p.length+1 := by
  intro V Q a b p
  exact verticesLen Replay.exportedNegative p

theorem scopeExact_quiver_beab819e84b88490 : ∀ {V:Type u} [Quiver.{v} V],∀ {a b:V},∀ (p:Path a b),0<p.vertices.length := by
  intro V Q a b p
  exact verticesPos Replay.exportedNegative p

theorem scopeExact_quiver_ceef26235b510a49 : ∀ {V:Type u} [Quiver.{v} V],∀ {a b:V},∀ (p:Path a b),p.vertices≠[] := by
  intro V Q a b p
  exact verticesNonNil Replay.exportedNegative p

theorem scopeExact_quiver_dab82ce326739b5a : ∀ {V:Type u} [Quiver.{v} V],∀ {a b:V},∀ (p:Path a b),a∈p.vertices := by
  intro V Q a b p
  exact startMemPA Replay.exportedNegative p

theorem scopeExact_quiver_a04adedb333d0213 : ∀ {V:Type u} [Quiver.{v} V],∀ {a b:V},∀ (p:Path a b),b∈p.vertices := by
  intro V Q a b p
  exact endMemPA Replay.exportedNegative p

theorem scopeExact_quiver_606931dcec12b7af : ∀ {V:Type u} [Quiver.{v} V],∀ {a b:V},∀ (p:Path a b),p.vertices.head?=some a := by
  intro V Q a b p
  exact headOptPA Replay.exportedNegative p

theorem scopeExact_quiver_fa4f1bf8e64ff169 : ∀ {V:Type u} [Quiver.{v} V],∀ {a b:V},∀ (p:Path a b),∀ (h:p.vertices≠[]),p.vertices.head h=a := by
  intro V Q a b p h
  exact headPA Replay.exportedNegative p h

theorem scopeExact_quiver_0b5692637f13bd3d : ∀ {V:Type u} [Quiver.{v} V],∀ {a b:V},∀ (p:Path a b),p.vertices.get ⟨0,verticesPos Replay.exportedNegative p⟩=a := by
  intro V Q a b p
  exact getZeroPA Replay.exportedNegative p _

theorem scopeExact_quiver_59f9edb378be1ef0 : ∀ {V:Type u} [Quiver.{v} V],∀ {a b:V},∀ (p:Path a b),∀ (h:p.vertices≠[]),p.vertices.getLast h=b := by
  intro V Q a b p h
  exact getLastPA Replay.exportedNegative p h

theorem scopeExact_quiver_04ac114a0ab6f5c2 : ∀ {V:Type u} [Quiver.{v} V],∀ {a b:V},∀ (p:Path a b),p.vertices.dropLast++[b]=p.vertices := by
  intro V Q a b p
  exact dropLastPA Replay.exportedNegative p

theorem scopeExact_quiver_536a5b35a60d743c : ∀ {V:Type u} [Quiver.{v} V],∀ {a b c:V},∀ (p:Path a b) (q:Path b c),(p.comp q).vertices=p.vertices.dropLast++q.vertices := by
  intro V Q a b c p q
  exact verticesComp Replay.exportedNegative p q

theorem scopeExact_quiver_4b9e8a5b8a73d7e1 : ∀ {V:Type u} [Quiver.{v} V],∀ {a b c:V},∀ (p1:Path a c) (p2:Path c b) (h:p1.length<(p1.comp p2).vertices.length),(p1.comp p2).vertices.get ⟨p1.length,h⟩=c := by
  intro V Q a b c p1 p2 h
  exact compVertexAt Replay.exportedNegative p1 p2 h

theorem scopeExact_quiver_1526413c04e079a2 : ∀ {V:Type u} [Quiver.{v} V],∀ {a b:V},∀ (p:Path a b),∀ (n:Nat) (hn:n<p.vertices.length),∃ (d:V) (p1:Path a d) (p2:Path d b),p=p1.comp p2∧p1.length=n∧d=p.vertices.get ⟨n,hn⟩ := by
  intro V Q a b p n hn
  exact splitAtVertex Replay.exportedNegative p n hn

theorem scopeExact_quiver_dabdc1bad0caa40e : ∀ {V:Type u} [Quiver.{v} V],∀ {a b:V},∀ (p:Path a b),∀ {d:V},d∈p.vertices→∃ (p1:Path a d) (p2:Path d b),p=p1.comp p2 := by
  intro V Q a b p d h
  exact splitAtMem Replay.exportedNegative p h

theorem scopeExact_quiver_7d71ee5c644455f9 : ∀ {V:Type u} [Quiver.{v} V],∀ {a b c:V},∀ (p:Path a b) (e:b ⟶ c) {x:V},x∈(p.cons e).vertices↔x∈p.vertices∨x=c := by
  intro V Q a b c p e x
  exact memVerticesCons Replay.exportedNegative p e

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_b109c1c2646c12f3
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_beab819e84b88490
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_ceef26235b510a49
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_dab82ce326739b5a
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_a04adedb333d0213
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_606931dcec12b7af
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_fa4f1bf8e64ff169
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_0b5692637f13bd3d
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_59f9edb378be1ef0
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_04ac114a0ab6f5c2
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_536a5b35a60d743c
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_4b9e8a5b8a73d7e1
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_1526413c04e079a2
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_dabdc1bad0caa40e
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_7d71ee5c644455f9

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.vertices_length
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_b109c1c2646c12f3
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_b109c1c2646c12f3

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.length_vertices_pos
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_beab819e84b88490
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_beab819e84b88490

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.vertices_ne_nil
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_ceef26235b510a49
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_ceef26235b510a49

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.start_mem_vertices
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_dab82ce326739b5a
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_dab82ce326739b5a

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.end_mem_vertices
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_a04adedb333d0213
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_a04adedb333d0213

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.vertices_head?
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_606931dcec12b7af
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_606931dcec12b7af

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.vertices_head_eq
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_fa4f1bf8e64ff169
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_fa4f1bf8e64ff169

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.getElem_vertices_zero
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_0b5692637f13bd3d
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_0b5692637f13bd3d

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.vertices_getLast
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_59f9edb378be1ef0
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_59f9edb378be1ef0

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.dropLast_append_end_eq
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_04ac114a0ab6f5c2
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_04ac114a0ab6f5c2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.vertices_comp
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_536a5b35a60d743c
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_536a5b35a60d743c

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.vertices_comp_get_length_eq
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_4b9e8a5b8a73d7e1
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_4b9e8a5b8a73d7e1

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.exists_eq_comp_and_length_eq_of_lt_length
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_1526413c04e079a2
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_1526413c04e079a2

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.exists_eq_comp_of_mem_vertices
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_dabdc1bad0caa40e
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_dabdc1bad0caa40e

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.mem_vertices_cons
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_7d71ee5c644455f9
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_7d71ee5c644455f9
