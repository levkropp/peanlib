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
abbrev PathStepLaw := ∀ a b:Nat,a+b.succ=(a+b).succ
abbrev PathSuccNZLaw := ∀ a:Nat,a.succ=0→False
abbrev PathZeroSumLaw := ∀ a b:Nat,a+b=0→NPair (a=0) (b=0)
abbrev PathCancelLaw := ∀ a b c:Nat,a+b=a+c→b=c
abbrev PathLEZeroLaw := ∀ n:Nat,NLe n 0→n=0
abbrev PathCutLaw := ∀ n k:Nat,NLe n k.succ→(NLe n k→False)→n=k.succ
abbrev PathPredLaw := ∀ n:Nat,(n=0→False)→NEx fun k=>n=k.succ
abbrev PathEndLaw := ∀ a b:Nat,NLt a (a+b).succ
abbrev PathLtSuccLaw := ∀ n k:Nat,NLt n k.succ→NLe n k
abbrev Cert := NPair PathStepLaw (NPair PathSuccNZLaw (NPair PathZeroSumLaw (NPair PathCancelLaw
  (NPair PathLEZeroLaw (NPair PathCutLaw (NPair PathPredLaw (NPair PathEndLaw PathLtSuccLaw)))))))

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

namespace Peanlib.QuiverPath
open Peanlib.ScopeListSum Quiver
universe u v
abbrev AppendCert := ∀ p q i:Nat, NLt i (p+q)→(NLt i p→False)→NEx fun j=>NPair (NLt j q) (i=p+j)
abbrev EdgeCert := NPair Cert AppendCert

theorem core (c:EdgeCert) : Cert := fun deny=>c (fun h _=>h deny)
theorem split (c:EdgeCert) : AppendCert := by
  intro p q i h no deny
  exact c (fun _ h' => h' p q i h no deny)

theorem addSubCancelCF (p j:Nat) : p+j-p=j := by
  induction p with
  | zero=>rw [Nat.zero_add,Nat.sub_zero]
  | succ p ih=>rw [Nat.succ_add,Nat.succ_sub_succ_eq_sub];exact ih

theorem splitAppendPA (c:EdgeCert) (p q i:Nat) (h:i<p+q) : i<p∨(i=p+(i-p)∧i-p<q) := by
  by_cases hi:i<p
  · exact Or.inl hi
  · apply Or.inr
    apply Decidable.byContradiction
    intro no
    apply split c p q i ((nLtIff _ _).mpr h) (fun h=>hi ((nLtIff _ _).mp h))
    intro j hj
    apply hj
    intro hl eq
    have e:i-p=j:=by rw [eq,addSubCancelCF]
    exact no ⟨by rw [e];exact eq,e.symm ▸ ((nLtIff _ _).mp hl)⟩

theorem listExtLen {α:Type u} (a b:List α) (h:a.length=b.length)
    (e:∀ i,i<a.length→pathRead a i=pathRead b i) : a=b := by
  induction a generalizing b with
  | nil=>cases b with | nil=>rfl | cons b bs=>cases h
  | cons a as ih=>
    cases b with
    | nil=>cases h
    | cons b bs=>
      have hd:a=b:=Option.some.inj (e 0 (Nat.zero_lt_succ _))
      have ht:as=bs:=ih bs (Nat.succ.inj h) (fun i hi=>e (i+1) (Nat.succ_lt_succ hi))
      exact congrArg₂ List.cons hd ht

theorem appendLayoutPA (c:EdgeCert) {α:Type u} (l r s:List α)
    (hl:s.length=l.length+r.length)
    (pre:∀ i,i<l.length→pathRead s i=pathRead l i)
    (post:∀ j,j<r.length→pathRead s (l.length+j)=pathRead r j) :
    s=l++r := by
  apply listExtLen _ _ (hl.trans (listAppendLen _ _).symm)
  intro i hi
  have h:i<l.length+r.length:=hl ▸ hi
  cases splitAppendPA c l.length r.length i h with
  | inl bound=>exact (pre i bound).trans (appendReadLeft _ _ _ bound).symm
  | inr h' =>
    obtain ⟨ei,hj⟩:=h'
    rw [ei]
    exact (post _ hj).trans (appendReadRight _ _ _).symm

structure EdgeRow (V:Type u) [Quiver.{v} V] where
  src:V
  dst:V
  arrow:src ⟶ dst

def edgeRows {V:Type u} [Quiver.{v} V] {a:V} : {b:V}→Path a b→List (EdgeRow V)
  | _,.nil=>[]
  | d,@Path.cons _ _ _ b _ p e=>⟨b,d,e⟩::edgeRows p

theorem edgeLen {V:Type u} [Quiver.{v} V] {a b:V} (p:Path a b) : (edgeRows p).length=p.length := by
  induction p with
  | nil=>rfl
  | cons p e ih=>exact congrArg Nat.succ ih

theorem edgeCompPre {V:Type u} [Quiver.{v} V] {a b d:V} (p:Path a b) (q:Path b d)
    (i:Nat) (h:i<(edgeRows q).length) : pathRead (edgeRows (p.comp q)) i=pathRead (edgeRows q) i := by
  induction q generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons q e ih=>cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ h)

theorem edgeCompPost {V:Type u} [Quiver.{v} V] {a b d:V} (p:Path a b) (q:Path b d) (j:Nat) :
    pathRead (edgeRows (p.comp q)) ((edgeRows q).length+j)=pathRead (edgeRows p) j := by
  induction q with
  | nil=>exact congrArg (pathRead (edgeRows p)) (Nat.zero_add j)
  | @cons x y q e ih=>
    change pathRead (⟨x,y,e⟩::edgeRows (p.comp q)) ((edgeRows q).length.succ+j)=_
    rw [Nat.succ_add]
    exact ih

theorem edgeCompPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b d:V} (p:Path a b) (q:Path b d) :
    edgeRows (p.comp q)=edgeRows q++edgeRows p := by
  apply appendLayoutPA c
  · rw [edgeLen,edgeLen,edgeLen,lenComp (core c),Nat.add_comm]
  · exact edgeCompPre p q
  · intro j _
    exact edgeCompPost p q j

theorem edgesInjective (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b:V} (p q:Path a b) (h:edgeRows p=edgeRows q) : p=q := by
  have hl:p.length=q.length:=(edgeLen p).symm.trans ((congrArg List.length h).trans (edgeLen q))
  induction p with
  | nil=>
    cases q with
    | nil=>rfl
    | cons q e=>exact False.elim (succNZ (core c) _ hl.symm)
  | @cons x y p e ih=>
    cases q with
    | nil=>exact False.elim (succNZ (core c) _ hl)
    | @cons z _ q f=>
      have hp:⟨x,y,e⟩ = (⟨z,y,f⟩ : EdgeRow V) := (List.cons.inj h).1
      have he:x=z:=congrArg EdgeRow.src hp
      subst z
      have hf:e=f:=eq_of_heq (EdgeRow.mk.inj hp).2.2
      have ht:p=q:=ih q (List.cons.inj h).2 (Nat.succ.inj hl)
      subst q
      subst f
      rfl

theorem nilCompPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b:V} (p:Path a b) :
    Path.nil.comp p=p := by
  apply edgesInjective c
  exact (edgeCompPA c Path.nil p).trans (listAppendNil _)

theorem assocCompPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b d e:V} (p:Path a b) (q:Path b d) (r:Path d e) :
    (p.comp q).comp r=p.comp (q.comp r) := by
  apply edgesInjective c
  rw [edgeCompPA c,edgeCompPA c,edgeCompPA c,edgeCompPA c,listAppendAssoc]

theorem listMapAppend {α:Type u} {β:Type v} (f:α→β) (l r:List α) :
    (l++r).map f=l.map f++r.map f := by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons (f a)) ih

theorem toListEdges {V:Type u} [Quiver.{v} V] {a b:V} (p:Path a b) :
    (edgeRows p).map EdgeRow.src=p.toList := by
  induction p with | nil=>rfl | cons p e ih=>exact congrArg (List.cons _) ih

theorem toListCompPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b d:V} (p:Path a b) (q:Path b d) :
    (p.comp q).toList=q.toList++p.toList := by
  rw [←toListEdges,edgeCompPA c,listMapAppend,toListEdges,toListEdges]

theorem toListLen {V:Type u} [Quiver.{v} V] {a b:V} (p:Path a b) : p.toList.length=p.length := by
  induction p with | nil=>rfl | cons p e ih=>exact congrArg Nat.succ ih

theorem toListInjPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] [∀ a b:V,Subsingleton (a ⟶ b)]
    {a b:V} (p q:Path a b) (h:p.toList=q.toList) : p=q := by
  have hl:p.length=q.length:=(toListLen p).symm.trans ((congrArg List.length h).trans (toListLen q))
  induction p with
  | nil=>
    cases q with
    | nil=>rfl
    | cons q e=>exact False.elim (succNZ (core c) _ hl.symm)
  | @cons x y p e ih=>
    cases q with
    | nil=>exact False.elim (succNZ (core c) _ hl)
    | @cons z _ q f=>
      have hxy:x=z:=(List.cons.inj h).1
      subst z
      have hp:p=q:=ih q (List.cons.inj h).2 (Nat.succ.inj hl)
      subst q
      have hf:e=f:=Subsingleton.elim _ _
      subst f
      rfl
end Peanlib.QuiverPath

namespace Peanlib.QuiverPath
open Quiver
universe u v u2 v2 u3 v3

theorem chainFromIndexPA (c:EdgeCert) {α:Type u} (R:α→α→Prop) (l:List α)
    (h:∀ i,i+1<l.length→∃ x y,pathRead l i=some x ∧ pathRead l (i+1)=some y ∧ R x y) :
    l.IsChain R := by
  induction l with
  | nil=>exact List.IsChain.nil
  | cons a l ih=>
    cases l with
    | nil=>exact List.IsChain.singleton a
    | cons b l=>
      have hb:1<(a::b::l).length:=by
        change 1<l.length+1+1
        exact Eq.mp (congrArg (fun n=>1<n) (congrArg (·+1) (Nat.add_comm 1 l.length))) (endIndex (core c) 1 l.length)
      obtain ⟨x,y,hx,hy,hr⟩:=h 0 hb
      have ex:a=x:=Option.some.inj hx
      have ey:b=y:=Option.some.inj hy
      subst x
      subst y
      apply List.IsChain.cons_cons hr
      apply ih
      intro i hi
      exact h (i+1) (Nat.succ_lt_succ hi)

theorem adjacentToListPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b:V} (p:Path a b)
    (i:Nat) (hi:i+1<(b::p.toList).length) :
    ∃ x y,pathRead (b::p.toList) i=some x ∧ pathRead (b::p.toList) (i+1)=some y ∧ Nonempty (y ⟶ x) := by
  induction p generalizing i with
  | nil=>
    have h:i+1≤0:=ltSuccLe (core c) hi
    exact False.elim (succNZ (core c) _ (leZero (core c) h))
  | @cons x y p e ih=>
    cases i with
    | zero=>exact ⟨y,x,rfl,rfl,⟨e⟩⟩
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem chainConsPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b:V} (p:Path a b) :
    (b::p.toList).IsChain (fun x y=>Nonempty (y ⟶ x)) :=
  chainFromIndexPA c _ _ (adjacentToListPA c p)

theorem chainPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b:V} (p:Path a b) :
    p.toList.IsChain (fun x y=>Nonempty (y ⟶ x)) := by
  apply chainFromIndexPA c
  intro i hi
  exact adjacentToListPA c p (i+1) (Nat.succ_lt_succ hi)

def mapEdge {V:Type u} [Quiver.{v} V] {W:Type u2} [Quiver.{v2} W] (F:Prefunctor V W) (e:EdgeRow V) : EdgeRow W :=
  ⟨F.obj e.src,F.obj e.dst,F.map e.arrow⟩

theorem mapEdges {V:Type u} [Quiver.{v} V] {W:Type u2} [Quiver.{v2} W] (F:Prefunctor V W) {a b:V} (p:Path a b) :
    edgeRows (F.mapPath p)=(edgeRows p).map (mapEdge F) := by
  induction p with | nil=>rfl | cons p e ih=>exact congrArg (List.cons _) ih

theorem mapPathCompPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {W:Type u2} [Quiver.{v2} W] (F:Prefunctor V W)
    {a b d:V} (p:Path a b) (q:Path b d) : F.mapPath (p.comp q)=(F.mapPath p).comp (F.mapPath q) := by
  apply edgesInjective c
  rw [mapEdges,edgeCompPA c,listMapAppend,edgeCompPA c,mapEdges,mapEdges]

theorem mapEdgeId {V:Type u} [Quiver.{v} V] (e:EdgeRow V) : mapEdge (Prefunctor.id V) e=e := by cases e;rfl

theorem mapIdEdges {V:Type u} [Quiver.{v} V] (l:List (EdgeRow V)) : l.map (mapEdge (Prefunctor.id V))=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg₂ List.cons (mapEdgeId a) ih

theorem mapPathIdPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {a b:V} (p:Path a b) :
    (Prefunctor.id V).mapPath p=p := by
  apply edgesInjective c
  exact (mapEdges _ p).trans (mapIdEdges _)

theorem mapCompEdges {V:Type u} [Quiver.{v} V] {W:Type u2} [Quiver.{v2} W] {U:Type u3} [Quiver.{v3} U]
    (F:Prefunctor V W) (G:Prefunctor W U) (l:List (EdgeRow V)) :
    l.map (mapEdge (F.comp G))=(l.map (mapEdge F)).map (mapEdge G) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons _) ih

theorem mapPathCompApplyPA (c:EdgeCert) {V:Type u} [Quiver.{v} V] {W:Type u2} [Quiver.{v2} W] {U:Type u3} [Quiver.{v3} U]
    (F:Prefunctor V W) (G:Prefunctor W U) {a b:V} (p:Path a b) :
    (F.comp G).mapPath p=G.mapPath (F.mapPath p) := by
  apply edgesInjective c
  have left:=mapEdges (F.comp G) p
  have right:=(mapEdges G (F.mapPath p)).trans (congrArg (List.map (mapEdge G)) (mapEdges F p))
  exact left.trans ((mapCompEdges F G _).trans right.symm)
end Peanlib.QuiverPath

open Quiver Peanlib.QuiverPath
universe u v vF1 vF2 vF3 uF1 uF2 uF3

namespace Peanlib.ScopeListSum
theorem scopeExact_quiver_e1b1ebac0bac0bdb : ∀ {V:Type u} [Quiver.{v} V],∀ {a b:V},∀ (p:Path a b),Path.nil.comp p=p := by
  intro V Q a b p
  exact nilCompPA Replay.exportedNegative p

theorem scopeExact_quiver_f23b78f234bd5376 : ∀ {V:Type u} [Quiver.{v} V],∀ {a b c d:V} (p:Path a b) (q:Path b c) (r:Path c d),(p.comp q).comp r=p.comp (q.comp r) := by
  intro V Q a b c d p q r
  exact assocCompPA Replay.exportedNegative p q r

theorem scopeExact_quiver_743c25a65eff385b : ∀ {V:Type u} [Quiver.{v} V],∀ {a b:V},∀ (p:Path a b) {c:V} (q:Path b c),(p.comp q).toList=q.toList++p.toList := by
  intro V Q a b p c q
  exact toListCompPA Replay.exportedNegative p q

theorem scopeExact_quiver_ddcb325ff2815057 : ∀ {V:Type u} [Quiver.{v} V],∀ {a b:V},∀ (p:Path a b),p.toList.IsChain (fun x y=>Nonempty (y ⟶ x)) := by
  intro V Q a b p
  exact chainPA Replay.exportedNegative p

theorem scopeExact_quiver_9c1609977dd439fb : ∀ {V:Type u} [Quiver.{v} V],∀ {a b:V},∀ (p:Path a b),(b::p.toList).IsChain (fun x y=>Nonempty (y ⟶ x)) := by
  intro V Q a b p
  exact chainConsPA Replay.exportedNegative p

theorem scopeExact_quiver_b45f493c5f341a05 : ∀ {V:Type u} [Quiver.{v} V],∀ [∀ a b:V,Subsingleton (a ⟶ b)] (a b:V),Function.Injective (Path.toList : Path a b→List V) := by
  intro V Q thin a b p q h
  exact toListInjPA Replay.exportedNegative p q h

theorem scopeExact_quiver_c9c83f1db15314f7 : ∀ {V:Type u} [Quiver.{v} V],∀ {a b:V},∀ [∀ a b:V,Subsingleton (a ⟶ b)] {p q:Path a b},p.toList=q.toList↔p=q := by
  intro V Q a b thin p q
  exact ⟨fun h=>toListInjPA Replay.exportedNegative p q h,fun h=>congrArg Path.toList h⟩

theorem scopeExact_quiver_87ac12ec1f226bcb : ∀ {V:Type uF1} [Quiver.{vF1} V] {W:Type uF2} [Quiver.{vF2} W] (F:Prefunctor V W),∀ {a b:V} (p:Path a b) {c:V} (q:Path b c),F.mapPath (p.comp q)=(F.mapPath p).comp (F.mapPath q) := by
  intro V Q W R F a b p c q
  exact mapPathCompPA Replay.exportedNegative F p q

theorem scopeExact_quiver_904cbe71b01426c8 : ∀ {V:Type uF1} [Quiver.{vF1} V] {a b:V} (p:Path a b),(Prefunctor.id V).mapPath p=p := by
  intro V Q a b p
  exact mapPathIdPA Replay.exportedNegative p

theorem scopeExact_quiver_783480547e221804 : ∀ {V:Type uF1} [Quiver.{vF1} V] {W:Type uF2} [Quiver.{vF2} W] (F:Prefunctor V W),∀ {U:Type uF3} [Quiver.{vF3} U] (G:Prefunctor W U) {a b:V} (p:Path a b),(F.comp G).mapPath p=G.mapPath (F.mapPath p) := by
  intro V Q W R F U S G a b p
  exact mapPathCompApplyPA Replay.exportedNegative F G p

end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_e1b1ebac0bac0bdb
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_f23b78f234bd5376
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_743c25a65eff385b
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_ddcb325ff2815057
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_9c1609977dd439fb
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_b45f493c5f341a05
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_c9c83f1db15314f7
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_87ac12ec1f226bcb
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_904cbe71b01426c8
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_783480547e221804

open Lean Meta Elab Command
set_option linter.unusedVariables false
run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.nil_comp
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_e1b1ebac0bac0bdb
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_e1b1ebac0bac0bdb

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.comp_assoc
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_f23b78f234bd5376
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_f23b78f234bd5376

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.toList_comp
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_743c25a65eff385b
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_743c25a65eff385b

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.isChain_toList_nonempty
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_ddcb325ff2815057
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_ddcb325ff2815057

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.isChain_cons_toList_nonempty
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_9c1609977dd439fb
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_9c1609977dd439fb

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.toList_injective
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_b45f493c5f341a05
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_b45f493c5f341a05

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Quiver.Path.toList_inj
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_c9c83f1db15314f7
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_c9c83f1db15314f7

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prefunctor.mapPath_comp
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_87ac12ec1f226bcb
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_87ac12ec1f226bcb

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prefunctor.mapPath_id
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_904cbe71b01426c8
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_904cbe71b01426c8

run_cmd liftTermElabM do
  let env ← getEnv
  let source := `Prefunctor.mapPath_comp_apply
  let proof := `Peanlib.ScopeListSum.scopeExact_quiver_783480547e221804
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
#print axioms Peanlib.ScopeListSum.scopeExact_quiver_783480547e221804
