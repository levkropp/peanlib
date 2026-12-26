import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Replay
set_option linter.unusedVariables false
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



namespace Peanlib.ScopeDerangements
open Peanlib.ScopeListSum
abbrev G (n z : Nat) :=
 NEx fun a => NEx fun b => NPair (Cell a b 0 1) (NPair (Cell a b 1 0)
   (NPair (∀ i x y, NLt (i+1) n → Cell a b i x → Cell a b (i+1) y →
      Cell a b (i+2) ((i+1)*(x+y))) (Cell a b n z)))
abbrev Cert := type_of% Replay.exportedNegative

theorem readG {n z : Nat} (p : G n z) : z = numDerangements n := by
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
      Cell a b i (numDerangements i) ∧ (i+1 ≤ n → Cell a b (i+1) (numDerangements (i+1))) := by
    induction i with
    | zero => exact ⟨zero,fun _ => one⟩
    | succ i ih =>
      obtain ⟨l,r⟩ := ih (Nat.le_of_lt hi)
      exact ⟨r hi,fun h => next i _ _ ((nLtIff _ _).mpr h) l (r hi)⟩
  exact bad (cellUnique last (paired n (Nat.le_refl _)).1)

theorem graphNative (total : ∀ n, NEx (G n)) (n : Nat) : G n (numDerangements n) :=
  fun no => total n fun z p => (readG p ▸ p : G n (numDerangements n)) no


end Peanlib.ScopeDerangements
namespace Peanlib.DerangementRank
open Equiv
universe u
def enumNat : Nat→Nat
  | 0=>1
  | 1=>0
  | n+2=>(n+1)*enumNat n+(n+1)*enumNat (n+1)

abbrev rowSize (n A B:Nat) := (n+1)*A+(n+1)*B
abbrev BoundL := ∀ n A B a b:Nat,a<n+1→b<A→(A+B)*a+b<rowSize n A B
abbrev BoundR := ∀ n A B a b:Nat,a<n+1→b<B→(A+B)*a+(A+b)<rowSize n A B

def rowReference (n A B:Nat) : Fin (n+1) × (Fin A ⊕ Fin B) ≃ Fin (rowSize n A B) :=
  ((Equiv.prodCongr (Equiv.refl _) finSumFinEquiv).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_add (n+1) A B))

def rowToFun (l:BoundL) (r:BoundR) (n A B:Nat) (p:Fin (n+1) × (Fin A ⊕ Fin B)) : Fin (rowSize n A B) :=
  match p.2 with
  | .inl b=>⟨(A+B)*p.1.val+b.val,l n A B p.1 b p.1.isLt b.isLt⟩
  | .inr b=>⟨(A+B)*p.1.val+(A+b.val),r n A B p.1 b p.1.isLt b.isLt⟩

theorem rowToReference (l:BoundL) (r:BoundR) (n A B:Nat) (p:Fin (n+1) × (Fin A ⊕ Fin B)) :
    rowToFun l r n A B p=rowReference n A B p := by
  rcases p with ⟨a,b⟩
  rcases b with b|b
  · apply Fin.ext
    change (A+B)*a.val+b.val=b.val+(A+B)*a.val
    exact Nat.add_comm _ _
  · apply Fin.ext
    change (A+B)*a.val+(A+b.val)=(A+b.val)+(A+B)*a.val
    exact Nat.add_comm _ _

def offset {A B:Nat} : Fin A ⊕ Fin B→Nat
  | .inl b=>b.val
  | .inr b=>A+b.val

theorem offsetBound {A B:Nat} (b:Fin A ⊕ Fin B) : offset b<A+B := by
  cases b with
  | inl b=>exact Nat.lt_of_lt_of_le b.isLt (Nat.le_add_right _ _)
  | inr b=>exact Nat.add_lt_add_left b.isLt A

theorem offsetInj {A B:Nat} : Function.Injective (offset (A:=A) (B:=B)) := by
  intro b d e
  cases b with
  | inl b=>
    cases d with
    | inl d=>exact congrArg Sum.inl (Fin.ext e)
    | inr d=>
      have h : b.val=A+d.val := e
      have hb:=b.isLt
      omega
  | inr b=>
    cases d with
    | inl d=>
      have h : A+b.val=d.val := e
      have hd:=d.isLt
      omega
    | inr d=>exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel e))

abbrev RankUnique := ∀ A B a b d e:Nat,b<A+B→e<A+B→
  (A+B)*a+b=(A+B)*d+e→a=d ∧ b=e
abbrev RowSurj (l:BoundL) (r:BoundR) := ∀ n A B (p:Fin (rowSize n A B)),∃ q,rowToFun l r n A B q=p

theorem rowVal (l:BoundL) (r:BoundR) (n A B:Nat) (p:Fin (n+1)×(Fin A⊕Fin B)) :
    (rowToFun l r n A B p).val=(A+B)*p.1.val+offset p.2 := by rcases p with ⟨a,b⟩; cases b <;> rfl

theorem rowToFunInj (l:BoundL) (r:BoundR) (u:RankUnique) (n A B:Nat) :
    Function.Injective (rowToFun l r n A B) := by
  intro p q h
  have eq:=congrArg Fin.val h
  rw [rowVal,rowVal] at eq
  have hh:=u A B p.1 (offset p.2) q.1 (offset q.2) (offsetBound p.2) (offsetBound q.2) eq
  exact Prod.ext (Fin.ext hh.1) (offsetInj hh.2)

def rowEquiv (l:BoundL) (r:BoundR) (u:RankUnique) (s:RowSurj l r) (n A B:Nat) :
    Fin (n+1) × (Fin A ⊕ Fin B) ≃ Fin (rowSize n A B) where
  toFun:=rowToFun l r n A B
  invFun:=(rowReference n A B).symm
  left_inv:=fun p=>rowToFunInj l r u n A B ((rowToReference l r n A B _).trans
    ((rowReference n A B).apply_symm_apply (rowToFun l r n A B p)))
  right_inv:=fun p=>by
    obtain ⟨q,hq⟩:=s n A B p
    have h: (rowReference n A B).symm p=q :=
      (congrArg (rowReference n A B).symm ((rowToReference l r n A B q).symm.trans hq)).symm.trans
        ((rowReference n A B).symm_apply_apply q)
    exact (congrArg (rowToFun l r n A B) h).trans hq

def rankZero : derangements (Fin 0) ≃ Fin 1 where
  toFun:=fun _=>0
  invFun:=fun _=>⟨Equiv.refl _,fun i=>Fin.elim0 i⟩
  left_inv:=fun d=>Subtype.ext (Equiv.ext (fun i=>Fin.elim0 i))
  right_inv:=fun i=>Subsingleton.elim _ _

theorem oneImpossible (d:derangements (Fin 1)) : False := d.2 0 (Subsingleton.elim _ _)
def rankOne : derangements (Fin 1) ≃ Fin 0 where
  toFun:=fun d=>False.elim (oneImpossible d)
  invFun:=Fin.elim0
  left_inv:=fun d=>False.elim (oneImpossible d)
  right_inv:=fun i=>Fin.elim0 i

def omitEquiv {n:Nat} (a:Fin (n+1)) : (({a}ᶜ : Set (Fin (n+1))) : Type) ≃ Fin n :=
  ((finSuccEquiv' a).subtypeEquiv (fun {x}=>by
    simp [Set.mem_compl_iff,Set.mem_singleton_iff,Option.isSome_iff_ne_none,finSuccEquiv'_eq_none,ne_comm])).trans
    (Equiv.optionIsSomeEquiv _)

noncomputable def rankEquiv (l:BoundL) (r:BoundR) (u:RankUnique) (s:RowSurj l r) : ∀ n:Nat,derangements (Fin n) ≃ Fin (enumNat n)
  | 0=>rankZero
  | 1=>rankOne
  | n+2=>
    (Equiv.derangementsCongr (finSuccEquiv (n+1))).trans
      ((derangements.derangementsRecursionEquiv (α:=Fin (n+1))).trans
        ((Equiv.sigmaCongrRight fun a=>
          Equiv.sumCongr ((Equiv.derangementsCongr (omitEquiv a)).trans (rankEquiv l r u s n)) (rankEquiv l r u s (n+1))).trans
          ((Equiv.sigmaEquivProd _ _).trans (rowEquiv l r u s n (enumNat n) (enumNat (n+1))))))

theorem nativeCard (l:BoundL) (r:BoundR) (u₁:RankUnique) (s:RowSurj l r) (α:Type u) [Fintype α] [DecidableEq α] :
    Fintype.card (derangements α)=enumNat (Fintype.card α) :=
  (Fintype.card_congr (Equiv.derangementsCongr (Fintype.equivFin α))).trans
    ((Fintype.card_congr (rankEquiv l r u₁ s (Fintype.card α))).trans (Fintype.card_fin _))
end Peanlib.DerangementRank

namespace Peanlib.DerangementRank
open Peanlib.ScopeListSum
universe u
abbrev Cert := type_of% Replay.exportedNegative
abbrev EnumG (n z:Nat) :=
  NEx fun a=>NEx fun b=>NPair (Cell a b 0 1) (NPair (Cell a b 1 0)
    (NPair (∀ i x y, NLt (i+1) n→Cell a b i x→Cell a b (i+1) y→
      Cell a b (i+2) ((i+1)*x+(i+1)*y)) (Cell a b n z)))
abbrev DerG := Peanlib.ScopeDerangements.G
abbrev CodedRank : Prop := ∀ n x y:Nat,EnumG n x→DerG n y→x=y
abbrev RawDer : Prop := ∀ (α:Type u) [Fintype α] [DecidableEq α],
  Fintype.card (derangements α)=numDerangements (Fintype.card α)

theorem enumRead {n z:Nat} (p:EnumG n z) : z=enumNat n := by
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
  have paired (i:Nat) (hi:i≤n) :
      Cell a b i (enumNat i) ∧ (i+1≤n→Cell a b (i+1) (enumNat (i+1))) := by
    induction i with
    | zero=>exact ⟨zero,fun _=>one⟩
    | succ i ih=>
      obtain ⟨l,r⟩:=ih (Nat.le_of_lt hi)
      exact ⟨r hi,fun h=>next i _ _ ((nLtIff _ _).mpr h) l (r hi)⟩
  exact bad (cellUnique last (paired n (Nat.le_refl _)).1)

theorem derTotal (c:Cert) : ∀ n,NEx (DerG n) := by
  intro n deny
  apply c
  intro total rest
  exact total n deny
theorem enumTotal (c:Cert) : ∀ n,NEx (EnumG n) := by
  intro n deny
  apply c
  intro _ rest
  apply rest
  intro total rem
  exact total n deny

theorem enumGraph (c:Cert) (n:Nat) : EnumG n (enumNat n) :=
  fun no=>enumTotal c n fun z h=> (enumRead h ▸ h : EnumG n (enumNat n)) no

theorem codedTarget : CodedRank := by
  intro n x y ex dy
  apply Decidable.byContradiction
  intro deny
  apply Replay.exportedNegative
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro equal others
  exact deny (equal n x y ex dy)

theorem leftPA (c:Cert) : BoundL := by
  intro n A B a b ha hb
  apply Decidable.byContradiction
  intro deny
  apply c
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro l rem
  exact deny ((nLtIff _ _).mp (l n A B a b ((nLtIff _ _).mpr ha) ((nLtIff _ _).mpr hb)))

theorem rightPA (c:Cert) : BoundR := by
  intro n A B a b ha hb
  apply Decidable.byContradiction
  intro deny
  apply c
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro r rem
  exact deny ((nLtIff _ _).mp (r n A B a b ((nLtIff _ _).mpr ha) ((nLtIff _ _).mpr hb)))

theorem uniquePA (c:Cert) : RankUnique := by
  intro A B a b d e hb he eq
  apply Decidable.byContradiction
  intro deny
  apply c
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
  intro _ uniq
  exact uniq A B a b d e ((nLtIff _ _).mpr hb) ((nLtIff _ _).mpr he) eq (fun h1 h2=>deny ⟨h1,h2⟩)

theorem surjPA (c:Cert) : RowSurj (leftPA c) (rightPA c) := by
  classical
  intro n A B p
  apply Decidable.byContradiction
  intro deny
  apply c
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
  intro total uniq
  apply total n A B p.val ((nLtIff _ _).mpr p.isLt)
  intro a ha
  apply ha
  intro b branch
  have noL : NPair (NLt a (n+1)) (NPair (NLt b A) (p.val=(A+B)*a+b))→False := by
    intro h
    apply h
    intro ha rest
    apply rest
    intro hb eq
    exact deny ⟨(⟨a,(nLtIff _ _).mp ha⟩,.inl ⟨b,(nLtIff _ _).mp hb⟩),Fin.ext eq.symm⟩
  apply branch noL
  intro ha rest
  apply rest
  intro hb eq
  exact deny ⟨(⟨a,(nLtIff _ _).mp ha⟩,.inr ⟨b,(nLtIff _ _).mp hb⟩),Fin.ext eq.symm⟩

theorem rawToCoded (c:Cert) (raw:RawDer.{u}) : CodedRank := by
  intro n x y ex dy
  let α := ULift.{u} (Fin n)
  letI : Fintype α := inferInstance
  letI : DecidableEq α := inferInstance
  have hc:Fintype.card α=n := (Fintype.card_ulift (Fin n)).trans (Fintype.card_fin n)
  have nat := nativeCard (leftPA c) (rightPA c) (uniquePA c) (surjPA c) α
  have rawH:=raw α
  rw [hc] at nat rawH
  exact (enumRead ex).trans (nat.symm.trans (rawH.trans (Peanlib.ScopeDerangements.readG dy).symm))

theorem codedToRaw (c:Cert) (coded:CodedRank) : RawDer.{u} := by
  intro α f dec
  let n:=Fintype.card α
  have ex:=enumGraph c n
  have dy:=Peanlib.ScopeDerangements.graphNative (derTotal c) n
  exact (nativeCard (leftPA c) (rightPA c) (uniquePA c) (surjPA c) α).trans (coded n _ _ ex dy)

theorem closedRaw : RawDer.{u} ↔ CodedRank :=
  ⟨rawToCoded Replay.exportedNegative,codedToRaw Replay.exportedNegative⟩
end Peanlib.DerangementRank
