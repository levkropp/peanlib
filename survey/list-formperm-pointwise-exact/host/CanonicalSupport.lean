import Mathlib.Data.List.FinRange
import Replay
namespace Peanlib.ScopeListSum
universe u v
abbrev NEx (P : Nat  →  Prop) := (∀ x, P x  →  False)  →  False

abbrev NLe (x y : Nat) := NEx (fun k => x+k=y)

abbrev NLt (x y : Nat) := NLe x.succ y

theorem nLeIff (x y : Nat) : NLe x y ↔ x≤y := by
  constructor
  · intro h
    exact Decidable.byContradiction (fun no => h (fun _ e => no (Nat.le.intro e)))
  · intro h no
    let ⟨k,e⟩ := Nat.le.dest h
    exact no k e

theorem nLtIff (x y : Nat) : NLt x y ↔ x<y := nLeIff _ _

abbrev VecShift := ∀ n i,NLt i n → NLt (i+1) (n+1)

abbrev VecUnshift := ∀ n i,NLt (i+1) (n+1) → NLt i n

abbrev VecZero := ∀ n,NLt 0 (n+1)

def _root_.List.rotGetOpt {α:Type u} : List α → Nat → Option α
  | [], _=>none
  | a::_,0=>some a
  | _::l,i+1=>List.rotGetOpt l i

theorem rotGetSome {α:Type u} (l:List α) (i:Nat) (hi:i<l.length) : l.rotGetOpt i=some (l.get ⟨i,hi⟩) := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i (Nat.lt_of_succ_lt_succ hi)


theorem basicLengthPosPA {α:Type u} (zero:VecZero) (l:List α) (h:l≠[]) : 0<l.length := by
  cases l with
  | nil=>exact False.elim (h rfl)
  | cons a l=>exact (nLtIff _ _).mp (zero l.length)
theorem basicMemGetPA {α:Type u} (shift:VecShift) (zero:VecZero) {a:α} {l:List α} (h:a∈l) : ∃ i:Fin l.length,l.get i=a := by
  induction h with
  | head l=>exact ⟨⟨0,(nLtIff _ _).mp (zero l.length)⟩,rfl⟩
  | tail b h ih=>
    obtain ⟨i,e⟩:=ih
    exact ⟨⟨i.val+1,(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr i.isLt))⟩,e⟩
theorem basicGetMemPA {α:Type u} (unshift:VecUnshift) (l:List α) (i:Fin l.length) : l.get i∈l := by
  induction l with
  | nil=>exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih=>
    obtain ⟨i,h⟩:=i
    cases i with
    | zero=>exact List.Mem.head _
    | succ i=>exact List.Mem.tail _ (ih ⟨i,(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr h))⟩)
theorem basicExtGetPA {α:Type u} (shift:VecShift) (zero:VecZero) (l t:List α) (e:l.length=t.length)
    (h:∀ i (hi:i<l.length) (hj:i<t.length),l.get ⟨i,hi⟩=t.get ⟨i,hj⟩) : l=t := by
  induction l generalizing t with
  | nil=>cases t with | nil=>rfl | cons b t=>exact nomatch e
  | cons a l ih=>cases t with
    | nil=>exact nomatch e
    | cons b t=>
      have hh:=h 0 ((nLtIff _ _).mp (zero l.length)) ((nLtIff _ _).mp (zero t.length))
      change a=b at hh
      cases hh
      apply congrArg (List.cons a)
      exact ih t (Nat.succ.inj e) (fun i hi hj=>h (i+1) ((nLtIff _ _).mp (shift l.length i ((nLtIff _ _).mpr hi))) ((nLtIff _ _).mp (shift t.length i ((nLtIff _ _).mpr hj))))
def ofFnZeroIdx (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
theorem ofFnLoopSuccCF {α:Type u} {n:Nat} (f:Fin (n+1) → α → α) (i:Nat) (hi:i+1≤n+1) (x:α) :
    Fin.foldr.loop (n+1) f (i+1) hi x=f (ofFnZeroIdx n) (Fin.foldr.loop n (fun j=>f j.succ) i (Nat.le_of_succ_le_succ hi) x) := by
  induction i generalizing x with
  | zero=>rfl
  | succ i ih=>exact ih (Nat.le_of_lt hi) (f ⟨i+1,hi⟩ x)
theorem ofFnSuccCF {α:Type u} {n:Nat} (f:Fin (n+1) → α) :
    List.ofFn f=f (ofFnZeroIdx n)::List.ofFn (fun i:Fin n=>f i.succ) :=
  ofFnLoopSuccCF (fun i x=>f i::x) n (Nat.le_refl _) []
theorem ofFnLenCF {α:Type u} (n:Nat) (f:Fin n → α) : (List.ofFn f).length=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [ofFnSuccCF];exact congrArg Nat.succ (ih _)
theorem ofFnOptPA {α:Type u} (unshift:VecUnshift) (n:Nat) (f:Fin n → α) (i:Nat) (hi:i<n) :
    (List.ofFn f).rotGetOpt i=some (f ⟨i,hi⟩) := by
  induction n generalizing i with
  | zero=>exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih=>
    rw [ofFnSuccCF]
    cases i with
    | zero=>rfl
    | succ i=>exact ih (fun j=>f j.succ) i ((nLtIff _ _).mp (unshift n i ((nLtIff _ _).mpr hi)))
theorem ofFnGetPA {α:Type u} (unshift:VecUnshift) (n:Nat) (f:Fin n → α) (i:Nat) (hi:i<(List.ofFn f).length) (hj:i<n) :
    (List.ofFn f).get ⟨i,hi⟩=f ⟨i,hj⟩ := Option.some.inj ((rotGetSome _ i hi).symm.trans (ofFnOptPA unshift n f i hj))
theorem ofFnRepReadPA {α:Type u} (unshift:VecUnshift) (a:α) (n i:Nat) (h:i<(List.replicate n a).length) :
    (List.replicate n a).get ⟨i,h⟩=a := by
  induction n generalizing i with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih=>
    cases i with
    | zero=>rfl
    | succ i=>exact ih i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr h)))
theorem ofFnConstPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (n:Nat) (a:α) :
    List.ofFn (fun _:Fin n=>a)=List.replicate n a := by
  have el: (List.replicate n a).length=n:=by induction n with | zero=>rfl | succ n ih=>exact congrArg Nat.succ ih
  apply basicExtGetPA shift zero _ _ ((ofFnLenCF n _).trans el.symm)
  intro i hi hj
  have e:=ofFnGetPA unshift n (fun _=>a) i hi (el ▸ hj)
  have er:=ofFnRepReadPA unshift a n i hj
  exact e.trans er.symm
end Peanlib.ScopeListSum
namespace Peanlib.MatrixDotFinite
open Peanlib.ScopeListSum
universe u v
abbrev Cert := type_of% Replay.exportedNegative
theorem shiftC (c:Cert) : VecShift := by
  intro n i h bad;apply c
  intro _ r;apply r;intro _ r;apply r;intro law _;exact law n i h bad
theorem unshiftC (c:Cert) : VecUnshift := by
  intro n i h bad;apply c
  intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro law _;exact law n i h bad
theorem zeroC (c:Cert) : VecZero := by
  intro n bad;apply c
  intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro law _;exact law n bad
end Peanlib.MatrixDotFinite
