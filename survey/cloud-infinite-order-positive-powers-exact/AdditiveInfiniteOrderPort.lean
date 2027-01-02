import Replay
import FinTableSupport
import Mathlib.GroupTheory.OrderOfElement
namespace Peanlib.CloudInfiniteAddOrder
open Peanlib.FinTable
universe u
set_option maxHeartbeats 0
private theorem infiniteOfFinSeq {X:Type u} (f:Nat→X) (hi:Function.Injective f) : ¬Finite X := by
  intro h
  cases h with
  | @intro n e =>
    let j : Fin (n+1) → Fin n := fun i => e.toFun (f i.val)
    have hji : Function.Injective j := by
      intro i k q
      apply Fin.ext
      exact hi ((e.left_inv _).symm.trans ((congrArg e.invFun q).trans (e.left_inv _)))
    exact Nat.not_succ_le_self n (leOfInjective Replay.exportedNegative j hji)
section Add
variable {G:Type u} [AddMonoid G]
private theorem scalarAdd (x:G) (m n:Nat) : (m+n)•x=m•x+n•x := by
  induction n with
  | zero=>rw [Nat.add_zero,zero_nsmul,add_zero]
  | succ n ih=>rw [Nat.add_succ,succ_nsmul,succ_nsmul,ih,add_assoc]
private theorem scalarMul (x:G) (m n:Nat) : (m*n)•x=n•(m•x) := by
  induction n with
  | zero=>rw [Nat.mul_zero,zero_nsmul,zero_nsmul]
  | succ n ih=>rw [Nat.mul_succ,scalarAdd,ih,succ_nsmul]
private theorem iterAdd (x:G) (n:Nat) (y:G) : (fun a:G=>x+a)^[n] y=n•x+y := by
  induction n generalizing y with
  | zero=>change y=0•x+y;rw [zero_nsmul,zero_add]
  | succ n ih =>
    change (fun a:G=>x+a)^[n] (x+y)=(n+1)•x+y
    rw [ih,succ_nsmul,add_assoc]
private theorem orderIff (x:G) : IsOfFinAddOrder x ↔ ∃ n:Nat,0<n ∧ n•x=0 := by
  change (∃ n:Nat,0<n ∧ (fun a:G=>x+a)^[n] 0=0)↔_
  constructor
  · intro ⟨n,hn,he⟩;rw [iterAdd,add_zero] at he;exact ⟨n,hn,he⟩
  · intro ⟨n,hn,he⟩;exact ⟨n,hn,(iterAdd x n 0).trans ((add_zero _).trans he)⟩
private theorem gap {m n:Nat} (h:m<n) : ∃ k:Nat,0<k∧m+k=n := by
  obtain ⟨d,hd⟩:=Nat.le.dest h
  exact ⟨d+1,Nat.succ_pos d,(Nat.add_succ m d).trans ((Nat.succ_add m d).symm.trans hd)⟩
private theorem injOfNoPeriod {x:G} (h:¬IsOfFinAddOrder x)
    (cancel : ∀ m k:Nat,m•x+k•x=m•x+0→k•x=0) : Function.Injective (fun n:Nat=>n•x) := by
  intro m n e
  cases Nat.lt_trichotomy m n with
  | inl lt =>
    obtain ⟨k,hk,he⟩:=gap lt
    exact False.elim (h ((orderIff x).mpr ⟨k,hk,cancel m k ((scalarAdd x m k).symm.trans ((congrArg (fun a:Nat=>a•x) he).trans (e.symm.trans (add_zero _).symm)))⟩))
  | inr hh =>
    cases hh with
    | inl eq=>exact eq
    | inr lt =>
      obtain ⟨k,hk,he⟩:=gap lt
      exact False.elim (h ((orderIff x).mpr ⟨k,hk,cancel n k ((scalarAdd x n k).symm.trans ((congrArg (fun a:Nat=>a•x) he).trans (e.trans (add_zero _).symm)))⟩))
private theorem noPeriodScalar {x:G} (h:¬IsOfFinAddOrder x) (n:Nat) (hn:0<n) : ¬IsOfFinAddOrder (n•x) := by
  intro q
  obtain ⟨k,hk,he⟩:=(orderIff (n•x)).mp q
  exact h ((orderIff x).mpr ⟨n*k,Nat.mul_pos hn hk,(scalarMul x n k).trans he⟩)
private theorem infiniteFromCancel {x:G} (h:¬IsOfFinAddOrder x)
    (cancel : ∀ m k:Nat,m•x+k•x=m•x+0→k•x=0) : ¬Finite {y:G//¬IsOfFinAddOrder y} := by
  let f:Nat→{y:G//¬IsOfFinAddOrder y} := fun n=>⟨(n+1)•x,noPeriodScalar h (n+1) (Nat.succ_pos n)⟩
  apply infiniteOfFinSeq f
  intro m n e
  exact Nat.succ.inj (injOfNoPeriod h cancel (congrArg Subtype.val e))
end Add
theorem infiniteLeft {G:Type u} [AddLeftCancelMonoid G] {x:G} (h:¬IsOfFinAddOrder x) :
    ¬Finite {y:G//¬IsOfFinAddOrder y} :=
  infiniteFromCancel h (fun m k e=>add_left_cancel e)
theorem infiniteRight {G:Type u} [AddRightCancelMonoid G] {x:G} (h:¬IsOfFinAddOrder x) :
    ¬Finite {y:G//¬IsOfFinAddOrder y} := by
  apply infiniteFromCancel h
  intro m k e
  apply add_right_cancel (b:=m•x)
  calc
    k•x+m•x=(k+m)•x:=(scalarAdd x k m).symm
    _=(m+k)•x:=congrArg (fun t:Nat=>t•x) (Nat.add_comm k m)
    _=m•x+k•x:=scalarAdd x m k
    _=m•x+0:=e
    _=0+m•x:=(add_zero _).trans (zero_add _).symm
#print axioms infiniteLeft
#print axioms infiniteRight
end Peanlib.CloudInfiniteAddOrder
