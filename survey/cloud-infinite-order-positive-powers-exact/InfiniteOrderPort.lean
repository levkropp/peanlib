import Replay
import FinTableSupport
import Mathlib.GroupTheory.OrderOfElement
namespace Peanlib.CloudInfiniteOrder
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
section Mul
variable {G:Type u} [Monoid G]
private theorem powAdd (x:G) (m n:Nat) : x^(m+n)=x^m*x^n := by
  induction n with
  | zero=>rw [Nat.add_zero,pow_zero,mul_one]
  | succ n ih=>rw [Nat.add_succ,pow_succ,pow_succ,ih,mul_assoc]
private theorem powMul (x:G) (m n:Nat) : x^(m*n)=(x^m)^n := by
  induction n with
  | zero=>rw [Nat.mul_zero,pow_zero,pow_zero]
  | succ n ih=>rw [Nat.mul_succ,powAdd,ih,pow_succ]
private theorem iterMul (x:G) (n:Nat) (y:G) : (fun a:G=>x*a)^[n] y=x^n*y := by
  induction n generalizing y with
  | zero=>change y=x^0*y;rw [pow_zero,one_mul]
  | succ n ih =>
    change (fun a:G=>x*a)^[n] (x*y)=x^(n+1)*y
    rw [ih,pow_succ,mul_assoc]
private theorem orderIff (x:G) : IsOfFinOrder x ↔ ∃ n:Nat,0<n ∧ x^n=1 := by
  change (∃ n:Nat,0<n ∧ (fun a:G=>x*a)^[n] 1=1)↔_
  constructor
  · intro ⟨n,hn,he⟩;rw [iterMul,mul_one] at he;exact ⟨n,hn,he⟩
  · intro ⟨n,hn,he⟩;exact ⟨n,hn,(iterMul x n 1).trans ((mul_one _).trans he)⟩
private theorem gap {m n:Nat} (h:m<n) : ∃ k:Nat,0<k∧m+k=n := by
  obtain ⟨d,hd⟩:=Nat.le.dest h
  exact ⟨d+1,Nat.succ_pos d,(Nat.add_succ m d).trans ((Nat.succ_add m d).symm.trans hd)⟩
private theorem injOfNoPeriod {x:G} (h:¬IsOfFinOrder x)
    (cancel : ∀ m k:Nat,x^m*x^k=x^m*1→x^k=1) : Function.Injective (fun n:Nat=>x^n) := by
  intro m n e
  cases Nat.lt_trichotomy m n with
  | inl lt =>
    obtain ⟨k,hk,he⟩:=gap lt
    exact False.elim (h ((orderIff x).mpr ⟨k,hk,cancel m k ((powAdd x m k).symm.trans ((congrArg (fun a:Nat=>x^a) he).trans (e.symm.trans (mul_one _).symm)))⟩))
  | inr hh =>
    cases hh with
    | inl eq=>exact eq
    | inr lt =>
      obtain ⟨k,hk,he⟩:=gap lt
      exact False.elim (h ((orderIff x).mpr ⟨k,hk,cancel n k ((powAdd x n k).symm.trans ((congrArg (fun a:Nat=>x^a) he).trans (e.trans (mul_one _).symm)))⟩))
private theorem noPeriodPower {x:G} (h:¬IsOfFinOrder x) (n:Nat) (hn:0<n) : ¬IsOfFinOrder (x^n) := by
  intro q
  obtain ⟨k,hk,he⟩:=(orderIff (x^n)).mp q
  exact h ((orderIff x).mpr ⟨n*k,Nat.mul_pos hn hk,(powMul x n k).trans he⟩)
private theorem infiniteFromCancel {x:G} (h:¬IsOfFinOrder x)
    (cancel : ∀ m k:Nat,x^m*x^k=x^m*1→x^k=1) : ¬Finite {y:G//¬IsOfFinOrder y} := by
  let f:Nat→{y:G//¬IsOfFinOrder y} := fun n=>⟨x^(n+1),noPeriodPower h (n+1) (Nat.succ_pos n)⟩
  apply infiniteOfFinSeq f
  intro m n e
  exact Nat.succ.inj (injOfNoPeriod h cancel (congrArg Subtype.val e))
end Mul
theorem infiniteLeft {G:Type u} [LeftCancelMonoid G] {x:G} (h:¬IsOfFinOrder x) :
    ¬Finite {y:G//¬IsOfFinOrder y} :=
  infiniteFromCancel h (fun m k e=>mul_left_cancel e)
theorem infiniteRight {G:Type u} [RightCancelMonoid G] {x:G} (h:¬IsOfFinOrder x) :
    ¬Finite {y:G//¬IsOfFinOrder y} := by
  apply infiniteFromCancel h
  intro m k e
  apply mul_right_cancel (b:=x^m)
  calc
    x^k*x^m=x^(k+m):=(powAdd x k m).symm
    _=x^(m+k):=congrArg (fun t:Nat=>x^t) (Nat.add_comm k m)
    _=x^m*x^k:=powAdd x m k
    _=x^m*1:=e
    _=1*x^m:=(mul_one _).trans (one_mul _).symm
#print axioms infiniteLeft
#print axioms infiniteRight
end Peanlib.CloudInfiniteOrder
