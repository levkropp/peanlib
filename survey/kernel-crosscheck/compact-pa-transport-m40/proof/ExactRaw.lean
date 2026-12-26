import Lean
open Lean
namespace ExactRaw
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.match.sparseCases false

/-- Explicit exact comparison on the restricted source/runtime syntax;
does not trust Lean Expr's operational BEq (not a LawfulBEq instance). -/
def level : Level → Level → Bool
 | .zero,.zero => true
 | .succ x,.succ y => level x y
 | .max a b,.max c d => level a c && level b d
 | .imax a b,.imax c d => level a c && level b d
 | .param a,.param b => decide (a=b)
 | _,_ => false

theorem level_sound {a b : Level} (h : level a b=true) : a=b := by
 induction a generalizing b with
 | zero => cases b <;> simp [level] at h ⊢
 | succ x ih => cases b <;> simp [level] at h ⊢; exact ih h
 | max a b ia ib =>
   cases ‹Level› <;> simp [level,Bool.and_eq_true] at h ⊢
   exact ⟨ia h.1,ib h.2⟩
 | imax a b ia ib =>
   cases ‹Level› <;> simp [level,Bool.and_eq_true] at h ⊢
   exact ⟨ia h.1,ib h.2⟩
 | param n => cases b <;> simp [level] at h ⊢; exact h
 | mvar m => cases b <;> simp [level] at h

def levels : List Level → List Level → Bool
 | [],[]=>true
 | x::xs,y::ys=>level x y && levels xs ys
 | _,_=>false

theorem levels_sound {xs ys : List Level} (h : levels xs ys=true) : xs=ys := by
 induction xs generalizing ys with
 | nil => cases ys <;> simp [levels] at h ⊢
 | cons x xs ih =>
   cases ys with
   | nil => simp [levels] at h
   | cons y ys =>
     simp [levels,Bool.and_eq_true] at h
     have hx := level_sound h.1
     have ht := ih h.2
     cases hx;cases ht;rfl

def literal : Literal → Literal → Bool
 | .natVal a,.natVal b => decide (a=b)
 | .strVal a,.strVal b => decide (a=b)
 | _,_=>false
theorem literal_sound {a b : Literal} (h:literal a b=true) : a=b := by
 cases a <;> cases b <;> simp [literal] at h ⊢ <;> exact h

def binder : BinderInfo → BinderInfo → Bool
 | .default,.default=>true
 | .implicit,.implicit=>true
 | .strictImplicit,.strictImplicit=>true
 | .instImplicit,.instImplicit=>true
 | _,_=>false
theorem binder_sound {a b : BinderInfo} (h:binder a b=true) : a=b := by
 cases a <;> cases b <;> simp [binder] at h ⊢

def expr : Expr → Expr → Bool
 | .bvar a,.bvar b=>decide (a=b)
 | .sort a,.sort b=>level a b
 | .const a as,.const b bs=>decide (a=b) && levels as bs
 | .app a b,.app c d=>expr a c && expr b d
 | .lam n A v bi,.lam m B w bj=>decide (n=m) && binder bi bj && expr A B && expr v w
 | .forallE n A v bi,.forallE m B w bj=>decide (n=m) && binder bi bj && expr A B && expr v w
 | .letE n A v b nd,.letE m B w c md=>decide (n=m ∧ nd=md) && expr A B && expr v w && expr b c
 | .lit a,.lit b=>literal a b
 | .proj n i v,.proj m j w=>decide (n=m ∧ i=j) && expr v w
 | _,_=>false

theorem expr_sound {a b : Expr} (h : expr a b=true) : a=b := by
 induction a generalizing b with
 | bvar n => cases b <;> simp [expr] at h ⊢; exact h
 | sort l => cases b <;> simp [expr] at h ⊢; exact level_sound h
 | const n ls => cases b <;> simp [expr,Bool.and_eq_true] at h ⊢; exact ⟨h.1,levels_sound h.2⟩
 | app f x ihf ihx => cases b <;> simp [expr,Bool.and_eq_true] at h ⊢; exact ⟨ihf h.1,ihx h.2⟩
 | lam n A v bi iha ihv =>
   cases b <;> simp [expr,Bool.and_eq_true] at h ⊢
   exact ⟨h.1.1.1,iha h.1.2,ihv h.2,binder_sound h.1.1.2⟩
 | forallE n A v bi iha ihv =>
   cases b <;> simp [expr,Bool.and_eq_true] at h ⊢
   exact ⟨h.1.1.1,iha h.1.2,ihv h.2,binder_sound h.1.1.2⟩
 | letE n A v b nd iha ihv ihb =>
   cases ‹Expr› <;> simp [expr,Bool.and_eq_true] at h ⊢
   exact ⟨h.1.1.1.1,iha h.1.1.2,ihv h.1.2,ihb h.2,h.1.1.1.2⟩
 | lit l => cases b <;> simp [expr] at h ⊢; exact literal_sound h
 | proj n i v ih =>
   cases b <;> simp [expr,Bool.and_eq_true] at h ⊢
   exact ⟨h.1.1,h.1.2,ih h.2⟩
 | fvar f => cases b <;> simp [expr] at h
 | mvar m => cases b <;> simp [expr] at h
 | mdata d e ih => cases b <;> simp [expr] at h

#print axioms level_sound
#print axioms levels_sound
#print axioms expr_sound
end ExactRaw
