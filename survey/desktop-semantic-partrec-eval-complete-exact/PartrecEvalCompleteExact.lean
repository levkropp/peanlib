import PartrecEvalSoundExact
import Lean.Util.CollectAxioms
namespace Peanlib.SemanticUpgrade.PartrecEvalComplete
open Peanlib.PartrecEval Peanlib.SemanticUpgrade.PartrecEvalSound Nat.Partrec.Code

theorem fuelLeft (k l n:Nat) : k ≤ k+l+n+1 :=
  Nat.le_trans (Nat.le_add_right k l) (Nat.le_trans (Nat.le_add_right (k+l) n) (Nat.le_succ _))
theorem fuelRight (k l n:Nat) : l ≤ k+l+n+1 :=
  Nat.le_trans (Nat.le_add_left l k) (Nat.le_trans (Nat.le_add_right (k+l) n) (Nat.le_succ _))
theorem fuelSingle (k n:Nat) : k ≤ k+n+1 := Nat.le_trans (Nat.le_add_right k n) (Nat.le_succ _)

theorem nativeCompleteTreeClean (cert:Combined) {c:Code} {n x:Nat} (h:x∈eval c n) : ∃ k,Exec k c n x := by
  induction c generalizing n x with
  | zero =>
    change ∃ h : True, 0=x at h
    obtain ⟨_,e⟩ := h
    subst x
    exact ⟨n+1,Exec.zero (Nat.le_refl _)⟩
  | succ =>
    change ∃ h : True, n+1=x at h
    obtain ⟨_,e⟩ := h
    subst x
    exact ⟨n+1,Exec.succ (Nat.le_refl _)⟩
  | left =>
    change ∃ h : True, (Nat.unpair n).1=x at h
    obtain ⟨_,e⟩ := h
    subst x
    exact ⟨n+1,Exec.left (Nat.le_refl _) (unpairInv cert n)⟩
  | right =>
    change ∃ h : True, (Nat.unpair n).2=x at h
    obtain ⟨_,e⟩ := h
    subst x
    exact ⟨n+1,Exec.right (Nat.le_refl _) (unpairInv cert n)⟩
  | pair a b ia ib =>
    apply (pairNative _ _ _ _).mp at h
    obtain ⟨y,hy,z,hz,rfl⟩:=h
    obtain ⟨k,f⟩:=ia hy
    obtain ⟨l,g⟩:=ib hz
    exact ⟨k+l+n+1,Exec.pair (Nat.le_add_left n (k+l)) (liftExec cert (fuelLeft k l n) f) (liftExec cert (fuelRight k l n) g)⟩
  | comp a b ia ib =>
    apply (compNative _ _ _ _).mp at h
    obtain ⟨y,hy,hx⟩:=h
    obtain ⟨k,f⟩:=ib hy
    obtain ⟨l,g⟩:=ia hx
    exact ⟨k+l+n+1,Exec.comp (Nat.le_add_left n (k+l)) (liftExec cert (fuelLeft k l n) f) (liftExec cert (fuelRight k l n) g)⟩
  | prec a b ia ib =>
    have aux (u m x:Nat) (hx:x∈eval (.prec a b) (Nat.pair u m)) : ∃ k,Exec k (.prec a b) (Nat.pair u m) x := by
      induction m generalizing x with
      | zero=>
        rw [prec0Clean (pairInv cert)] at hx
        obtain ⟨k,f⟩:=ia hx
        let p := Nat.pair u 0
        exact ⟨k+p+1,Exec.prec0 (Nat.le_add_left p k) rfl (liftExec cert (fuelSingle k p) f)⟩
      | succ m ih=>
        rw [precSClean (pairInv cert)] at hx
        obtain ⟨y,hy,hx⟩:=Part.mem_bind_iff.mp hx
        obtain ⟨k,f⟩:=ih y hy
        obtain ⟨l,g⟩:=ib hx
        let p := Nat.pair u (m+1)
        exact ⟨k+l+p+1,Exec.precS (Nat.le_add_left p (k+l)) rfl (liftExec cert (Nat.le_trans (Nat.le_add_right k l) (Nat.le_add_right (k+l) p)) f) (liftExec cert (fuelRight k l p) g)⟩
    rw [←unpairInv cert n] at h ⊢
    exact aux _ _ _ h
  | rfind' a ia =>
    have aux (u j m:Nat)
      (hit:0∈eval a (Nat.pair u (j+m)))
      (prior:∀ {i},i<j→∃ z,z∈eval a (Nat.pair u (i+m)) ∧ z≠0) :
      ∃ k,Exec k (.rfind' a) (Nat.pair u m) (j+m) := by
      induction j generalizing m with
      | zero=>
        rw [Nat.zero_add] at hit ⊢
        obtain ⟨k,f⟩:=ia hit
        let p := Nat.pair u m
        exact ⟨k+p+1,Exec.find0 (Nat.le_add_left p k) rfl (liftExec cert (fuelSingle k p) f)⟩
      | succ j ih=>
        obtain ⟨z,hz,hz0⟩:=prior (Nat.zero_lt_succ j)
        rw [Nat.zero_add] at hz
        obtain ⟨k,f⟩:=ia hz
        have shifted : 0∈eval a (Nat.pair u (j+(m+1))) := by rw [addShift]; exact hit
        have before {i:Nat} (hi:i<j) : ∃ z,z∈eval a (Nat.pair u (i+(m+1))) ∧ z≠0 := by
          rw [addShift]
          exact prior (Nat.succ_lt_succ hi)
        obtain ⟨l,g⟩:=ih (m+1) shifted before
        rw [←addShift j m]
        let p := Nat.pair u m
        exact ⟨k+l+p+1,Exec.findS (Nat.le_add_left p (k+l)) rfl (liftExec cert (fuelLeft k l p) f) hz0 (liftExec cert (Nat.le_trans (Nat.le_add_left l k) (Nat.le_add_right (k+l) p)) g)⟩
    rw [←unpairInv cert n] at h ⊢
    apply (findNative (pairInv cert) _ _ _ _).mp at h
    obtain ⟨j,⟨hit,prior⟩,rfl⟩:=h
    exact aux _ j _ hit prior

theorem exact : ∀ {c:Code} {n x:Nat}, x∈eval c n ↔ ∃ k,evalCF k c n=some x := by
  intro c n x
  constructor
  · intro h
    let cert := oldCert
    obtain ⟨k,t⟩ := nativeCompleteTreeClean cert h
    exact ⟨k,execSound (pairInv cert) (unpairInv cert) t⟩
  · rintro ⟨k,h⟩
    exact Peanlib.SemanticUpgrade.PartrecEvalSound.exact h

#print axioms fuelLeft
#print axioms fuelRight
#print axioms fuelSingle
#print axioms nativeCompleteTreeClean
#print axioms exact
end Peanlib.SemanticUpgrade.PartrecEvalComplete