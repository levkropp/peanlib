namespace Peanlib.PartrecEval
open Nat.Partrec.Code
theorem liftExec (cert:Combined) {k h:Nat} {a:Code} {n x:Nat} (leq:k≤h) (t:Exec k a n x) : Exec h a n x :=
  execComplete (pairInv cert) (unpairInv cert) ⟨h,a⟩ n x (monoPA cert leq (execSound (pairInv cert) (unpairInv cert) t))

theorem nativeCompleteTree (cert:Combined) {c:Code} {n x:Nat} (h:x∈eval c n) : ∃ k,Exec k c n x := by
  induction c generalizing n x with
  | zero =>
    have e:x=0:=by simpa [eval,pure,PFun.pure] using h
    subst x
    exact ⟨n+1,Exec.zero (Nat.le_refl _)⟩
  | succ =>
    have e:x=n+1:=by simpa [eval,pure,PFun.pure] using h
    subst x
    exact ⟨n+1,Exec.succ (Nat.le_refl _)⟩
  | left =>
    have e:x=(Nat.unpair n).1:=by simpa [eval,pure,PFun.pure] using h
    subst x
    exact ⟨n+1,Exec.left (Nat.le_refl _) (unpairInv cert n)⟩
  | right =>
    have e:x=(Nat.unpair n).2:=by simpa [eval,pure,PFun.pure] using h
    subst x
    exact ⟨n+1,Exec.right (Nat.le_refl _) (unpairInv cert n)⟩
  | pair a b ia ib =>
    apply (pairNative _ _ _ _).mp at h
    obtain ⟨y,hy,z,hz,rfl⟩:=h
    obtain ⟨k,f⟩:=ia hy
    obtain ⟨l,g⟩:=ib hz
    exact ⟨k+l+n+1,Exec.pair (by omega) (liftExec cert (by omega) f) (liftExec cert (by omega) g)⟩
  | comp a b ia ib =>
    apply (compNative _ _ _ _).mp at h
    obtain ⟨y,hy,hx⟩:=h
    obtain ⟨k,f⟩:=ib hy
    obtain ⟨l,g⟩:=ia hx
    exact ⟨k+l+n+1,Exec.comp (by omega) (liftExec cert (by omega) f) (liftExec cert (by omega) g)⟩
  | prec a b ia ib =>
    have aux (u m x:Nat) (hx:x∈eval (.prec a b) (Nat.pair u m)) : ∃ k,Exec k (.prec a b) (Nat.pair u m) x := by
      induction m generalizing x with
      | zero=>
        rw [eval_prec_zero] at hx
        obtain ⟨k,f⟩:=ia hx
        exact ⟨k+Nat.pair u 0+1,Exec.prec0 (by omega) rfl (liftExec cert (by omega) f)⟩
      | succ m ih=>
        rw [eval_prec_succ] at hx
        obtain ⟨y,hy,hx⟩:=Part.mem_bind_iff.mp hx
        obtain ⟨k,f⟩:=ih y hy
        obtain ⟨l,g⟩:=ib hx
        exact ⟨k+l+Nat.pair u (m+1)+1,Exec.precS (by omega) rfl (liftExec cert (by omega) f) (liftExec cert (by omega) g)⟩
    rw [←unpairInv cert n] at h ⊢
    exact aux _ _ _ h
  | rfind' a ia =>
    have aux (u j m:Nat)
      (hit:0∈eval a (Nat.pair u (j+m)))
      (prior:∀ {i},i<j→∃ z,z∈eval a (Nat.pair u (i+m)) ∧ z≠0) :
      ∃ k,Exec k (.rfind' a) (Nat.pair u m) (j+m) := by
      induction j generalizing m with
      | zero=>
        simp only [Nat.zero_add] at hit ⊢
        obtain ⟨k,f⟩:=ia hit
        exact ⟨k+Nat.pair u m+1,Exec.find0 (by omega) rfl (liftExec cert (by omega) f)⟩
      | succ j ih=>
        obtain ⟨z,hz,hz0⟩:=prior (Nat.zero_lt_succ j)
        simp only [Nat.zero_add] at hz
        obtain ⟨k,f⟩:=ia hz
        have shifted : 0∈eval a (Nat.pair u (j+(m+1))) := by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hit
        have before {i:Nat} (hi:i<j) : ∃ z,z∈eval a (Nat.pair u (i+(m+1))) ∧ z≠0 := by
          simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using prior (Nat.succ_lt_succ hi)
        obtain ⟨l,g⟩:=ih (m+1) shifted before
        have e:j+(m+1)=j+1+m:=by omega
        rw [←e]
        exact ⟨k+l+Nat.pair u m+1,Exec.findS (by omega) rfl (liftExec cert (by omega) f) hz0 (liftExec cert (by omega) g)⟩
    rw [←unpairInv cert n] at h ⊢
    apply (findNative (pairInv cert) _ _ _ _).mp at h
    obtain ⟨j,⟨hit,prior⟩,rfl⟩:=h
    have hit' : 0 ∈ eval a (Nat.pair (Nat.unpair n).1 (j+(Nat.unpair n).2)) := by simpa using hit
    have prior' {i:Nat} (hi:i<j) : ∃ z,z∈eval a (Nat.pair (Nat.unpair n).1 (i+(Nat.unpair n).2)) ∧ z≠0 := by simpa using prior hi
    exact aux _ j _ hit' prior'
end Peanlib.PartrecEval
