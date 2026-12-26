namespace Peanlib.OrdnodeRaised
open Ordnode Peanlib.Compare
abbrev Cert := type_of% Replay.exportedNegative

theorem leReflPA (c:Cert) (n:Nat) : n≤n := (nleIff _ _).mp (fun no=>c (fun law _=>law n no))
theorem leSuccPA (c:Cert) (n:Nat) : n≤n+1 := (nleIff _ _).mp (fun no=>c (fun _ rest=>rest (fun law _=>law n no)))
theorem uniqueSuccPA (c:Cert) {n m:Nat} (h:n<m) (g:m≤n+1) : m=n+1 :=
  Decidable.byContradiction (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law n m ((nltIff _ _).mpr h) ((nleIff _ _).mpr g))))))
theorem raisedIffPA (c:Cert) (n m:Nat) : Ordnode.Raised n m↔n≤m∧m≤n+1 := by
  constructor
  · intro h;rcases h with h|h
    · rw [h];exact ⟨leReflPA c n,leSuccPA c n⟩
    · rw [h];exact ⟨leSuccPA c n,leReflPA c (n+1)⟩
  · rintro ⟨h,g⟩;by_cases e:m=n
    · exact Or.inl e
    · exact Or.inr (uniqueSuccPA c (Nat.lt_of_le_of_ne h (fun en=>e en.symm)) g)
theorem shiftLeftPA (c:Cert) (k n m:Nat) (h:m=n+1) : k+m=(k+n)+1 :=
  Decidable.byContradiction (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law k n m h))))))
theorem shiftRightPA (c:Cert) (k n m:Nat) (h:m=n+1) : m+k=(n+k)+1 :=
  Decidable.byContradiction (fun no=>c (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun _ rest=>rest (fun law _=>no (law k n m h)))))))
theorem raiseLeftPA (c:Cert) (k:Nat) {n m:Nat} (h:Raised n m) : Raised (k+n) (k+m) := h.elim (fun e=>Or.inl (congrArg (k+·) e)) (fun e=>Or.inr (shiftLeftPA c k n m e))
theorem raiseRightPA (c:Cert) (k:Nat) {n m:Nat} (h:Raised n m) : Raised (n+k) (m+k) := h.elim (fun e=>Or.inl (congrArg (·+k) e)) (fun e=>Or.inr (shiftRightPA c k n m e))
theorem raiseNodePA (c:Cert) {α:Type u} {l r₁ r₂:Ordnode α} {x₁ x₂:α} (h:Raised r₁.size r₂.size) : Raised (Ordnode.node' l x₁ r₁).size (Ordnode.node' l x₂ r₂).size :=
  raiseRightPA c 1 (raiseLeftPA c l.size h)
theorem leNextPA (c:Cert) {n m:Nat} (h:n≤m):n≤m+1 := (nleIff _ _).mp (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun law _=>law n m ((nleIff _ _).mpr h) no)))))))
theorem distBoundPA (c:Cert) (n m k:Nat) (h:m≤n+k) (g:n≤m+k) : Nat.dist n m≤k := by
  change delta n m≤k
  exact (nleIff _ _).mp (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ law=>law n m (delta n m) k ((distIff _ _ _).mpr rfl) ((nleIff _ _).mpr h) ((nleIff _ _).mpr g) no)))))))
theorem raisedDistPA (c:Cert) {n m:Nat} (h:Raised n m) : Nat.dist n m≤1 :=
  let H:=(raisedIffPA c n m).mp h
  distBoundPA c n m 1 H.2 (leNextPA c H.1)
theorem raisedDistRevPA (c:Cert) {n m:Nat} (h:Raised n m) : Nat.dist m n≤1 :=
  let H:=(raisedIffPA c n m).mp h
  distBoundPA c m n 1 (leNextPA c H.1) H.2
end Peanlib.OrdnodeRaised
