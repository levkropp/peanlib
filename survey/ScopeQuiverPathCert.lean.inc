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
