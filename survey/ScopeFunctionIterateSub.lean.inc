namespace Peanlib.FunctionIterate
open Function Peanlib.Compare
universe u
abbrev SC := type_of% Replay.exportedNegative

theorem baseC (c:SC) : C := fun h=>c (fun b _=>b h)

theorem itSubAddPA (c:SC) {m n:Nat} (h:n≤m) : n+(m-n)=m :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun law _=>no (law m n (m-n) ((nsubIff _ _ _).mpr rfl) ((nleIff _ _).mpr h)))))

theorem itSubZeroPA (c:SC) {m n:Nat} (h:m≤n) : m-n=0 :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ law=>no (law m n (m-n) ((nsubIff _ _ _).mpr rfl) ((nleIff _ _).mpr h)))))

theorem itPredCompPA (c:SC) {α:Type u} (f:α→α) {n:Nat} (h:0<n) : f^[n.pred] ∘ f=f^[n] := by
  have e:1+n.pred=n:=itSubAddPA c h
  have e':n.pred+1=n:=(addComm (baseC c) n.pred 1).trans e
  exact (itAdd (baseC c) f n.pred 1).symm.trans (congrArg (Nat.iterate f) e')

theorem itCompPredPA (c:SC) {α:Type u} (f:α→α) {n:Nat} (h:0<n) : f ∘ f^[n.pred]=f^[n] := by
  have e:1+n.pred=n:=itSubAddPA c h
  exact (itAdd (baseC c) f 1 n.pred).symm.trans (congrArg (Nat.iterate f) e)

theorem itCancelPA (c:SC) {α:Type u} {f:α→α} {m n:Nat} {a:α} (hf:Function.Injective f) (ha:f^[m] a=f^[n] a) : f^[m-n] a=a := by
  rcases Nat.le_total m n with h|h
  · rw [itSubZeroPA c h];rfl
  · have e:(m-n)+n=m:=(addComm (baseC c) (m-n) n).trans (itSubAddPA c h)
    apply (itAddEq (baseC c) hf (m:=m-n) (n:=n) (a:=a)).mp
    rw [e];exact ha
end Peanlib.FunctionIterate
