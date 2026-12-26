namespace Peanlib.AckermannBounds
open Peanlib.AckermannGraph Peanlib.AckermannClean
abbrev Bounds :=
  NP (∀ m n z,Graph m n z→NL (m+n) z)
    (NP (∀ m n x y,Graph m n x→Graph m (n+1) y→NL x y)
      (NP (∀ m j i x y,NL i j→Graph m i x→Graph m j y→NL x y)
        (NP (∀ m n x y,Graph m n x→Graph (m+1) n y→NL x y)
          (NP (∀ n j i x y,NL i j→Graph i n x→Graph j n y→NL x y)
            (NP (∀ n z,Graph 1 n z→z=n+2)
              (∀ n z,Graph 2 n z→z=2*n+3))))))
abbrev C := type_of% Replay.exportedNegative
theorem totalCert (c:C) : Peanlib.AckermannGraph.Cert := fun h=>c (fun a _=>a h)
theorem boundsCert (c:C) : Bounds := fun h=>c (fun _ b=>b h)
theorem nlOfLt {a b:Nat} (h:a<b) : NL a b := fun no=>let ⟨k,e⟩:=Nat.le.dest h;no k e
theorem ltOfNL {a b:Nat} (h:NL a b) : a<b := Decidable.byContradiction (fun no=>h (fun _k e=>no (Nat.le.intro e)))
theorem lowerPA (c:C) (m n:Nat) : m+n<ackCF m n := by
  apply Decidable.byContradiction
  intro no
  exact boundsCert c (fun a _=>no (ltOfNL (a m n _ (graphNativePA (totalCert c) m n))))
theorem strictRightPA (c:C) (m:Nat) : StrictMono (ackCF m) := by
  intro i j hij
  apply Decidable.byContradiction
  intro no
  exact boundsCert c (fun _ r=>r (fun _ r=>r (fun a _=>no (ltOfNL (a m j i _ _ (nlOfLt hij) (graphNativePA (totalCert c) m i) (graphNativePA (totalCert c) m j))))))
theorem strictLeftPA (c:C) (n:Nat) : StrictMono (fun m=>ackCF m n) := by
  intro i j hij
  apply Decidable.byContradiction
  intro no
  exact boundsCert c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun a _=>no (ltOfNL (a n j i _ _ (nlOfLt hij) (graphNativePA (totalCert c) i n) (graphNativePA (totalCert c) j n))))))))
theorem onePA (c:C) (n:Nat) : ackCF 1 n=n+2 :=
  Decidable.byContradiction (fun no=>boundsCert c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun a _=>no (a n _ (graphNativePA (totalCert c) 1 n)))))))))
theorem twoPA (c:C) (n:Nat) : ackCF 2 n=2*n+3 :=
  Decidable.byContradiction (fun no=>boundsCert c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ a=>no (a n _ (graphNativePA (totalCert c) 2 n)))))))))
theorem monoCF {f:Nat→Nat} (h:StrictMono f) : Monotone f := by
  intro i j e
  by_cases eq:i=j
  · exact Nat.le_of_eq (congrArg f eq)
  · exact Nat.le_of_lt (h (Nat.lt_of_le_of_ne e eq))
theorem ltIffCF {f:Nat→Nat} (h:StrictMono f) (i j:Nat) : f i<f j↔i<j := by
  refine ⟨?_,fun e=>h e⟩
  intro he
  apply Decidable.byContradiction
  intro no
  exact (Nat.not_le_of_gt he) (monoCF h (Nat.le_of_not_gt no))
theorem leIffCF {f:Nat→Nat} (h:StrictMono f) (i j:Nat) : f i≤f j↔i≤j := by
  refine ⟨?_,fun e=>monoCF h e⟩
  intro he
  apply Decidable.byContradiction
  intro no
  exact (Nat.not_le_of_gt (h (Nat.lt_of_not_ge no))) he
theorem eqIffCF {f:Nat→Nat} (h:StrictMono f) (i j:Nat) : f i=f j↔i=j :=
  ⟨fun e=>Nat.le_antisymm ((leIffCF h i j).mp (Nat.le_of_eq e)) ((leIffCF h j i).mp (Nat.le_of_eq e.symm)),congrArg f⟩
theorem injCF {f:Nat→Nat} (h:StrictMono f) : Function.Injective f := fun {_ _} e=>(eqIffCF h _ _).mp e
theorem maxCF {f:Nat→Nat} (h:StrictMono f) (i j:Nat) : f (max i j)=max (f i) (f j) := by
  rw [Nat.max_def,Nat.max_def]
  by_cases e:i≤j
  · rw [if_pos e,if_pos (monoCF h e)]
  · rw [if_neg e,if_neg (fun he=>e ((leIffCF h i j).mp he))]
theorem posPA (c:C) (m n:Nat) : 0<ackCF m n := Nat.lt_of_le_of_lt (Nat.zero_le _) (lowerPA c m n)
theorem oneLtLeftPA (c:C) (m n:Nat) : 1<ackCF (m+1) n := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le m)) (Nat.le_add_right (m+1) n)) (lowerPA c (m+1) n)
theorem oneLtRightPA (c:C) (m n:Nat) : 1<ackCF m (n+1) := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le n)) (Nat.le_add_left (n+1) m)) (lowerPA c m (n+1))
theorem monoBothPA (c:C) {m p n k:Nat} (hm:m≤p) (hn:n≤k) : ackCF m n≤ackCF p k :=
  Nat.le_trans (monoCF (strictLeftPA c n) hm) (monoCF (strictRightPA c p) hn)
theorem rightSuccLeLeftSuccPA (c:C) (m n:Nat) : ackCF m (n+1)≤ackCF (m+1) n := by
  cases n with
  | zero=>rw [ackSuccZeroPA (totalCert c)]
  | succ n=>
    rw [ackSuccSuccPA (totalCert c)]
    apply monoCF (strictRightPA c m)
    have h:n+1≤(m+1)+n:=by rw [Nat.succ_add];exact Nat.succ_le_succ (Nat.le_add_left n m)
    exact Nat.le_trans (Nat.succ_le_succ h) (lowerPA c (m+1) n)
end Peanlib.AckermannBounds
