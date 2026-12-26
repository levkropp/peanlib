namespace Peanlib.AckermannGraph
open Peanlib.AckermannClean
abbrev NEx (P:Nat→Prop) := (∀ x,P x→False)→False
abbrev NP (P Q:Prop) := (P→Q→False)→False
abbrev NL (a b:Nat) := NEx (fun k=>a.succ+k=b)
abbrev Cell (a b i x:Nat) := NP (NL x (i.succ*b).succ) (NEx fun q=>a=q*(i.succ*b).succ+x)
abbrev Row (a b i m n z:Nat) := NP (Cell a b (3*i) m) (NP (Cell a b (3*i+1) n) (Cell a b (3*i+2) z))
abbrev Back (a b i m n z:Nat) := NEx fun j=>NP (NL j i) (Row a b j m n z)
abbrev PairStep (a b i m p k z:Nat) := NEx fun t=>NP (Back a b i m k t) (Back a b i p t z)
abbrev Rule (a b i m n z:Nat) := NP (m=0→z=n.succ)
  (NP (∀ p,m=p.succ→n=0→Back a b i p 1 z) (∀ p k,m=p.succ→n=k.succ→PairStep a b i m p k z))
abbrev Valid (a b N:Nat) := ∀ i m n z,NL i N→Row a b i m n z→Rule a b i m n z
abbrev Graph (m n z:Nat) := NEx fun a=>NEx fun b=>NEx fun N=>NP (Valid a b N.succ) (Row a b N m n z)
abbrev Cert := type_of% Replay.exportedNegative
theorem startPA (c:Cert) (n:Nat) : Graph 0 n (n+1) := fun h=>c (fun a _=>a n h)
theorem stepZeroPA (c:Cert) (m z:Nat) (g:Graph m 1 z) : Graph (m+1) 0 z := fun h=>c (fun _ r=>r (fun a _=>a m z g h))
theorem stepSuccPA (c:Cert) (m n t z:Nat) (g:Graph (m+1) n t) (h:Graph m t z) : Graph (m+1) (n+1) z :=
  fun no=>c (fun _ r=>r (fun _ r=>r (fun a _=>a m n t z g h no)))
theorem atZeroPA (c:Cert) (n z:Nat) (g:Graph 0 n z) : z=n+1 :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun a _=>no (a n z g))))))
theorem atSuccZeroPA (c:Cert) (m z:Nat) (g:Graph (m+1) 0 z) : Graph m 1 z :=
  fun h=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun a _=>a m z g h)))))
theorem atSuccSuccPA (c:Cert) (m n z:Nat) (g:Graph (m+1) (n+1) z) : NEx (fun t=>NP (Graph (m+1) n t) (Graph m t z)) :=
  fun h=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun a _=>a m n z g h))))))
theorem totalPA (c:Cert) (m n:Nat) : NEx (fun z=>Graph m n z) :=
  fun h=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun a _=>a m n h)))))))
theorem uniquePA (c:Cert) (m n x y:Nat) (gx:Graph m n x) (gy:Graph m n y) : x=y :=
  Decidable.byContradiction (fun no=>c (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ r=>r (fun _ a=>no (a m n x y gx gy)))))))))
theorem graphEqPA (c:Cert) (m n z:Nat) (g:Graph m n z) : ackCF m n=z := by
  induction m generalizing n z with
  | zero=>exact (ackZeroCF n).trans (atZeroPA c n z g).symm
  | succ m ihm=>
    induction n generalizing z with
    | zero=>exact (ackSuccZeroCF m).trans (ihm 1 z (atSuccZeroPA c m z g))
    | succ n ihn=>
      apply Decidable.byContradiction
      intro no
      exact atSuccSuccPA c m n z g (fun t ht=>ht (fun ha hb=>
        no ((ackSuccSuccCF m n).trans ((congrArg (ackCF m) (ihn t ha)).trans (ihm t z hb)))))
theorem graphNativePA (c:Cert) (m n:Nat) : Graph m n (ackCF m n) := by
  intro deny
  exact totalPA c m n (fun z g=>(show Graph m n (ackCF m n) from (graphEqPA c m n z g).symm ▸ g) deny)
theorem nativeGraphIffPA (c:Cert) (m n z:Nat) : Graph m n z↔ackCF m n=z :=
  ⟨graphEqPA c m n z,fun h=>h ▸ graphNativePA c m n⟩
theorem ackZeroPA (c:Cert) (n:Nat) : ackCF 0 n=n+1 :=
  uniquePA c 0 n _ _ (graphNativePA c 0 n) (startPA c n)
theorem ackSuccZeroPA (c:Cert) (m:Nat) : ackCF (m+1) 0=ackCF m 1 :=
  uniquePA c (m+1) 0 _ _ (graphNativePA c (m+1) 0) (stepZeroPA c m _ (graphNativePA c m 1))
theorem ackSuccSuccPA (c:Cert) (m n:Nat) : ackCF (m+1) (n+1)=ackCF m (ackCF (m+1) n) :=
  uniquePA c (m+1) (n+1) _ _ (graphNativePA c (m+1) (n+1))
    (stepSuccPA c m n _ _ (graphNativePA c (m+1) n) (graphNativePA c m (ackCF (m+1) n)))
end Peanlib.AckermannGraph
