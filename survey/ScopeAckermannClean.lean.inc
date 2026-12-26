namespace Peanlib.AckermannClean
abbrev Args := PSigma fun _:Nat=>Nat
@[instance_reducible] def ackWF : WellFoundedRelation Args :=
  invImage (fun x=>PSigma.casesOn x fun a b=>(a,b)) Prod.instWellFoundedRelation
def step (p:Args) (rec:∀ q:Args,ackWF.rel q p→Nat) : Nat :=
  PSigma.casesOn (motive := fun p=> (∀ q:Args,ackWF.rel q p→Nat)→Nat) p
    (fun a b IH=>
      (match (motive:=(a b:Nat)→(∀ q:Args,ackWF.rel q ⟨a,b⟩→Nat)→Nat) a,b with
      | 0,n=>fun _=>n+1
      | m+1,0=>fun f=>f ⟨m,1⟩ (Prod.Lex.left 1 0 (Nat.lt_succ_self m))
      | m+1,n+1=>fun f=>
        f ⟨m,f ⟨m+1,n⟩ (Prod.Lex.right (m+1) (Nat.lt_succ_self n))⟩
          (Prod.Lex.left _ (n+1) (Nat.lt_succ_self m))) IH) rec
def ackUnary (p:Args) : Nat := ackWF.wf.fix step p
def ackCF (m n:Nat) : Nat := ackUnary ⟨m,n⟩
theorem ackZeroCF (n:Nat) : ackCF 0 n=n+1 := by unfold ackCF ackUnary;rw [WellFounded.fix_eq];rfl
theorem ackSuccZeroCF (m:Nat) : ackCF (m+1) 0=ackCF m 1 := by unfold ackCF ackUnary;rw [WellFounded.fix_eq];rfl
theorem ackSuccSuccCF (m n:Nat) : ackCF (m+1) (n+1)=ackCF m (ackCF (m+1) n) := by unfold ackCF ackUnary;rw [WellFounded.fix_eq];rfl
end Peanlib.AckermannClean
