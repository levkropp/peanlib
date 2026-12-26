namespace Peanlib.ScopeListSum

def llXOmegaB (q:Nat) : LucasLehmer.X q := (llZCast q 2,llZNeg q (llZOne q))
abbrev LLXOmegaInvLaw := ∀ q d r s,NLe 2 q→LLSub q 1 d→RGraphPA (4+3*d) q r→RGraphPA (2*d+2) q s→NPair (r=1) (s=0)

theorem llZNegOneVal (small:LLSmallRem) (m:Nat) (h:2≤m+1) : (llZNeg (m+1) (llZOne (m+1))).val=m+1-1 := by
  change ((m+1)-(1%(m+1)))%(m+1)=_
  have e:=llSmallRemValue small 1 (m+1) h
  rw [e]
  exact llSmallRemValue small _ _ (Nat.lt_succ_self m)

abbrev llXExprOmegaB : LLPairExpr := (.lit 2,.atom 0)

theorem llXOmegaInvValue (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (law:LLXOmegaInvLaw) (q:Nat) : llXMul q (llXOmega q) (llXOmegaB q)=llXOne q := by
  cases q with
  | zero=>rfl
  | succ m=>
    cases m with
    | zero=>rfl
    | succ m=>
      let q:=m+2
      let env:=fun _ : Nat=>llZNeg q (llZOne q)
      have hq:2≤q:=Nat.le_add_left 2 m
      have neg:=llZNegOneVal small (m+1) hq
      let f:=fun i=>(env i).val
      have e1:=llEvalNatMod ad mu small (m+1) env (llXExprMul llXExprOmega llXExprOmegaB).1
      have e2:=llEvalNatMod ad mu small (m+1) env (llXExprMul llXExprOmega llXExprOmegaB).2
      change (llXMul q (llXOmega q) (llXOmegaB q)).1.val=(4+3*(env 0).val)%q at e1
      change (llXMul q (llXOmega q) (llXOmegaB q)).2.val=(2*(env 0).val+2)%q at e2
      change (env 0).val=q-1 at neg
      rw [neg] at e1 e2
      have pa:=law q (q-1) _ _ ((nLeIff _ _).mpr hq) (llSubWitness q 1) (remGraphPA (4+3*(q-1)) q) (remGraphPA (2*(q-1)+2) q)
      have h1:(4+3*(q-1))%q=1 := by apply Decidable.byContradiction; intro bad; exact pa (fun a _=>bad a)
      have h2:(2*(q-1)+2)%q=0 := by apply Decidable.byContradiction; intro bad; exact pa (fun _ a=>bad a)
      apply llXProdEq
      · apply llFinExt
        change (llXMul q (llXOmega q) (llXOmegaB q)).1.val=1%q
        exact e1.trans (h1.trans (llSmallRemValue small 1 q hq).symm)
      · apply llFinExt
        exact e2.trans h2

theorem llXOmegaBInvValue (ad:LLXModAdd) (mu:LLXModMul) (small:LLSmallRem) (law:LLXOmegaInvLaw) (q:Nat) : llXMul q (llXOmegaB q) (llXOmega q)=llXOne q := by
  cases q with
  | zero=>rfl
  | succ m=>
    cases m with
    | zero=>rfl
    | succ m=>
      let q:=m+2
      let env:=fun _ : Nat=>llZNeg q (llZOne q)
      have hq:2≤q:=Nat.le_add_left 2 m
      have neg:=llZNegOneVal small (m+1) hq
      have e1:=llEvalNatMod ad mu small (m+1) env (llXExprMul llXExprOmegaB llXExprOmega).1
      have e2:=llEvalNatMod ad mu small (m+1) env (llXExprMul llXExprOmegaB llXExprOmega).2
      change (llXMul q (llXOmegaB q) (llXOmega q)).1.val=(4+3*(env 0).val*1)%q at e1
      change (llXMul q (llXOmegaB q) (llXOmega q)).2.val=(2+(env 0).val*2)%q at e2
      change (env 0).val=q-1 at neg
      rw [neg,Nat.mul_one] at e1
      rw [neg,Nat.mul_comm (q-1) 2,Nat.add_comm 2 (2*(q-1))] at e2
      have pa:=law q (q-1) _ _ ((nLeIff _ _).mpr hq) (llSubWitness q 1) (remGraphPA (4+3*(q-1)) q) (remGraphPA (2*(q-1)+2) q)
      have h1:(4+3*(q-1))%q=1 := by apply Decidable.byContradiction; intro bad; exact pa (fun a _=>bad a)
      have h2:(2*(q-1)+2)%q=0 := by apply Decidable.byContradiction; intro bad; exact pa (fun _ a=>bad a)
      apply llXProdEq
      · apply llFinExt
        change (llXMul q (llXOmegaB q) (llXOmega q)).1.val=1%q
        exact e1.trans (h1.trans (llSmallRemValue small 1 q hq).symm)
      · apply llFinExt
        exact e2.trans h2
end Peanlib.ScopeListSum
