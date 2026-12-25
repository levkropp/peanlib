namespace Peanlib.ScopeListSum

theorem hornerInjectValue (app : AppendLaw) (aff : AffineLaw) (bound : HornerBoundLaw)
    (mono : PowerMonoLaw) (split : DigitSplitLaw) (b : Nat) (hb : 1<b)
    (l r : List Nat) (hlen : l.length=r.length)
    (hl : ∀ x∈l, x<b) (hr : ∀ x∈r, x<b) (h : hornerNat b l=hornerNat b r) : l=r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons y r => exact False.elim (Nat.noConfusion hlen)
  | cons x l ih =>
    cases r with
    | nil => exact False.elim (Nat.noConfusion hlen)
    | cons y r =>
      have bp : 0<b := Nat.lt_trans (Nat.zero_lt_succ _) hb
      have a := digitSplitValue app aff bound mono split b 1 (x::l) bp hl
      have c := digitSplitValue app aff bound mono split b 1 (y::r) bp hr
      have ex := (hornerSingleton b x).symm.trans (a.2.symm.trans ((congrArg (fun t=>t%Nat.pow b 1) h).trans
        (c.2.trans (hornerSingleton b y))))
      have et := a.1.symm.trans ((congrArg (fun t=>t/Nat.pow b 1) h).trans c.1)
      exact congrArg₂ List.cons ex (ih r (Nat.succ.inj hlen) (fun t ht=>hl t (List.Mem.tail x ht))
        (fun t ht=>hr t (List.Mem.tail y ht)) et)

end Peanlib.ScopeListSum
