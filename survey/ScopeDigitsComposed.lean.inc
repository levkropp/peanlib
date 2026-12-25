namespace Peanlib.ScopeListSum

abbrev HornerBoundLaw := ∀ a c d e l p x y : Nat,
  Cell a c 0 0 → Cell d e 0 1 → Cell a c l x → Cell d e l y →
  Joint2Bound (hStep p) (fun x _=>x*p) a c d e l p → NLt x y

theorem hornerBoundValue (app : AppendLaw) (bound : HornerBoundLaw)
  (p : Nat) (l : List Nat) (hl : ∀ x ∈ l, x<p) :
    hornerNat p l < Nat.pow p l.length := by
  apply Decidable.byContradiction
  intro bad
  let f := hornerScan p l 0
  let g := fun i=>Nat.pow p i
  let δ := readNat l.reverse
  apply withTwoTables app l.length f g
  intro a c d e tf tg
  have step := joint2BoundLaw (F:=hStep p) (G:=fun x _=>x*p) (m:=p) (δ:=δ) tf tg
    (fun _ _=>rfl) (fun _ _=>rfl) (fun i hi=>hl _ (readReverseMem l i hi))
  have result := (nLtIff _ _).mp (bound a c d e l.length p (f l.length) (g l.length)
    (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step)
  exact bad (Eq.mp (congrArg (fun x=>x<Nat.pow p l.length) (hornerScanEnd p l)) result)

end Peanlib.ScopeListSum
