namespace Peanlib.ScopeListSum

abbrev MulDigitLaw := ∀ b m q r : Nat, NLt 0 b → QGraphPA (b*m) b q → RGraphPA (b*m) b r →
  NPair (q=m) (r=0)

theorem digitMulValue (claim : MulDigitLaw) (b m : Nat) (hb : 1<b) (hm : 0<m) :
    cleanDigits b (b*m)=0::cleanDigits b m := by
  have bp : 0<b := Nat.lt_trans (Nat.zero_lt_succ _) hb
  have p : (b*m)/b=m ∧ (b*m)%b=0 := by
    apply Decidable.byContradiction
    intro bad
    apply claim b m _ _ ((nLtIff _ _).mpr bp) (quotGraphPA _ _) (remGraphPA _ _)
    intro q r
    exact bad ⟨q,r⟩
  exact (cleanDigitsStepEq hb (Nat.mul_pos bp hm)).trans (congrArg₂ List.cons p.2 (congrArg (cleanDigits b) p.1))

def mulScan (b m : Nat) : Nat → Nat
  | 0 => m
  | i+1 => b*mulScan b m i

theorem mulScanPos (b m i : Nat) (hb : 0<b) (hm : 0<m) : 0<mulScan b m i := by
  induction i with
  | zero => exact hm
  | succ i ih => exact Nat.mul_pos hb ih

theorem mulScanDigits (claim : MulDigitLaw) (b m i : Nat) (hb : 1<b) (hm : 0<m) :
    cleanDigits b (mulScan b m i)=List.replicate i 0++cleanDigits b m := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (digitMulValue claim b (mulScan b m i) hb (mulScanPos b m i (Nat.lt_trans (Nat.zero_lt_succ _) hb) hm)).trans (congrArg (List.cons 0) ih)

abbrev MulPowerTraceLaw := ∀ a c d e l b m x y : Nat,
  Cell a c 0 m → Cell d e 0 1 → Cell a c l x → Cell d e l y →
  Joint2 (fun x z=>b*x+z*m) (fun y z=>y*b+z) a c d e l → x=y*m

theorem mulScanPower (app : AppendLaw) (trace : MulPowerTraceLaw) (b m k : Nat) :
    mulScan b m k=Nat.pow b k*m := by
  apply Decidable.byContradiction
  intro bad
  let f := mulScan b m
  let g := fun i=>Nat.pow b i
  apply withTwoTables app k f g
  intro a c d e tf tg
  have step := joint2Law (F:=fun x z=>b*x+z*m) (G:=fun y z=>y*b+z) (δ:=fun _=>0)
    tf tg (fun i _=>(congrArg (fun z=>b*f i+z) (Nat.zero_mul m)).symm) (fun _ _=>rfl)
  exact bad (trace a c d e k b m (f k) (g k) (firstCell tf) (firstCell tg) (lastCell tf) (lastCell tg) step)

end Peanlib.ScopeListSum
