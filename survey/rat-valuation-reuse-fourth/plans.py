# (Actual source declaration, existing exact PA receipt anchor, normalized theorem, proof)
plans=[
("padicValInt.zero","padicValNat.zero","∀ {p : Nat}, I p 0 = 0","fun {p} => Peanlib.Structural.original p"),
("padicValInt.one","padicValNat.one","∀ {p : Nat}, I p 1 = 0","fun {p} => Peanlib.Structural.original p"),
("padicValInt.self","padicValNat_base","∀ {p : Nat}, 1 < p → I p (Int.ofNat p) = 1","fun {p} h => Peanlib.Structural.original p h"),
("padicValInt.eq_zero_iff","padicValNat.eq_zero_iff","∀ {p : Nat} {z : Int}, I p z = 0 ↔ p = 1 ∨ z = 0 ∨ ¬ (Int.ofNat p) ∣ z",'''by
  intro p z
  have h := Peanlib.Structural.original p z.natAbs
  constructor
  · intro e
    cases h.mp e with
    | inl e => exact .inl e
    | inr e =>
      cases e with
      | inl q => exact .inr (.inl ((absZero z).mp q))
      | inr q => exact .inr (.inr (fun d => q ((dvdAbs p z).mp d)))
  · intro e
    apply h.mpr
    cases e with
    | inl e => exact .inl e
    | inr e =>
      cases e with
      | inl q => exact .inr (.inl ((absZero z).mpr q))
      | inr q => exact .inr (.inr (fun d => q ((dvdAbs p z).mpr d)))'''),
("padicValInt.eq_zero_of_not_dvd","padicValNat.eq_zero_of_not_dvd","∀ {p : Nat} {z : Int}, ¬ (Int.ofNat p) ∣ z → I p z = 0",'''by
  intro p z h
  exact Peanlib.Structural.original p z.natAbs (fun d => h ((dvdAbs p z).mpr d))'''),
("padicValInt.mul","padicValNat.mul","∀ {p : Nat} [_hp : Fact (Peanlib.MathlibView.prime p)] {a b : Int}, a ≠ 0 → b ≠ 0 → I p (a*b) = I p a + I p b",'''by
  intro p hp a b ha hb
  change V p (a*b).natAbs = V p a.natAbs + V p b.natAbs
  rw [absMul]
  exact Peanlib.Structural.original p a.natAbs b.natAbs ((Peanlib.MathlibView.primeIff p).mpr hp.out) (absNonzero ha) (absNonzero hb)'''),
("padicValInt_mul_eq_succ","padicValNat_base_mul","∀ {p : Nat} [_hp : Fact (Peanlib.MathlibView.prime p)] (a : Int), a ≠ 0 → I p (a * Int.ofNat p) = I p a + 1",'''by
  intro p hp a h
  change V p (a * Int.ofNat p).natAbs = V p a.natAbs + 1
  rw [absMul]
  change V p (a.natAbs*p) = V p a.natAbs + 1
  rw [Nat.mul_comm a.natAbs p]
  exact Peanlib.Structural.original p a.natAbs (Peanlib.MathlibView.lower p hp.out) (absNonzero h)'''),
("padicValInt_self","padicValNat_self","∀ {p : Nat} [_hp : Fact (Peanlib.MathlibView.prime p)], I p (Int.ofNat p) = 1",'''by
  intro p hp
  exact Peanlib.Structural.original p ((Peanlib.MathlibView.primeIff p).mpr hp.out)'''),
("padicValInt_dvd_iff","padicValNat_dvd_iff","∀ {p : Nat} [_hp : Fact (Peanlib.MathlibView.prime p)] (n : Nat) (a : Int), (Int.pow (Int.ofNat p) n) ∣ a ↔ a=0 ∨ n≤I p a",'''by
  intro p hp n a
  have h := Peanlib.Structural.original p n a.natAbs ((Peanlib.MathlibView.primeIff p).mpr hp.out)
  constructor
  · intro e
    exact (h.mp ((dvdPowAbs p n a).mp e)).elim (fun e => .inl ((absZero a).mp e)) Or.inr
  · intro e
    apply (dvdPowAbs p n a).mpr
    exact h.mpr (e.elim (fun e => .inl ((absZero a).mpr e)) Or.inr)'''),
("padicValInt_dvd_iff_of_ne_one","padicValNat_dvd_iff_of_ne_one","∀ {p : Nat}, p≠1 → ∀ (n : Nat) (a : Int), (Int.pow (Int.ofNat p) n) ∣ a ↔ a=0 ∨ n≤I p a",'''by
  intro p hp n a
  have h := Peanlib.Structural.original p n a.natAbs hp
  constructor
  · intro e
    exact (h.mp ((dvdPowAbs p n a).mp e)).elim (fun e => .inl ((absZero a).mp e)) Or.inr
  · intro e
    apply (dvdPowAbs p n a).mpr
    exact h.mpr (e.elim (fun e => .inl ((absZero a).mpr e)) Or.inr)'''),
("padicValInt_dvd","Nat.pow_padicValNat_mul_divMaxPow","∀ {p : Nat} (a : Int), (Int.pow (Int.ofNat p) (I p a)) ∣ a",'''by
  intro p a
  apply (dvdPowAbs p (I p a) a).mpr
  exact ⟨Peanlib.ValuationView.divMaxPow a.natAbs p, (Peanlib.Structural.original p a.natAbs).symm⟩'''),
("padicValRat.one","padicValNat.one","∀ {p : Nat}, R p (rint 1) = 0",'''by
  intro p
  change Int.ofNat (V p 1) - Int.ofNat (V p 1) = 0
  have h : V p 1 = 0 := Peanlib.Structural.original p
  rw [h]
  rfl'''),
("padicValRat.of_int","padicValNat.one","∀ {p : Nat} {z : Int}, R p (rint z) = Int.ofNat (I p z)",'''by
  intro p z
  change Int.ofNat (I p z) - Int.ofNat (V p 1) = Int.ofNat (I p z)
  have h : V p 1 = 0 := Peanlib.Structural.original p
  rw [h]
  exact intOfNatSubZero _'''),
("padicValRat.of_nat","padicValNat.one","∀ {p n : Nat}, R p (rnat n) = Int.ofNat (V p n)",'''by
  intro p n
  change Int.ofNat (V p n) - Int.ofNat (V p 1) = Int.ofNat (V p n)
  have h : V p 1 = 0 := Peanlib.Structural.original p
  rw [h]
  exact intOfNatSubZero _'''),
("padicValRat_of_nat","padicValNat.one","∀ {p : Nat} (n : Nat), Int.ofNat (V p n) = R p (rnat n)",'''by
  intro p n
  change Int.ofNat (V p n) = Int.ofNat (V p n) - Int.ofNat (V p 1)
  have h : V p 1 = 0 := Peanlib.Structural.original p
  rw [h]
  exact (intOfNatSubZero _).symm'''),
("zero_le_padicValRat_of_nat","padicValNat.one","∀ {p : Nat} (n : Nat), (0 : Int) ≤ R p (rnat n)",'''by
  intro p n
  change (0 : Int) ≤ Int.ofNat (V p n) - Int.ofNat (V p 1)
  have h : V p 1 = 0 := Peanlib.Structural.original p
  rw [h, intOfNatSubZero]
  exact Int.natCast_nonneg _''')
]
plans += [
("padicValInt.of_nat","Nat.fst_maxPowDvdDiv","∀ {p n : Nat}, I p (Int.ofNat n) = V p n","fun {p n} => Peanlib.Structural.original p n"),
("padicValRat.neg","Nat.fst_maxPowDvdDiv","∀ {p : Nat} (q : Rat), R p (Rat.neg q) = R p q",'''by
  intro p q
  have hn : V p (Int.neg q.num).natAbs = V p q.num.natAbs :=
    (congrArg (V p) (Int.natAbs_neg q.num)).trans (Peanlib.Structural.original p q.num.natAbs)
  have hd : V p q.den = V p q.den := Peanlib.Structural.original p q.den
  exact (congrArg (fun x : Nat => Int.ofNat x - Int.ofNat (V p q.den)) hn).trans
    (congrArg (fun y : Nat => Int.ofNat (V p q.num.natAbs) - Int.ofNat y) hd)'''),
("padicValRat_def","Nat.fst_maxPowDvdDiv","∀ (p : Nat) (q : Rat), R p q = Int.ofNat (I p q.num) - Int.ofNat (V p q.den)",'''by
  intro p q
  have hn : V p q.num.natAbs = V p q.num.natAbs := Peanlib.Structural.original p q.num.natAbs
  have hd : V p q.den = V p q.den := Peanlib.Structural.original p q.den
  exact (congrArg (fun x : Nat => Int.ofNat x - Int.ofNat (V p q.den)) hn).trans
    (congrArg (fun y : Nat => Int.ofNat (V p q.num.natAbs) - Int.ofNat y) hd)''')
]
