namespace Peanlib.ScopeListSum

abbrev ReverseQuotientLaw := ∀ a c d e l b x y : Nat,
    Cell a c 0 0 → Cell d e 0 0 → Cell a c l x → Cell d e l y →
    QuotientReverseStep b a c d e l → x=y

abbrev UnaryDigitLaw := ∀ a c n x : Nat, Cell a c 0 0 → Cell a c n x →
    (∀ i y, NLt i n → Cell a c i y → Cell a c (i+1) (1+1*y)) → x=n

abbrev ZeroDigitLaw := ∀ x : Nat, x+0*0=x

theorem inverseValue (app : AppendLaw) (trace : ReverseQuotientLaw) (unary : UnaryDigitLaw)
    (zeroCase : ZeroDigitLaw) (b n : Nat) : hornerNat b (cleanDigits b n)=n := by
  apply Decidable.byContradiction
  intro bad
  cases b with
  | zero =>
    cases n with
    | zero => exact bad rfl
    | succ n => exact bad (zeroCase (n+1))
  | succ b =>
    cases b with
    | zero =>
      let l := List.replicate n 1
      let f := hornerScan 1 l 0
      apply tableExists app f (n+1)
      intro a no
      apply no
      intro c tf
      have ts := unaryStepLaw tf
      have result := unary a c n (f n) (firstCell tf) (lastCell tf) ts
      have p : f n=hornerNat 1 l := (congrArg f (lenReplicateNat n 1).symm).trans (hornerScanEnd 1 l)
      exact bad (p.symm.trans result)
    | succ b =>
      let p := b+2
      have hp : 2≤p := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le b))
      let l := cleanDigits p n
      let f := hornerScan p l 0
      let g := fun i=>quotientScan p n (l.length-i)
      apply withTwoTables app l.length f g
      intro a c d e tf tg
      have g0 : g 0=0 := quotientEnd p n hp
      have gn : g l.length=n := congrArg (quotientScan p n) (Nat.sub_self l.length)
      have st := firstCell tg
      have en := lastCell tg
      have res := trace a c d e l.length p (f l.length) (g l.length) (firstCell tf) (Eq.mp (congrArg (Cell d e 0) g0) st) (lastCell tf) en (reverseQuotientStepLaw p n hp a c d e tf tg)
      exact bad ((hornerScanEnd p l).symm.trans (res.trans gn))
end Peanlib.ScopeListSum
