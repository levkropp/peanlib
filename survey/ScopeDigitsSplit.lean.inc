namespace Peanlib.ScopeListSum

abbrev PowerGraphPA (p n x : Nat) := NEx fun a => NEx fun c =>
  NPair (Cell a c 0 1)
    (NPair (∀ i y, NLt i n → Cell a c i y → Cell a c (i+1) (y*p)) (Cell a c n x))

abbrev PowerMonoLaw := ∀ p n m x y : Nat, NLt 0 p → NLe n m →
  PowerGraphPA p n x → PowerGraphPA p m y → NLe x y

theorem powGraphPA (app : AppendLaw) (p n : Nat) : PowerGraphPA p n (Nat.pow p n) := by
  intro no
  apply tableExists app (fun i=>Nat.pow p i) (n+1)
  intro a na
  apply na
  intro c tf
  apply no a
  intro nc
  apply nc c
  intro reject
  apply reject (firstCell tf)
  intro reject'
  have step : ∀ i x, NLt i n → Cell a c i x → Cell a c (i+1) (x*p) := by
    intro i x hi hx
    have il := (nLtIff _ _).mp hi
    have old := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
    have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
    exact Eq.mpr (congrArg (fun z=>Cell a c (i+1) (z*p)) (cellUnique hx (tf i old))) (tf (i+1) fresh)
  exact reject' step (lastCell tf)

theorem takeDropList (i : Nat) (l : List Nat) : l.take i ++ l.drop i=l := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons x l => exact congrArg (List.cons x) (ih l)

theorem takeLe (i : Nat) (l : List Nat) : (l.take i).length≤i := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    cases l with
    | nil => exact Nat.zero_le _
    | cons x l => exact Nat.succ_le_succ (ih l)

theorem takeExact (i : Nat) (l : List Nat) (h : i≤l.length) : (l.take i).length=i := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    cases l with
    | nil => exact False.elim (Nat.not_succ_le_zero _ h)
    | cons x l => exact congrArg Nat.succ (ih l (Nat.le_of_succ_le_succ h))

theorem dropNilLe (i : Nat) (l : List Nat) (h : l.length≤i) : l.drop i=[] := by
  induction i generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons x l => exact False.elim (Nat.not_succ_le_zero _ h)
  | succ i ih =>
    cases l with
    | nil => rfl
    | cons x l => exact ih l (Nat.le_of_succ_le_succ h)

theorem takeMem (i : Nat) (l : List Nat) {x : Nat} (h : x∈l.take i) : x∈l := by
  induction i generalizing l with
  | zero => cases h
  | succ i ih =>
    cases l with
    | nil => cases h
    | cons a l =>
      cases h with
      | head => exact List.Mem.head _
      | tail _ h => exact List.Mem.tail a (ih l h)

theorem appendNilClean (l : List Nat) : l++[]=l := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (List.cons x) ih

abbrev DigitSplitLaw := ∀ pow pref suff n q r : Nat, NLt pref pow →
    pref+pow*suff=n → QGraphPA n pow q → RGraphPA n pow r →
    NPair (q=suff) (r=pref)

theorem digitSplitValue (app : AppendLaw) (aff : AffineLaw) (bound : HornerBoundLaw)
    (mono : PowerMonoLaw) (split : DigitSplitLaw) (p i : Nat) (l : List Nat)
    (hp : 0<p) (hl : ∀ x∈l, x<p) :
    hornerNat p l / Nat.pow p i = hornerNat p (l.drop i) ∧
    hornerNat p l % Nat.pow p i = hornerNat p (l.take i) := by
  let pref := l.take i
  let suff := l.drop i
  let pow := Nat.pow p i
  have per : hornerNat p pref < Nat.pow p pref.length :=
    hornerBoundValue app bound p pref (fun _ h=>hl _ (takeMem i l h))
  have ple : Nat.pow p pref.length≤pow := (nLeIff _ _).mp
    (mono p pref.length i _ _ ((nLtIff _ _).mpr hp) ((nLeIff _ _).mpr (takeLe i l)) (powGraphPA app _ _) (powGraphPA app _ _))
  have lim : hornerNat p pref < pow := Nat.lt_of_lt_of_le per ple
  have a := affineValue app aff p pref suff
  have decom : hornerNat p pref+pow*hornerNat p suff=hornerNat p l := by
    cases Nat.le_total i l.length with
    | inl h =>
      have e : pref.length=i := takeExact i l h
      exact (Eq.mp (congrArg (fun t=>hornerNat p (pref++suff)=hornerNat p pref+Nat.pow p t*hornerNat p suff) e) a).symm.trans (congrArg (hornerNat p) (takeDropList i l))
    | inr h =>
      have e : suff=[] := dropNilLe i l h
      have eqs : pref++suff=pref := Eq.mpr (congrArg (fun r=>pref++r=pref) e) (appendNilClean pref)
      have eqn : pref=l := eqs.symm.trans (takeDropList i l)
      have e0 : hornerNat p suff=0 := congrArg (hornerNat p) e
      exact (Eq.mpr (congrArg (fun t=>hornerNat p pref+pow*t=hornerNat p pref) e0) ((congrArg (fun t=>hornerNat p pref+t) (Nat.mul_zero pow)).trans (Nat.add_zero _))).trans (congrArg (hornerNat p) eqn)
  apply Decidable.byContradiction
  intro bad
  apply split pow (hornerNat p pref) (hornerNat p suff) (hornerNat p l) (hornerNat p l/pow) (hornerNat p l%pow) ((nLtIff _ _).mpr lim) decom (quotGraphPA _ _) (remGraphPA _ _)
  intro a b
  exact bad ⟨a,b⟩

end Peanlib.ScopeListSum
