namespace Peanlib.ScopeListSum

-- Clone only the natural-valued computational fields of the pointwise
-- arithmetic functions. The zero proof is constructive and proof-irrelevant.
abbrev afZeroNat : Zero Nat := ⟨0⟩
abbrev CleanAFNat := @ZeroHom Nat Nat afZeroNat afZeroNat

def cleanAFZeta : CleanAFNat := ⟨fun x=>if x=0 then 0 else 1,rfl⟩

def cleanAFPow (k : Nat) : CleanAFNat :=
  if h : k=0 then cleanAFZeta else ⟨fun x=>Nat.pow x k,by
    cases k with
    | zero => exact False.elim (h rfl)
    | succ k => rfl⟩

abbrev afZeta (n : Nat) := cleanAFZeta.toFun n
abbrev afPow (k n : Nat) := (cleanAFPow k).toFun n
abbrev ZetaGraph (n z : Nat) := NPair (n=0→z=0) (n≠0→z=1)
abbrev AFPowGraph (k n z : Nat) := NPair (k=0→ZetaGraph n z) (k≠0→Peanlib.Compare.nTrace (fun _ x=>x*n) k z)
abbrev AFPowTotal := ∀ a n : Nat,NEx (Peanlib.Compare.nTrace (fun _ x=>x*a) n)
abbrev AFPowOne := ∀ n : Nat,Peanlib.Compare.nTrace (fun _ x=>x*1) n 1
abbrev ZetaOne := ∀ n : Nat,n≠0→ZetaGraph n 1
abbrev ZetaZero := ∀ n : Nat,n=0→ZetaGraph n 0
abbrev ZetaMulLaw := ∀ m n x y z : Nat,ZetaGraph m x→ZetaGraph n y→ZetaGraph (m*n) z→z=x*y
abbrev AFPowMulLaw := ∀ k m n x y z : Nat,AFPowGraph k m x→AFPowGraph k n y→AFPowGraph k (m*n) z→z=x*y
abbrev ZetaSumLaw := ∀ a b L q : Nat,Cell a b 0 0→Cell a b L q→(∀ i x y : Nat,NLt i L→Cell a b i x→ZetaGraph (i+1) y→Cell a b (i+1) (x+y))→q=L

theorem zetaGraphValue (n : Nat) : ZetaGraph n (afZeta n) := by
  intro no
  apply no
  · intro h; subst n; rfl
  · intro h; exact if_neg h

theorem zetaGraphRead (n z : Nat) (h : ZetaGraph n z) : z=afZeta n := by
  apply Decidable.byContradiction
  intro bad
  apply h
  intro zero one
  by_cases e : n=0
  · exact bad ((zero e).trans (if_pos e).symm)
  · exact bad ((one e).trans (if_neg e).symm)

theorem afPowZeroValue (n : Nat) : afPow 0 n=afZeta n := rfl

theorem afPowNonzeroValue (k n : Nat) (h:k≠0) : afPow k n=Nat.pow n k := by
  change (cleanAFPow k).toFun n=Nat.pow n k
  unfold cleanAFPow
  rw [dif_neg h]

theorem afPowGraphValue (total : AFPowTotal) (k n : Nat) : AFPowGraph k n (afPow k n) := by
  intro no
  apply no
  · intro h; subst k; exact zetaGraphValue n
  · intro h; exact (Peanlib.Compare.nPowerIff total n k _).mpr (afPowNonzeroValue k n h)

theorem afPowApplyValue (k n : Nat) : afPow k n=if k=0∧n=0 then 0 else Nat.pow n k := by
  by_cases hk:k=0
  · subst k
    rw [afPowZeroValue]
    cases n with
    | zero => rfl
    | succ n => rfl
  · exact (afPowNonzeroValue k n hk).trans (if_neg (fun h=>hk h.1)).symm

theorem afPowOneValue (total : AFPowTotal) (one : AFPowOne) (k : Nat) : afPow k 1=1 := by
  by_cases e:k=0
  · subst k; rfl
  · exact (afPowNonzeroValue k 1 e).trans ((Peanlib.Compare.nPowerIff total 1 k 1).mp (one k)).symm

theorem azetaZeroValue (n : Nat) : afZeta n=0↔n=0 := by
  by_cases h:n=0
  · subst n; exact ⟨fun _=>rfl,fun _=>rfl⟩
  · have e : afZeta n=1 := if_neg h
    exact ⟨fun z=>False.elim (Nat.noConfusion (e.symm.trans z)),fun z=>False.elim (h z)⟩

theorem azetaPosValue (n : Nat) : 0<afZeta n↔0<n := by
  constructor
  · intro h; exact Nat.pos_of_ne_zero (fun z=>Nat.not_lt_zero _ (Eq.mp (congrArg (Nat.lt 0) ((azetaZeroValue n).mpr z)) h))
  · intro h; exact Nat.pos_of_ne_zero (fun z=>Nat.ne_of_gt h ((azetaZeroValue n).mp z))

theorem pointwiseSumAppend (l r : List Nat) : sumNat (l++r)=sumNat l+sumNat r := by
  induction l with
  | nil => exact (Nat.zero_add _).symm
  | cons a l ih => exact (congrArg (a+·) ih).trans (Nat.add_assoc _ _ _).symm

abbrev zetaPrefix (n : Nat) := sumNat ((List.range n).map (fun i=>afZeta (i+1)))

theorem zetaPrefixStep (n : Nat) : zetaPrefix (n+1)=zetaPrefix n+afZeta (n+1) := by
  change sumNat ((List.range (n+1)).map (fun i=>afZeta (i+1)))=zetaPrefix n+afZeta (n+1)
  rw [factRangeSnoc,factRangeMapAppend,pointwiseSumAppend]
  exact congrArg (zetaPrefix n+·) (Nat.add_zero _)

theorem zetaSumValue (app : AppendLaw) (law : ZetaSumLaw) (n : Nat) : sumNat ((List.range' 1 n).map afZeta)=n := by
  apply Decidable.byContradiction
  intro bad
  have eq := (congrArg (fun t : List Nat=>sumNat (t.map afZeta)) (factRangeMapOne n).symm).trans (congrArg sumNat (factRangeMapComp _ _ _))
  apply tableExists app zetaPrefix (n+1)
  intro a ar
  apply ar
  intro b tb
  have step : ∀ i x y : Nat,NLt i n→Cell a b i x→ZetaGraph (i+1) y→Cell a b (i+1) (x+y) := by
    intro i x y hi hx hy
    have il := (nLtIff _ _).mp hi
    have ex := cellUnique hx (tb i ((nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))))
    have ey := zetaGraphRead (i+1) y hy
    exact Eq.mpr (congrArg (Cell a b (i+1)) ((congrArg₂ Nat.add ex ey).trans (zetaPrefixStep i).symm)) (tb (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ il)))
  exact bad (eq.trans (law a b n _ (tb 0 ((nLtIff _ _).mpr (Nat.zero_lt_succ _))) (tb n ((nLtIff _ _).mpr (Nat.lt_succ_self _))) step))
end Peanlib.ScopeListSum
