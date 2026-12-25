namespace Peanlib.ScopeListSum

def factorScan (n : Nat) : Nat → Nat
  | 0 => n
  | i+1 => factorScan n i / cleanMinFac (factorScan n i)

theorem factorScanShift (n i : Nat) : factorScan n (i+1)=factorScan (n/cleanMinFac n) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t=>t/cleanMinFac t) ih

theorem factorQuotPos (n : Nat) (hn : 2≤n) : 0<n/cleanMinFac n := by
  have mpos : 0<cleanMinFac n := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) (cleanMinFacLower n hn)
  have rem := (dvdModClean _ _).mp (cleanMinFacDvd n)
  have e := splitNat mpos n
  rw [rem,Nat.add_zero] at e
  apply Nat.pos_of_ne_zero
  intro h
  rw [h,Nat.mul_zero] at e
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn) e.symm

theorem factorScanEnd (n : Nat) (hn : 0<n) : factorScan n (cleanPrimeFactorsList n).length=1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ hn)
    | succ n =>
      cases n with
      | zero => rw [cleanFactorsOne]; rfl
      | succ n =>
        let m := cleanMinFac (n+2)
        have h2 : 2≤n+2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
        rw [cleanFactorsTwoStep]
        change factorScan (n+2) ((cleanPrimeFactorsList ((n+2)/m)).length+1)=1
        exact (factorScanShift (n+2) _).trans (ih ((n+2)/m) (digitDecrease (cleanMinFacLower _ h2) (Nat.succ_pos n.succ)) (factorQuotPos _ h2))

theorem factorDigit (n i : Nat) (hi : i<(cleanPrimeFactorsList n).length) :
    readNat (cleanPrimeFactorsList n) i=cleanMinFac (factorScan n i) := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    cases n with
    | zero =>
      rw [cleanFactorsZero] at hi
      exact False.elim (Nat.not_lt_zero _ hi)
    | succ n =>
      cases n with
      | zero =>
        rw [cleanFactorsOne] at hi
        exact False.elim (Nat.not_lt_zero _ hi)
      | succ n =>
        let m := cleanMinFac (n+2)
        have h2 : 2≤n+2 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le n))
        rw [cleanFactorsTwoStep] at hi ⊢
        cases i with
        | zero => rfl
        | succ i =>
          exact (ih ((n+2)/m) (digitDecrease (cleanMinFacLower _ h2) (Nat.succ_pos n.succ)) i
            (Nat.lt_of_succ_lt_succ hi)).trans (congrArg cleanMinFac (factorScanShift (n+2) i)).symm

abbrev DvdGraphPA (m n : Nat) := NEx fun q=>m*q=n

theorem dvdGraphPA {m n : Nat} (h : m∣n) : DvdGraphPA m n := by
  intro no
  obtain ⟨q,e⟩ := h
  exact no q e.symm

abbrev FactorReverseStep (a c d e l : Nat) :=
  ∀ i x y, NLt i l → Cell a c i x → Cell d e i y →
    NEx fun factor => NEx fun next => NPair (QGraphPA next factor y) (NPair (DvdGraphPA factor next)
      (NPair (Cell a c (i+1) (factor*x)) (Cell d e (i+1) next)))

theorem reverseFactorStepLaw (n a c d e : Nat)
    (tf : Table a c ((cleanPrimeFactorsList n).length+1) (foldScan (fun x y=>y*x) (cleanPrimeFactorsList n).reverse 1))
    (tg : Table d e ((cleanPrimeFactorsList n).length+1) (fun i=>factorScan n ((cleanPrimeFactorsList n).length-i))) :
    FactorReverseStep a c d e (cleanPrimeFactorsList n).length := by
  let l := cleanPrimeFactorsList n
  let f := foldScan (fun x y=>y*x) l.reverse 1
  let g := fun i=>factorScan n (l.length-i)
  intro i x y hi hx hy no
  have live := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
  have ex := cellUnique hx (tf i old)
  have ey := cellUnique hy (tg i old)
  cases ex; cases ey
  apply no (readNat l.reverse i)
  intro deny
  apply deny (g (i+1))
  intro reject
  have hq : g i=g (i+1)/cleanMinFac (g (i+1)) := congrArg (factorScan n) (subIndex _ _ live)
  have jlive : l.length-(i+1)<l.length := by
    have sum := addSub live
    have hlt := Nat.add_lt_add_left (Nat.zero_lt_succ i) (l.length-(i+1))
    rw [Nat.add_zero] at hlt
    exact Nat.lt_of_lt_of_le hlt (Nat.le_of_eq ((Nat.add_comm (l.length-(i+1)) (i+1)).trans sum))
  have hm : readNat l.reverse i=cleanMinFac (g (i+1)) :=
    (readRevSub l i live).trans (factorDigit n _ jlive)
  have qg : QGraphPA (g (i+1)) (readNat l.reverse i) (g i) :=
    Eq.mpr (congrArg₂ (QGraphPA (g (i+1))) hm hq) (quotGraphPA (g (i+1)) (cleanMinFac (g (i+1))))
  apply reject qg
  intro reject'
  apply reject' (Eq.mpr (congrArg (fun m=>DvdGraphPA m (g (i+1))) hm) (dvdGraphPA (cleanMinFacDvd (g (i+1)))))
  intro reject''
  exact reject'' (tf (i+1) fresh) (tg (i+1) fresh)

abbrev FactorProductLaw := ∀ a c d e l x y : Nat,
    Cell a c 0 1 → Cell d e 0 1 → Cell a c l x → Cell d e l y → FactorReverseStep a c d e l → x=y

theorem cleanFactorsProductValue (app : AppendLaw) (claim : FactorProductLaw) (n : Nat) (hn : n≠0) :
    prodNat (cleanPrimeFactorsList n)=n := by
  apply Decidable.byContradiction
  intro bad
  let l := cleanPrimeFactorsList n
  let f := foldScan (fun x y=>y*x) l.reverse 1
  let g := fun i=>factorScan n (l.length-i)
  apply withTwoTables app l.length f g
  intro a c d e tf tg
  have g0 : g 0=1 := factorScanEnd n (Nat.pos_of_ne_zero hn)
  have gn : g l.length=n := congrArg (factorScan n) (Nat.sub_self l.length)
  have res := claim a c d e l.length (f l.length) (g l.length) (firstCell tf)
    (Eq.mp (congrArg (Cell d e 0) g0) (firstCell tg)) (lastCell tf) (lastCell tg) (reverseFactorStepLaw n a c d e tf tg)
  have ef : f l.length=prodNat l := revScanEnd (fun x y=>y*x) l 1
  exact bad (ef.symm.trans (res.trans gn))

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem prodPermValue {l r : List Nat} (h : l.Perm r) : prodNat l=prodNat r := by
  induction h with
  | nil => rfl
  | cons x h ih => exact congrArg (x*·) ih
  | swap x y l =>
    exact (mulAssoc _ _ _).symm.trans ((congrArg (fun t=>t*prodNat l) (Nat.mul_comm _ _)).trans (mulAssoc _ _ _))
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

end Peanlib.ScopeListSum
