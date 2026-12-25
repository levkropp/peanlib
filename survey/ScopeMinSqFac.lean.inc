namespace Peanlib.ScopeListSum

theorem sqSearchDivLe (n k : Nat) : n/k≤n := by
  cases k with
  | zero =>
    change Nat.div n 0≤n
    unfold Nat.div
    rw [dif_neg (Nat.lt_irrefl 0)]
    exact Nat.zero_le _
  | succ k =>
    have lo := Nat.mul_le_mul_right (n/k.succ) (Nat.succ_le_succ (Nat.zero_le k))
    rw [Nat.one_mul] at lo
    exact Nat.le_trans lo (MinFacRoot.divLower n k.succ)

theorem sqSearchSqrtLe {a b : Nat} (h:a≤b) : a.sqrt≤b.sqrt := by
  apply Nat.le_of_not_gt
  intro lt
  have ar := MinFacRoot.rootCorrect a
  have br := MinFacRoot.rootCorrect b
  have mul := Nat.mul_le_mul lt lt
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.le_trans mul ar.1) h) br.2

theorem sqSearchMeasureDecrease (n k : Nat) (h:¬n<k*k) :
    (n/k).sqrt+2-(k+2)<n.sqrt+2-k := by
  have le := Nat.sub_le_sub_right (Nat.add_le_add_right (sqSearchSqrtLe (sqSearchDivLe n k)) 2) (k+2)
  exact Nat.lt_of_le_of_lt le (minFacMeasureDecrease n k h)

abbrev SqSearchKey := (_:Nat) ×' Nat
abbrev sqSearchMeasure (x : SqSearchKey) : Nat :=
  PSigma.casesOn x (fun n k=>n.sqrt+2-k)

def sqSearchBody (x : SqSearchKey)
    (rec : (y : SqSearchKey)→InvImage (fun a b : Nat=>a<b) sqSearchMeasure y x→Option Nat) : Option Nat :=
  PSigma.casesOn (motive:=fun x : SqSearchKey=>((y : SqSearchKey)→InvImage (fun a b : Nat=>a<b) sqSearchMeasure y x→Option Nat)→Option Nat)
    x
    (fun n k r=>
      if h:n<k*k then none else
        @dite (Option Nat) (k∣n) (cleanDvdDec k n)
          (fun _=>let t := n/k
            @dite (Option Nat) (k∣t) (cleanDvdDec k t)
              (fun _=>some k)
              (fun _=>r ⟨t,k+2⟩ (sqSearchMeasureDecrease n k h)))
          (fun _=>r ⟨n,k+2⟩ (minFacMeasureDecrease n k h)))
    rec

def cleanMinSqFacAux (n k : Nat) : Option Nat := WellFounded.Nat.fix sqSearchMeasure sqSearchBody ⟨n,k⟩

def cleanMinSqFac (n : Nat) : Option Nat :=
  @ite (Option Nat) (2∣n) (cleanDvdDec 2 n)
    (let t := n/2
     @ite (Option Nat) (2∣t) (cleanDvdDec 2 t) (some 2) (cleanMinSqFacAux t 3))
    (cleanMinSqFacAux n 3)

end Peanlib.ScopeListSum
