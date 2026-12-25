namespace Peanlib.ScopeListSum

theorem zipLength (l r : List Nat) (h : l.length=r.length) :
    (l.zipWith Nat.add r).length=l.length := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => rfl
    | cons a r => exact False.elim (Nat.noConfusion h)
  | cons a l ih =>
    cases r with
    | nil => exact False.elim (Nat.noConfusion h)
    | cons b r => exact congrArg Nat.succ (ih r (Nat.succ.inj h))

theorem readZip (l r : List Nat) (i : Nat) (h : l.length=r.length) (hi : i<l.length) :
    readNat (l.zipWith Nat.add r) i=readNat l i+readNat r i := by
  induction l generalizing r i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih =>
    cases r with
    | nil => exact False.elim (Nat.noConfusion h)
    | cons b r =>
      cases i with
      | zero => rfl
      | succ i => exact ih r i (Nat.succ.inj h) (Nat.lt_of_succ_lt_succ hi)

theorem readReverseZip (l r : List Nat) (i : Nat) (h : l.length=r.length) (hi : i<l.length) :
    readNat (l.zipWith Nat.add r).reverse i=readNat l.reverse i+readNat r.reverse i := by
  have z := zipLength l r h
  have hr : i<r.length := h ▸ hi
  have hz : i<(l.zipWith Nat.add r).length := z.symm ▸ hi
  have jlive : l.length-(i+1)<l.length := by
    have sum := addSub hi
    have hlt := Nat.add_lt_add_left (Nat.zero_lt_succ i) (l.length-(i+1))
    rw [Nat.add_zero] at hlt
    exact Nat.lt_of_lt_of_le hlt (Nat.le_of_eq ((Nat.add_comm (l.length-(i+1)) (i+1)).trans sum))
  have r0 := readRevSub l i hi
  have r1 := readRevSub r i hr
  have r2 := readRevSub (l.zipWith Nat.add r) i hz
  exact r2.trans ((congrArg (readNat (l.zipWith Nat.add r)) (congrArg (fun n=>n-(i+1)) z)).trans
    ((readZip l r (l.length-(i+1)) h jlive).trans
      (congrArg₂ Nat.add r0.symm ((congrArg (readNat r) (congrArg (fun n=>n-(i+1)) h)).trans r1.symm))))

abbrev Joint3Pair (p a c d e u w n : Nat) :=
  ∀ i x y z, NLt i n → Cell a c i x → Cell d e i y → Cell u w i z →
    NEx fun s => NEx fun t => NPair (Cell a c (i+1) (s+p*x))
      (NPair (Cell d e (i+1) (t+p*y)) (Cell u w (i+1) (s+t+p*z)))

theorem zipJointLaw (p a c d e u w : Nat) (l r : List Nat) (h : l.length=r.length)
    (tf : Table a c (l.length+1) (hornerScan p l 0))
    (tg : Table d e (l.length+1) (hornerScan p r 0))
    (th : Table u w (l.length+1) (hornerScan p (l.zipWith Nat.add r) 0)) :
    Joint3Pair p a c d e u w l.length := by
  intro i x y z hi hx hy hz no
  have il := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
  have ex := cellUnique hx (tf i old)
  have ey := cellUnique hy (tg i old)
  have ez := cellUnique hz (th i old)
  cases ex; cases ey; cases ez
  apply no (readNat l.reverse i)
  intro nt
  apply nt (readNat r.reverse i)
  intro reject
  apply reject (tf (i+1) fresh)
  intro reject'
  have rz := th (i+1) fresh
  change Cell u w (i+1) (readNat (l.zipWith Nat.add r).reverse i+p*hornerScan p (l.zipWith Nat.add r) 0 i) at rz
  rw [readReverseZip l r i h il] at rz
  exact reject' (tg (i+1) fresh) rz

end Peanlib.ScopeListSum
