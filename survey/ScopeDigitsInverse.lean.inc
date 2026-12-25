namespace Peanlib.ScopeListSum

def quotientScan (b n : Nat) : Nat → Nat
  | 0 => n
  | i+1 => quotientScan b n i / b

theorem quotientShift (b n i : Nat) : quotientScan b n (i+1)=quotientScan b (n/b) i := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun t => t/b) ih

theorem quotientEnd (b n : Nat) (hb : 2≤b) : quotientScan b n (cleanDigits b n).length=0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [cleanDigitsZero]; rfl
    | succ n =>
      rw [cleanDigitsStepEq hb (Nat.succ_pos n)]
      change quotientScan b (n+1) ((cleanDigits b ((n+1)/b)).length+1)=0
      exact (quotientShift b (n+1) _).trans (ih _ (digitDecrease hb (Nat.succ_pos n)))

theorem quotientDigit (b n : Nat) (hb : 2≤b) (i : Nat) (hi : i<(cleanDigits b n).length) :
    readNat (cleanDigits b n) i=quotientScan b n i % b := by
  induction n using Nat.strongRecOn generalizing i with
  | ind n ih =>
    cases n with
    | zero =>
      rw [cleanDigitsZero] at hi
      exact False.elim (Nat.not_lt_zero _ hi)
    | succ n =>
      rw [cleanDigitsStepEq hb (Nat.succ_pos n)] at hi ⊢
      cases i with
      | zero => rfl
      | succ i =>
        exact (ih _ (digitDecrease hb (Nat.succ_pos n)) i (Nat.lt_of_succ_lt_succ hi)).trans
          (congrArg (fun t=>t%b) (quotientShift b (n+1) i)).symm

theorem readReverseIndex (l : List Nat) (i j : Nat) (h : i+j+1=l.length) :
    readNat l.reverse i=readNat l j := by
  induction l generalizing i j with
  | nil => exact False.elim (Nat.noConfusion h)
  | cons x l ih =>
    cases j with
    | zero =>
      have e : i=l.length := Nat.succ.inj h
      rw [reverseCons,e]
      exact reverseLen l ▸ readAppendLast l.reverse x
    | succ j =>
      rw [reverseCons]
      have e : i+j+1=l.length := Nat.succ.inj (h.trans rfl)
      have live : i<l.reverse.length := (reverseLen l).symm ▸
        (e ▸ Nat.lt_of_le_of_lt (Nat.le_add_right i j) (Nat.lt_succ_self (i+j)))
      exact (readAppendLeft l.reverse [x] i live).trans (ih i j e)

theorem subIndex (l i : Nat) (h : i<l) : l-i=(l-(i+1))+1 := by
  have e := addSub h
  have f : i+((l-(i+1))+1)=l :=
    (Nat.add_succ i _).trans ((Nat.succ_add i _).symm.trans e)
  exact (readSub f).symm
theorem readRevSub (l : List Nat) (i : Nat) (h : i<l.length) :
    readNat l.reverse i = readNat l (l.length-(i+1)) := by
  apply readReverseIndex
  exact (Nat.add_succ i _).symm.trans ((Nat.succ_add i _).symm.trans (addSub h))

abbrev QuotientReverseStep (b a c d e l : Nat) :=
  ∀ i x y, NLt i l → Cell a c i x → Cell d e i y →
    NEx fun dig => NEx fun next => NPair (QGraphPA next b y) (NPair (RGraphPA next b dig)
       (NPair (Cell a c (i+1) (dig+b*x)) (Cell d e (i+1) next)))

theorem reverseQuotientStepLaw (b n : Nat) (hb : 2≤b) (a c d e : Nat)
  (tf : Table a c ((cleanDigits b n).length+1) (hornerScan b (cleanDigits b n) 0))
  (tg : Table d e ((cleanDigits b n).length+1) (fun i=>quotientScan b n ((cleanDigits b n).length-i))) :
  QuotientReverseStep b a c d e (cleanDigits b n).length := by
  let l := cleanDigits b n
  let f := hornerScan b l 0
  let g := fun i=>quotientScan b n (l.length-i)
  intro i x y hi hx hy no
  have live := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
  have ex := cellUnique hx (tf i old)
  have ey := cellUnique hy (tg i old)
  cases ex
  cases ey
  apply no (readNat l.reverse i)
  intro deny
  apply deny (g (i+1))
  intro reject
  have hq : g i = g (i+1)/b := congrArg (quotientScan b n) (subIndex _ _ live)
  have jlive : l.length-(i+1)<l.length := by
    have sum := addSub live
    have hlt := Nat.add_lt_add_left (Nat.zero_lt_succ i) (l.length-(i+1))
    rw [Nat.add_zero] at hlt
    exact Nat.lt_of_lt_of_le hlt (Nat.le_of_eq ((Nat.add_comm (l.length-(i+1)) (i+1)).trans sum))
  have hm : readNat l.reverse i = g (i+1)%b :=
    (readRevSub l i live).trans (quotientDigit b n hb _ jlive) 
  apply reject (Eq.mpr (congrArg (QGraphPA (g (i+1)) b) hq) (quotGraphPA (g (i+1)) b))
  intro reject'
  apply reject' (Eq.mpr (congrArg (RGraphPA (g (i+1)) b) hm) (remGraphPA (g (i+1)) b))
  intro reject''
  exact reject'' (tf (i+1) fresh) (tg (i+1) fresh)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

theorem lenReplicateNat (n x : Nat) : (List.replicate n x).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem readReplicateLive (n x i : Nat) (h : i<n) : readNat (List.replicate n x) i=x := by
  induction n generalizing i with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem unaryStepLaw {a c n : Nat} (tf : Table a c (n+1) (hornerScan 1 (List.replicate n 1) 0)) :
    ∀ i x, NLt i n → Cell a c i x → Cell a c (i+1) (1+1*x) := by
  intro i x hi hx
  have live := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
  have e := cellUnique hx (tf i old)
  cases e
  have r : readNat (List.replicate n 1).reverse i=1 := by
    rw [reverseReplicate]
    exact readReplicateLive n 1 i live
  have p := tf (i+1) fresh
  change Cell a c (i+1) (readNat (List.replicate n 1).reverse i+1*hornerScan 1 (List.replicate n 1) 0 i) at p
  rw [r] at p
  exact p

end Peanlib.ScopeListSum
