import DigitBaseSupport
namespace Peanlib.DigitBaseExact
open Peanlib.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

theorem readExt (l r:List Nat) (hlen:l.length=r.length) (h:∀ i, i<l.length → readNat l i=readNat r i) : l=r := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion hlen)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion hlen)
    | cons b r=>
      have e:a=b:=h 0 (Nat.succ_pos _)
      have t:l=r:=ih r (Nat.succ.inj hlen) (fun i hi=>h (i+1) (Nat.succ_lt_succ hi))
      cases e;cases t;rfl

theorem constantListMatch (l r:List Nat) (n v:Nat) (hl:l.length=n) (hr:r.length=n)
    (a:∀ i, i<n → readNat l i=v) (b:∀ i, i<n → readNat r i=v) : l=r := by
  apply Decidable.byContradiction
  intro bad
  apply Replay.exportedNegative
  intro app claim
  apply withTwoTables app n (readNat l) (readNat r)
  intro c d e f tf tg
  have side1 : ∀ i, NLt i n → Cell c d i v := by
    intro i hi
    exact Eq.mp (congrArg (Cell c d i) (a i ((nLtIff _ _).mp hi))) (tf i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt ((nLtIff _ _).mp hi))))
  have side2 : ∀ i, NLt i n → Cell e f i v := by
    intro i hi
    exact Eq.mp (congrArg (Cell e f i) (b i ((nLtIff _ _).mp hi))) (tg i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt ((nLtIff _ _).mp hi))))
  apply bad
  apply readExt l r (hl.trans hr.symm)
  intro i hi
  have live:i<n:=hl ▸ hi
  exact claim c d e f n v side1 side2 i (readNat l i) (readNat r i) ((nLtIff _ _).mpr live)
    (tf i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt live))) (tg i ((nLtIff _ _).mpr (Nat.lt_succ_of_lt live)))

theorem singletonRead (n i:Nat) (h:i<1) : readNat [n] i=n := by
  cases i with
  | zero=>rfl
  | succ i=>exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h))

theorem digits_zero_succ (n:Nat) : cleanDigits 0 n.succ=[n+1] :=
  constantListMatch _ _ 1 (n+1) rfl rfl (fun i hi=>singletonRead _ i hi) (fun i hi=>singletonRead _ i hi)

theorem digits_zero_succ' : ∀ {n:Nat}, n≠0→cleanDigits 0 n=[n]
  | 0,h=>False.elim (h rfl)
  | n+1,_=>digits_zero_succ n

theorem digits_one (n:Nat) : cleanDigits 1 n=List.replicate n 1 :=
  constantListMatch _ _ n 1 (lenReplicateNat n 1) (lenReplicateNat n 1)
    (fun i hi=>readReplicateLive n 1 i hi) (fun i hi=>readReplicateLive n 1 i hi)

theorem digits_one_succ (n:Nat) : cleanDigits 1 (n+1)=1::cleanDigits 1 n :=
  (digits_one (n+1)).trans (congrArg (List.cons 1) (digits_one n).symm)

end Peanlib.DigitBaseExact
#print axioms Peanlib.DigitBaseExact.constantListMatch
#print axioms Peanlib.DigitBaseExact.digits_zero_succ
#print axioms Peanlib.DigitBaseExact.digits_zero_succ'
#print axioms Peanlib.DigitBaseExact.digits_one
#print axioms Peanlib.DigitBaseExact.digits_one_succ
