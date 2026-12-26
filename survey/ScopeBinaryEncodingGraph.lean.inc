namespace Peanlib.BinaryEncoding
open Peanlib.Compare Peanlib.BitView Peanlib.ParityExtra

def unitDecodeCF (n:Nat) : Option Unit := Nat.casesOn n (some PUnit.unit) fun _=>none
def boolSparseCF {motive:Bool→Sort _} (b:Bool) (f:motive false)
    (g:Peanlib.ScopeListSum.cleanLand 1 (Nat.shiftRight 1 b.ctorIdx)≠1 → motive b) : motive b :=
  Bool.rec (motive:=fun t=>(Peanlib.ScopeListSum.cleanLand 1 (Nat.shiftRight 1 t.ctorIdx)≠1 → motive t) → motive t)
    (fun _=>f) (fun k=>k (by decide)) b g

def boolDecodeFrom (b:Bool) (q:Nat) : Option Bool :=
  (boolSparseCF (motive:=fun _=>Option (Unit⊕Unit)) b
    ((unitDecodeCF q).map Sum.inl) (fun _=>(unitDecodeCF q).map Sum.inr)).bind
      (fun s => some (Sum.elim (fun _=>false) (fun _=>true) s))
def boolDecodeCF (n:Nat) : Option Bool := boolDecodeFrom (cleanBodd n) (Nat.div2 n)
theorem boolDecodePairPA (c:type_of% Replay.exportedNegative) (n:Nat) : boolDecodeCF n = boolDecodeFrom (cleanBoddDiv2 n).1 (cleanBoddDiv2 n).2 := by
  unfold boolDecodeCF
  have e:=Peanlib.ParityExtra.exact c n
  exact congrArg (fun p:Bool×Nat=>boolDecodeFrom p.1 p.2) e.symm
theorem boolDecodeBoundPA (c:type_of% Replay.exportedNegative) (n:Nat) (hn:2≤n) : boolDecodeCF n=none := by
  rw [boolDecodePairPA c]
  have h:=pairSplit n
  cases e : cleanBoddDiv2 n with
  | mk b q =>
    rw [e] at h
    change boolDecodeFrom b q=none
    cases q with
    | zero =>
      cases b with
      | false =>
        change 0=n at h
        have bad:2≤0:=h.symm ▸ hn
        exact False.elim (Nat.not_succ_le_zero 1 bad)
      | true =>
        change 1=n at h
        have bad:2≤1:=h.symm ▸ hn
        exact False.elim (Nat.not_succ_le_self 1 bad)
    | succ q => cases b <;> rfl
end Peanlib.BinaryEncoding
