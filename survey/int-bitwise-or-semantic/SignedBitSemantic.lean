import SignedBitFormal
import BitwiseInterpretation
import Mathlib.Data.Int.Bitwise
import Lean.Elab.Command
import Lean.Util.CollectAxioms
namespace Peanlib.SignedBitSemantic
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.BitwiseView Peanlib.BitView
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

abbrev Pow (a k x:Nat):=nTrace (fun _ x=>x*a) k x
abbrev Total := ∀ a k:Nat,nEx (Pow a k)
abbrev Unique := ∀ f0 f1 f2 f3 n m z w:Nat,BWGraphPA f0 f1 f2 f3 n m z→BWGraphPA f0 f1 f2 f3 n m w→z=w
abbrev CasePA (f0 f1 f2 f3:Nat) (sw:Bool) := ∀ n m z w:Nat,
  BWGraphPA f0 f1 f2 f3 n m z →
  (if sw then BWGraphPA f0 f2 f1 f3 m n w else BWGraphPA f0 f1 f2 f3 n m w) → z=w
theorem leftPA {P Q:Prop} [Stable P] (h:nPair P Q) : P := Stable.take (fun no=>h (fun p _=>no p))
theorem rightPA {P Q:Prop} [Stable Q] (h:nPair P Q) : Q := Stable.take (fun no=>h (fun _ q=>no q))
abbrev RawOr := Int.bitwise or=Int.lor
abbrev CodedOr := nPair (CasePA 0 1 1 1 false) (nPair (CasePA 0 1 0 0 true) (nPair (CasePA 0 0 1 0 false) (CasePA 0 0 0 1 false)))
abbrev RawAnd := Int.bitwise and=Int.land
abbrev CodedAnd := nPair (CasePA 0 0 0 1 false) (nPair (CasePA 0 0 1 0 false) (nPair (CasePA 0 1 0 0 true) (CasePA 0 1 1 1 false)))
abbrev RawDiff := Int.bitwise (fun x y=>x&&!y)=Int.ldiff
abbrev CodedDiff := nPair (CasePA 0 0 1 0 false) (nPair (CasePA 0 0 0 1 false) (nPair (CasePA 0 1 1 1 false) (CasePA 0 1 0 0 true)))
abbrev RawXor := Int.bitwise xor=Int.xor
abbrev CodedXor := nPair (CasePA 0 1 1 0 false) (nPair (CasePA 0 1 1 0 false) (nPair (CasePA 0 1 1 0 false) (CasePA 0 1 1 0 false)))
abbrev Bundle := nPair Total (nPair Unique (nPair CodedOr (nPair CodedAnd (nPair CodedDiff CodedXor))))
theorem laws : Bundle := Peanlib.SignedBitFormal.exportedNegative
theorem total : Total := leftPA laws
theorem uniqueBit : Unique := leftPA (rightPA laws)
theorem codedOr : CodedOr := leftPA (rightPA (rightPA laws))
theorem codedAnd : CodedAnd := leftPA (rightPA (rightPA (rightPA laws)))
theorem codedDiff : CodedDiff := leftPA (rightPA (rightPA (rightPA (rightPA laws))))
theorem codedXor : CodedXor := (rightPA (rightPA (rightPA (rightPA (rightPA laws)))))
theorem orCase0 (h:RawOr) : CasePA 0 1 1 1 false := by
  intro m n z w hz hw
  have ez := uniqueBit 0 1 1 1 m n z _ hz (bwGraphPA total (fun x y=>or x y) m n)
  have ew := uniqueBit 0 1 1 1 m n w _ hw (bwGraphPA total or m n)
  have he := congrFun (congrFun h (Int.ofNat m)) (Int.ofNat n)
  with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>or x y) m n)=Int.ofNat (cleanNatBitwise or m n) at he
  exact ez.trans ((Int.ofNat.inj he).trans ew.symm)

theorem orCase1 (h:RawOr) : CasePA 0 1 0 0 true := by
  intro m n z w hz hw
  have ez := uniqueBit 0 1 0 0 m n z _ hz (bwGraphPA total (fun x y=>not (or x (not y))) m n)
  have ew := uniqueBit 0 0 1 0 n m w _ hw (bwGraphPA total (fun x y=>x&&!y) n m)
  have he := congrFun (congrFun h (Int.ofNat m)) (Int.negSucc n)
  with_unfolding_all change Int.negSucc (cleanNatBitwise (fun x y=>not (or x (not y))) m n)=Int.negSucc (cleanNatBitwise (fun x y=>x&&!y) n m) at he
  exact ez.trans ((Int.negSucc.inj he).trans ew.symm)

theorem orCase2 (h:RawOr) : CasePA 0 0 1 0 false := by
  intro m n z w hz hw
  have ez := uniqueBit 0 0 1 0 m n z _ hz (bwGraphPA total (fun x y=>not (or (not x) y)) m n)
  have ew := uniqueBit 0 0 1 0 m n w _ hw (bwGraphPA total (fun x y=>x&&!y) m n)
  have he := congrFun (congrFun h (Int.negSucc m)) (Int.ofNat n)
  with_unfolding_all change Int.negSucc (cleanNatBitwise (fun x y=>not (or (not x) y)) m n)=Int.negSucc (cleanNatBitwise (fun x y=>x&&!y) m n) at he
  exact ez.trans ((Int.negSucc.inj he).trans ew.symm)

theorem orCase3 (h:RawOr) : CasePA 0 0 0 1 false := by
  intro m n z w hz hw
  have ez := uniqueBit 0 0 0 1 m n z _ hz (bwGraphPA total (fun x y=>not (or (not x) (not y))) m n)
  have ew := uniqueBit 0 0 0 1 m n w _ hw (bwGraphPA total and m n)
  have he := congrFun (congrFun h (Int.negSucc m)) (Int.negSucc n)
  with_unfolding_all change Int.negSucc (cleanNatBitwise (fun x y=>not (or (not x) (not y))) m n)=Int.negSucc (cleanNatBitwise and m n) at he
  exact ez.trans ((Int.negSucc.inj he).trans ew.symm)

theorem rawOrToCoded (h:RawOr) : CodedOr := (fun no=>no (orCase0 h) (fun no=>no (orCase1 h) (fun no=>no (orCase2 h) (orCase3 h))))
theorem codedOrToRaw (h:CodedOr) : RawOr := by
  funext a b
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>or x y) m n)=Int.ofNat (cleanNatBitwise or m n)
      exact congrArg Int.ofNat ((leftPA h) m n _ _ (bwGraphPA total (fun x y=>or x y) m n) (bwGraphPA total or m n))
    | negSucc n =>
      with_unfolding_all change Int.negSucc (cleanNatBitwise (fun x y=>not (or x (not y))) m n)=Int.negSucc (cleanNatBitwise (fun x y=>x&&!y) n m)
      exact congrArg Int.negSucc ((leftPA (rightPA h)) m n _ _ (bwGraphPA total (fun x y=>not (or x (not y))) m n) (bwGraphPA total (fun x y=>x&&!y) n m))
  | negSucc m =>
    cases b with
    | ofNat n =>
      with_unfolding_all change Int.negSucc (cleanNatBitwise (fun x y=>not (or (not x) y)) m n)=Int.negSucc (cleanNatBitwise (fun x y=>x&&!y) m n)
      exact congrArg Int.negSucc ((leftPA (rightPA (rightPA h))) m n _ _ (bwGraphPA total (fun x y=>not (or (not x) y)) m n) (bwGraphPA total (fun x y=>x&&!y) m n))
    | negSucc n =>
      with_unfolding_all change Int.negSucc (cleanNatBitwise (fun x y=>not (or (not x) (not y))) m n)=Int.negSucc (cleanNatBitwise and m n)
      exact congrArg Int.negSucc ((rightPA (rightPA (rightPA h))) m n _ _ (bwGraphPA total (fun x y=>not (or (not x) (not y))) m n) (bwGraphPA total and m n))
theorem semanticOr : RawOr ↔ CodedOr := ⟨rawOrToCoded,codedOrToRaw⟩

theorem andCase0 (h:RawAnd) : CasePA 0 0 0 1 false := by
  intro m n z w hz hw
  have ez := uniqueBit 0 0 0 1 m n z _ hz (bwGraphPA total (fun x y=>and x y) m n)
  have ew := uniqueBit 0 0 0 1 m n w _ hw (bwGraphPA total and m n)
  have he := congrFun (congrFun h (Int.ofNat m)) (Int.ofNat n)
  with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>and x y) m n)=Int.ofNat (cleanNatBitwise and m n) at he
  exact ez.trans ((Int.ofNat.inj he).trans ew.symm)

theorem andCase1 (h:RawAnd) : CasePA 0 0 1 0 false := by
  intro m n z w hz hw
  have ez := uniqueBit 0 0 1 0 m n z _ hz (bwGraphPA total (fun x y=>and x (not y)) m n)
  have ew := uniqueBit 0 0 1 0 m n w _ hw (bwGraphPA total (fun x y=>x&&!y) m n)
  have he := congrFun (congrFun h (Int.ofNat m)) (Int.negSucc n)
  with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>and x (not y)) m n)=Int.ofNat (cleanNatBitwise (fun x y=>x&&!y) m n) at he
  exact ez.trans ((Int.ofNat.inj he).trans ew.symm)

theorem andCase2 (h:RawAnd) : CasePA 0 1 0 0 true := by
  intro m n z w hz hw
  have ez := uniqueBit 0 1 0 0 m n z _ hz (bwGraphPA total (fun x y=>and (not x) y) m n)
  have ew := uniqueBit 0 0 1 0 n m w _ hw (bwGraphPA total (fun x y=>x&&!y) n m)
  have he := congrFun (congrFun h (Int.negSucc m)) (Int.ofNat n)
  with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>and (not x) y) m n)=Int.ofNat (cleanNatBitwise (fun x y=>x&&!y) n m) at he
  exact ez.trans ((Int.ofNat.inj he).trans ew.symm)

theorem andCase3 (h:RawAnd) : CasePA 0 1 1 1 false := by
  intro m n z w hz hw
  have ez := uniqueBit 0 1 1 1 m n z _ hz (bwGraphPA total (fun x y=>not (and (not x) (not y))) m n)
  have ew := uniqueBit 0 1 1 1 m n w _ hw (bwGraphPA total or m n)
  have he := congrFun (congrFun h (Int.negSucc m)) (Int.negSucc n)
  with_unfolding_all change Int.negSucc (cleanNatBitwise (fun x y=>not (and (not x) (not y))) m n)=Int.negSucc (cleanNatBitwise or m n) at he
  exact ez.trans ((Int.negSucc.inj he).trans ew.symm)

theorem rawAndToCoded (h:RawAnd) : CodedAnd := (fun no=>no (andCase0 h) (fun no=>no (andCase1 h) (fun no=>no (andCase2 h) (andCase3 h))))
theorem codedAndToRaw (h:CodedAnd) : RawAnd := by
  funext a b
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>and x y) m n)=Int.ofNat (cleanNatBitwise and m n)
      exact congrArg Int.ofNat ((leftPA h) m n _ _ (bwGraphPA total (fun x y=>and x y) m n) (bwGraphPA total and m n))
    | negSucc n =>
      with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>and x (not y)) m n)=Int.ofNat (cleanNatBitwise (fun x y=>x&&!y) m n)
      exact congrArg Int.ofNat ((leftPA (rightPA h)) m n _ _ (bwGraphPA total (fun x y=>and x (not y)) m n) (bwGraphPA total (fun x y=>x&&!y) m n))
  | negSucc m =>
    cases b with
    | ofNat n =>
      with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>and (not x) y) m n)=Int.ofNat (cleanNatBitwise (fun x y=>x&&!y) n m)
      exact congrArg Int.ofNat ((leftPA (rightPA (rightPA h))) m n _ _ (bwGraphPA total (fun x y=>and (not x) y) m n) (bwGraphPA total (fun x y=>x&&!y) n m))
    | negSucc n =>
      with_unfolding_all change Int.negSucc (cleanNatBitwise (fun x y=>not (and (not x) (not y))) m n)=Int.negSucc (cleanNatBitwise or m n)
      exact congrArg Int.negSucc ((rightPA (rightPA (rightPA h))) m n _ _ (bwGraphPA total (fun x y=>not (and (not x) (not y))) m n) (bwGraphPA total or m n))
theorem semanticAnd : RawAnd ↔ CodedAnd := ⟨rawAndToCoded,codedAndToRaw⟩

theorem diffCase0 (h:RawDiff) : CasePA 0 0 1 0 false := by
  intro m n z w hz hw
  have ez := uniqueBit 0 0 1 0 m n z _ hz (bwGraphPA total (fun x y=>and x (not y)) m n)
  have ew := uniqueBit 0 0 1 0 m n w _ hw (bwGraphPA total (fun x y=>x&&!y) m n)
  have he := congrFun (congrFun h (Int.ofNat m)) (Int.ofNat n)
  with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>and x (not y)) m n)=Int.ofNat (cleanNatBitwise (fun x y=>x&&!y) m n) at he
  exact ez.trans ((Int.ofNat.inj he).trans ew.symm)

theorem diffCase1 (h:RawDiff) : CasePA 0 0 0 1 false := by
  intro m n z w hz hw
  have ez := uniqueBit 0 0 0 1 m n z _ hz (bwGraphPA total (fun x y=>and x (not (not y))) m n)
  have ew := uniqueBit 0 0 0 1 m n w _ hw (bwGraphPA total and m n)
  have he := congrFun (congrFun h (Int.ofNat m)) (Int.negSucc n)
  with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>and x (not (not y))) m n)=Int.ofNat (cleanNatBitwise and m n) at he
  exact ez.trans ((Int.ofNat.inj he).trans ew.symm)

theorem diffCase2 (h:RawDiff) : CasePA 0 1 1 1 false := by
  intro m n z w hz hw
  have ez := uniqueBit 0 1 1 1 m n z _ hz (bwGraphPA total (fun x y=>not (and (not x) (not y))) m n)
  have ew := uniqueBit 0 1 1 1 m n w _ hw (bwGraphPA total or m n)
  have he := congrFun (congrFun h (Int.negSucc m)) (Int.ofNat n)
  with_unfolding_all change Int.negSucc (cleanNatBitwise (fun x y=>not (and (not x) (not y))) m n)=Int.negSucc (cleanNatBitwise or m n) at he
  exact ez.trans ((Int.negSucc.inj he).trans ew.symm)

theorem diffCase3 (h:RawDiff) : CasePA 0 1 0 0 true := by
  intro m n z w hz hw
  have ez := uniqueBit 0 1 0 0 m n z _ hz (bwGraphPA total (fun x y=>and (not x) (not (not y))) m n)
  have ew := uniqueBit 0 0 1 0 n m w _ hw (bwGraphPA total (fun x y=>x&&!y) n m)
  have he := congrFun (congrFun h (Int.negSucc m)) (Int.negSucc n)
  with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>and (not x) (not (not y))) m n)=Int.ofNat (cleanNatBitwise (fun x y=>x&&!y) n m) at he
  exact ez.trans ((Int.ofNat.inj he).trans ew.symm)

theorem rawDiffToCoded (h:RawDiff) : CodedDiff := (fun no=>no (diffCase0 h) (fun no=>no (diffCase1 h) (fun no=>no (diffCase2 h) (diffCase3 h))))
theorem codedDiffToRaw (h:CodedDiff) : RawDiff := by
  funext a b
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>and x (not y)) m n)=Int.ofNat (cleanNatBitwise (fun x y=>x&&!y) m n)
      exact congrArg Int.ofNat ((leftPA h) m n _ _ (bwGraphPA total (fun x y=>and x (not y)) m n) (bwGraphPA total (fun x y=>x&&!y) m n))
    | negSucc n =>
      with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>and x (not (not y))) m n)=Int.ofNat (cleanNatBitwise and m n)
      exact congrArg Int.ofNat ((leftPA (rightPA h)) m n _ _ (bwGraphPA total (fun x y=>and x (not (not y))) m n) (bwGraphPA total and m n))
  | negSucc m =>
    cases b with
    | ofNat n =>
      with_unfolding_all change Int.negSucc (cleanNatBitwise (fun x y=>not (and (not x) (not y))) m n)=Int.negSucc (cleanNatBitwise or m n)
      exact congrArg Int.negSucc ((leftPA (rightPA (rightPA h))) m n _ _ (bwGraphPA total (fun x y=>not (and (not x) (not y))) m n) (bwGraphPA total or m n))
    | negSucc n =>
      with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>and (not x) (not (not y))) m n)=Int.ofNat (cleanNatBitwise (fun x y=>x&&!y) n m)
      exact congrArg Int.ofNat ((rightPA (rightPA (rightPA h))) m n _ _ (bwGraphPA total (fun x y=>and (not x) (not (not y))) m n) (bwGraphPA total (fun x y=>x&&!y) n m))
theorem semanticDiff : RawDiff ↔ CodedDiff := ⟨rawDiffToCoded,codedDiffToRaw⟩

theorem xorCase0 (h:RawXor) : CasePA 0 1 1 0 false := by
  intro m n z w hz hw
  have ez := uniqueBit 0 1 1 0 m n z _ hz (bwGraphPA total (fun x y=>xor x y) m n)
  have ew := uniqueBit 0 1 1 0 m n w _ hw (bwGraphPA total bne m n)
  have he := congrFun (congrFun h (Int.ofNat m)) (Int.ofNat n)
  with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>xor x y) m n)=Int.ofNat (cleanNatBitwise bne m n) at he
  exact ez.trans ((Int.ofNat.inj he).trans ew.symm)

theorem xorCase1 (h:RawXor) : CasePA 0 1 1 0 false := by
  intro m n z w hz hw
  have ez := uniqueBit 0 1 1 0 m n z _ hz (bwGraphPA total (fun x y=>not (xor x (not y))) m n)
  have ew := uniqueBit 0 1 1 0 m n w _ hw (bwGraphPA total bne m n)
  have he := congrFun (congrFun h (Int.ofNat m)) (Int.negSucc n)
  with_unfolding_all change Int.negSucc (cleanNatBitwise (fun x y=>not (xor x (not y))) m n)=Int.negSucc (cleanNatBitwise bne m n) at he
  exact ez.trans ((Int.negSucc.inj he).trans ew.symm)

theorem xorCase2 (h:RawXor) : CasePA 0 1 1 0 false := by
  intro m n z w hz hw
  have ez := uniqueBit 0 1 1 0 m n z _ hz (bwGraphPA total (fun x y=>not (xor (not x) y)) m n)
  have ew := uniqueBit 0 1 1 0 m n w _ hw (bwGraphPA total bne m n)
  have he := congrFun (congrFun h (Int.negSucc m)) (Int.ofNat n)
  with_unfolding_all change Int.negSucc (cleanNatBitwise (fun x y=>not (xor (not x) y)) m n)=Int.negSucc (cleanNatBitwise bne m n) at he
  exact ez.trans ((Int.negSucc.inj he).trans ew.symm)

theorem xorCase3 (h:RawXor) : CasePA 0 1 1 0 false := by
  intro m n z w hz hw
  have ez := uniqueBit 0 1 1 0 m n z _ hz (bwGraphPA total (fun x y=>xor (not x) (not y)) m n)
  have ew := uniqueBit 0 1 1 0 m n w _ hw (bwGraphPA total bne m n)
  have he := congrFun (congrFun h (Int.negSucc m)) (Int.negSucc n)
  with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>xor (not x) (not y)) m n)=Int.ofNat (cleanNatBitwise bne m n) at he
  exact ez.trans ((Int.ofNat.inj he).trans ew.symm)

theorem rawXorToCoded (h:RawXor) : CodedXor := (fun no=>no (xorCase0 h) (fun no=>no (xorCase1 h) (fun no=>no (xorCase2 h) (xorCase3 h))))
theorem codedXorToRaw (h:CodedXor) : RawXor := by
  funext a b
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>xor x y) m n)=Int.ofNat (cleanNatBitwise bne m n)
      exact congrArg Int.ofNat ((leftPA h) m n _ _ (bwGraphPA total (fun x y=>xor x y) m n) (bwGraphPA total bne m n))
    | negSucc n =>
      with_unfolding_all change Int.negSucc (cleanNatBitwise (fun x y=>not (xor x (not y))) m n)=Int.negSucc (cleanNatBitwise bne m n)
      exact congrArg Int.negSucc ((leftPA (rightPA h)) m n _ _ (bwGraphPA total (fun x y=>not (xor x (not y))) m n) (bwGraphPA total bne m n))
  | negSucc m =>
    cases b with
    | ofNat n =>
      with_unfolding_all change Int.negSucc (cleanNatBitwise (fun x y=>not (xor (not x) y)) m n)=Int.negSucc (cleanNatBitwise bne m n)
      exact congrArg Int.negSucc ((leftPA (rightPA (rightPA h))) m n _ _ (bwGraphPA total (fun x y=>not (xor (not x) y)) m n) (bwGraphPA total bne m n))
    | negSucc n =>
      with_unfolding_all change Int.ofNat (cleanNatBitwise (fun x y=>xor (not x) (not y)) m n)=Int.ofNat (cleanNatBitwise bne m n)
      exact congrArg Int.ofNat ((rightPA (rightPA (rightPA h))) m n _ _ (bwGraphPA total (fun x y=>xor (not x) (not y)) m n) (bwGraphPA total bne m n))
theorem semanticXor : RawXor ↔ CodedXor := ⟨rawXorToCoded,codedXorToRaw⟩

end Peanlib.SignedBitSemantic
#print axioms Peanlib.SignedBitSemantic.laws
#print axioms Peanlib.SignedBitSemantic.total
#print axioms Peanlib.SignedBitSemantic.uniqueBit
#print axioms Peanlib.SignedBitSemantic.codedOr
#print axioms Peanlib.SignedBitSemantic.rawOrToCoded
#print axioms Peanlib.SignedBitSemantic.codedOrToRaw
#print axioms Peanlib.SignedBitSemantic.semanticOr
#print axioms Peanlib.SignedBitSemantic.codedAnd
#print axioms Peanlib.SignedBitSemantic.rawAndToCoded
#print axioms Peanlib.SignedBitSemantic.codedAndToRaw
#print axioms Peanlib.SignedBitSemantic.semanticAnd
#print axioms Peanlib.SignedBitSemantic.codedDiff
#print axioms Peanlib.SignedBitSemantic.rawDiffToCoded
#print axioms Peanlib.SignedBitSemantic.codedDiffToRaw
#print axioms Peanlib.SignedBitSemantic.semanticDiff
#print axioms Peanlib.SignedBitSemantic.codedXor
#print axioms Peanlib.SignedBitSemantic.rawXorToCoded
#print axioms Peanlib.SignedBitSemantic.codedXorToRaw
#print axioms Peanlib.SignedBitSemantic.semanticXor
