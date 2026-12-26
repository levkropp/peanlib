import NativeHyper
import FactorView
namespace Peanlib.HyperTraceView
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.HyperView
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev RecPieces (ar br ak bk av bv i r R K z w j l:Nat) : Prop :=
  NPair (NLt j i) (NPair (NLt l i) (NPair (Cell ar br j r) (NPair (Cell ak bk j K)
    (NPair (Cell av bv j w) (NPair (Cell ar br l R) (NPair (Cell ak bk l w) (Cell av bv l z)))))))
abbrev RecRule (ar br ak bk av bv i r k z:Nat) : Prop :=
  ∀ R K, r=R+1→k=K+1→NEx fun w=>NEx fun j=>NEx fun l=>RecPieces ar br ak bk av bv i r R K z w j l
abbrev Rule (m ar br ak bk av bv i r k z:Nat) : Prop :=
  NPair (r=0→z=k+1) (NPair (r=1→k=0→z=m) (NPair (r=2→k=0→z=0)
    (NPair (NLt 2 r→k=0→z=1) (RecRule ar br ak bk av bv i r k z))))
abbrev Trace (m ar br ak bk av bv L:Nat) : Prop :=
  ∀ i r k z, NLt i L→Cell ar br i r→Cell ak bk i k→Cell av bv i z→Rule m ar br ak bk av bv i r k z
abbrev H (m r k z:Nat) : Prop :=
  NEx fun ar=>NEx fun br=>NEx fun ak=>NEx fun bk=>NEx fun av=>NEx fun bv=>NEx fun L=>NEx fun i=>
    NPair (Trace m ar br ak bk av bv L) (NPair (NLt i L) (NPair (Cell ar br i r) (NPair (Cell ak bk i k) (Cell av bv i z))))
abbrev HTot := ∀ m r k:Nat, NEx (H m r k)
abbrev HUnique := ∀ m r k z w:Nat, H m r k z→H m r k w→z=w
abbrev HBase0 := ∀ m k:Nat, H m 0 k (k+1)
abbrev HBase1 := ∀ m:Nat,H m 1 0 m
abbrev HBase2 := ∀ m:Nat,H m 2 0 0
abbrev HBase3 := ∀ m r:Nat,H m (r+3) 0 1
abbrev HRec := ∀ m r k w z:Nat, H m (r+1) k w→H m r w z→H m (r+1) (k+1) z
abbrev HInv := ∀ m r k z:Nat,H m (r+1) (k+1) z→NEx fun w=>NPair (H m (r+1) k w) (H m r w z)
abbrev HVal0 := ∀ m k z:Nat,H m 0 k z→z=k+1
abbrev HVal1 := ∀ m z:Nat,H m 1 0 z→z=m
abbrev HVal2 := ∀ m z:Nat,H m 2 0 z→z=0
abbrev HVal3 := ∀ m r z:Nat,H m (r+3) 0 z→z=1
theorem witnessGiven (b0:HBase0) (b1:HBase1) (b2:HBase2) (b3:HBase3) (rec:HRec) (m r k:Nat) : H m r k (cleanHyper r m k) := by
  induction r generalizing k with
  | zero => rw [eqZero]; exact b0 m k
  | succ r ih =>
    induction k with
    | zero =>
      cases r with
      | zero => rw [eqOneZero]; exact b1 m
      | succ r =>
        cases r with
        | zero => rw [eqTwoZero]; exact b2 m
        | succ r => rw [eqLargeZero]; exact b3 m r
    | succ k ihk =>
      rw [eqRec]
      exact rec m r k (cleanHyper (r+1) m k) (cleanHyper r m (cleanHyper (r+1) m k)) ihk (ih _)
end Peanlib.HyperTraceView
#print axioms Peanlib.HyperTraceView.witnessGiven
