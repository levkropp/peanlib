import FinTupleIndex
import Mathlib.Data.Fin.SuccPredOrder
namespace Peanlib.FinOrderSuccExact
open Peanlib.FinTableBase Peanlib.FinTupleIndex
set_option linter.unusedVariables false
abbrev RevMot {n:Nat} (motive:Fin (n+1)→Sort u) (i:Fin (n+1)) (j:Nat):=(h:j<n+1)→i.val≤j→motive ⟨j,h⟩→motive i
abbrev RevBelow {n:Nat} (motive:Fin (n+1)→Sort u) (i:Fin (n+1)) (j:Nat):=Nat.below (motive:=RevMot motive i) j

def goBody {n:Nat} {motive:Fin (n+1)→Sort u} (step:∀ i:Fin n,motive i.succ→motive i.castSucc) (i:Fin (n+1)) (j:Nat) (f:RevBelow motive i j) (h:j<n+1) (h2:i.val≤j) (x:motive ⟨j,h⟩):motive i :=
 if hi:i.val=j then _root_.cast (congrArg motive (Fin.eq_of_val_eq hi.symm)) x
 else Nat.casesOn (motive:=fun j=> (h:j<n+1)→i.val≤j→motive ⟨j,h⟩→¬i.val=j→RevBelow motive i j→motive i) j
 (fun h h2 x hi _=>False.elim (hi (Nat.eq_zero_of_le_zero h2)))
 (fun j h h2 x hi f=>f.1 (Nat.lt_trans (Nat.lt_succ_self j) h) (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h2 hi)) (step ⟨j,Nat.lt_of_succ_lt_succ h⟩ x)) h h2 x hi f

def goCF {n:Nat} {motive:Fin (n+1)→Sort u} (step:∀ i:Fin n,motive i.succ→motive i.castSucc) (i:Fin (n+1)) (j:Nat) (h:j<n+1) (h2:i.val≤j) (x:motive ⟨j,h⟩):motive i :=
 Nat.brecOn (motive:=RevMot motive i) j (goBody step i) h h2 x

def reverseCF {n:Nat} {motive:Fin (n+1)→Sort u} (last:motive (Fin.last n)) (step:∀ i:Fin n,motive i.succ→motive i.castSucc) (i:Fin (n+1)):motive i:=goCF step i n (Nat.lt_succ_self _) (Nat.le_of_lt_succ i.isLt) last

def lastCasesCF {n:Nat} {motive:Fin (n+1)→Sort u} (last:motive (Fin.last n)) (step:∀ i:Fin n,motive i.castSucc) (i:Fin (n+1)):motive i:=reverseCF last (fun j _=>step j) i

def succCF {n:Nat} (i:Fin (n+1)):Fin (n+1):=@lastCasesCF n (fun _=>Fin (n+1)) (Fin.last n) Fin.succ i

theorem goSame {n:Nat} {motive:Fin (n+1)→Sort u} (step:∀ i:Fin n,motive i.succ→motive i.castSucc) (i:Fin (n+1)) (j:Nat) (h:j<n+1) (h2:i.val≤j) (x:motive ⟨j,h⟩) (e:i.val=j):
 goCF step i j h h2 x=_root_.cast (congrArg motive (Fin.eq_of_val_eq e.symm)) x := by
 cases j with
 | zero=>
   change goBody step i 0 PUnit.unit h h2 x = _
   unfold goBody
   rw [dif_pos e]
 | succ j=>
   change goBody step i (j+1) _ h h2 x = _
   unfold goBody
   rw [dif_pos e]

theorem goNext {n:Nat} {motive:Fin (n+1)→Sort u} (step:∀ i:Fin n,motive i.succ→motive i.castSucc) (i:Fin (n+1)) (j:Nat) (h:j+1<n+1) (h2:i.val≤j+1) (x:motive ⟨j+1,h⟩) (e:i.val≠j+1):
 goCF step i (j+1) h h2 x=goCF step i j (Nat.lt_trans (Nat.lt_succ_self j) h) (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h2 e)) (step ⟨j,Nat.lt_of_succ_lt_succ h⟩ x) := by
 change goBody step i (j+1) _ h h2 x = _
 unfold goBody
 rw [dif_neg e]
 rfl

theorem goCastSucc (c:Cert) {n:Nat} (i:Fin n) (j:Nat) (h:j<n+1) (h2:i.val≤j) (x:Fin (n+1)) (hs:i.val<j):
 @goCF n (fun _=>Fin (n+1)) (fun k _=>k.succ) i.castSucc j h h2 x=i.succ := by
 induction j generalizing x with
 | zero=>exact False.elim (Nat.not_lt_zero _ hs)
 | succ j ih=>
   have hn:i.val≠j+1:=ltNotEq c i.val (j+1) ((nLtIff _ _).mpr hs)
   rw [goNext _ _ _ _ _ _ hn]
   have hj:j<n:=Nat.lt_of_succ_lt_succ h
   have hh:i.val≤j:=Nat.le_of_lt_succ hs
   by_cases e:i.val=j
   · rw [goSame _ _ _ _ _ _ e]
     exact congrArg Fin.succ (show (⟨j,hj⟩:Fin n)=i from Fin.eq_of_val_eq e.symm)
   · exact ih (Nat.lt_trans (Nat.lt_succ_self j) h) hh _ (Nat.lt_of_le_of_ne hh e)

theorem succLast (c:Cert) (n:Nat):succCF (Fin.last n)=Fin.last n := by
 unfold succCF lastCasesCF reverseCF
 have e:(Fin.last n).val=n:=lastIndex c n (Fin.last n).val ((nLeIff _ _).mpr (Nat.le_refl _)) ((nLtIff _ _).mpr (Fin.last n).isLt)
 rw [goSame _ _ _ _ _ _ e]
 rfl

theorem succCastSucc (c:Cert) {n:Nat} (i:Fin n):succCF i.castSucc=i.succ := by
 unfold succCF lastCasesCF reverseCF
 exact goCastSucc c i n (Nat.lt_succ_self n) (Nat.le_of_lt i.isLt) (Fin.last n) i.isLt
end Peanlib.FinOrderSuccExact
#print axioms Peanlib.FinOrderSuccExact.goBody
#print axioms Peanlib.FinOrderSuccExact.goCF
#print axioms Peanlib.FinOrderSuccExact.reverseCF
#print axioms Peanlib.FinOrderSuccExact.lastCasesCF
#print axioms Peanlib.FinOrderSuccExact.succCF
#print axioms Peanlib.FinOrderSuccExact.goSame
#print axioms Peanlib.FinOrderSuccExact.goNext
#print axioms Peanlib.FinOrderSuccExact.goCastSucc
#print axioms Peanlib.FinOrderSuccExact.succLast
#print axioms Peanlib.FinOrderSuccExact.succCastSucc
open Lean Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 let .ok true := Kernel.isDefEq env {} (mkConst `Fin.lastCases [Level.param `u]) (mkConst `Peanlib.FinOrderSuccExact.lastCasesCF [Level.param `u]) | throwError "kernel rejected clean Fin.lastCases"
 IO.println "kernel Fin.lastCases definitional identity"