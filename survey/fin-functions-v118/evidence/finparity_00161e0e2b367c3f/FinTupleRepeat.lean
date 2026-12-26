import FinTableBase
import Mathlib.Data.Fin.Tuple.Basic
namespace Peanlib.FinTupleRepeat
open Peanlib.FinTableBase
abbrev Cert := ∀ m n x xr q qp r rp rr:Nat,
  x+xr+1=m*n → n*q+r=x → n*qp+rp=xr → NLt r n → NLt rp n → r+rr+1=n → rp=rr
theorem addSub {x y:Nat} (h:x≤y) : x+(y-x)=y := by
  obtain ⟨z,e⟩ := Nat.le.dest h
  exact (congrArg (Nat.add x) (readSub e)).symm.trans e
theorem splitFuel (m:Nat) (hm:0<m) (fuel n:Nat) (hn:n<fuel) :
    m*Nat.div.go m hm fuel n hn+Nat.modCore.go m hm fuel n hn=n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go,Nat.modCore.go]
    by_cases h:m≤n
    · rw [dif_pos h,dif_pos h,Nat.mul_succ,Nat.add_comm (_*_),Nat.add_assoc]
      exact (congrArg (Nat.add m) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h,dif_neg h]
      exact Nat.zero_add _
theorem splitCore {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+Nat.modCore n m=n := by
  change m*Nat.div n m+Nat.modCore n m=n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm,dif_pos hm]
  exact splitFuel m hm _ n _
theorem remSmall {m n:Nat} (h:n<m) : Nat.modCore n m=n := by
  have hm:0<m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm,Nat.modCore.go,dif_neg (Nat.not_le_of_lt h)]
theorem splitNat {m:Nat} (hm:0<m) (n:Nat) : m*(n/m)+n%m=n := by
  have e : n%m=Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m≤n.succ then Nat.modCore n.succ m else n.succ)=_
      by_cases h:m≤n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (Nat.add (m*(n/m))) e).trans (splitCore hm n)
theorem modPos {m n:Nat} (i:Fin (m*n)) : 0<n :=
  Nat.pos_of_ne_zero (fun e=>Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt ((congrArg (Nat.mul m) e).trans rfl)))
def modNatCF {m n:Nat} (i:Fin (m*n)) : Fin n := ⟨i.val%n,Nat.mod_lt _ (modPos i)⟩
def repeatCF {n:Nat} {α:Sort u} (m:Nat) (a:Fin n→α) (i:Fin (m*n)) : α := a (modNatCF i)
theorem revPair {n:Nat} (i:Fin n) : i.val+i.rev.val+1=n :=
  (Nat.add_assoc i.val i.rev.val 1).trans ((congrArg (Nat.add i.val) (Nat.add_comm i.rev.val 1)).trans
  ((Nat.add_assoc i.val 1 i.rev.val).symm.trans (addSub (Nat.succ_le_of_lt i.isLt))))
theorem modReverse (cert:Cert) {m n:Nat} (i:Fin (m*n)) : modNatCF i.rev=(modNatCF i).rev :=
  Fin.eq_of_val_eq (cert m n i.val i.rev.val (i.val/n) (i.rev.val/n) (modNatCF i).val (modNatCF i.rev).val (modNatCF i).rev.val
    (revPair i) (splitNat (modPos i) i.val) (splitNat (modPos i) i.rev.val)
    ((nLtIff _ _).mpr (modNatCF i).isLt) ((nLtIff _ _).mpr (modNatCF i.rev).isLt) (revPair (modNatCF i)))
theorem repeatReverse (cert:Cert) {m n:Nat} {α:Sort u} (a:Fin n→α) (k:Fin (m*n)) :
    repeatCF m a k.rev=repeatCF m (a∘Fin.rev) k := congrArg a (modReverse cert k)
end Peanlib.FinTupleRepeat
#print axioms Peanlib.FinTupleRepeat.addSub
#print axioms Peanlib.FinTupleRepeat.splitFuel
#print axioms Peanlib.FinTupleRepeat.splitCore
#print axioms Peanlib.FinTupleRepeat.remSmall
#print axioms Peanlib.FinTupleRepeat.splitNat
#print axioms Peanlib.FinTupleRepeat.modPos
#print axioms Peanlib.FinTupleRepeat.modNatCF
#print axioms Peanlib.FinTupleRepeat.repeatCF
#print axioms Peanlib.FinTupleRepeat.revPair
#print axioms Peanlib.FinTupleRepeat.modReverse
#print axioms Peanlib.FinTupleRepeat.repeatReverse
open Lean Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst `Fin.modNat) (mkConst `Peanlib.FinTupleRepeat.modNatCF) | throwError "kernel rejected Fin.modNat definition"
  let .ok true := Kernel.isDefEq env {} (mkConst `Fin.repeat [Level.param `u]) (mkConst `Peanlib.FinTupleRepeat.repeatCF [Level.param `u]) | throwError "kernel rejected Fin.repeat definition"
  IO.println "kernel Fin modNat/repeat definitional identity"

