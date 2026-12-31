import PartrecUnbounded
import Lean.Util.CollectAxioms
namespace Peanlib.SemanticUpgrade.PartrecEvalSound
open Peanlib.PartrecEval Nat.Partrec.Code

theorem prec0Clean (pi:UnpairPair) (a b:Code) (u:Nat) : eval (.prec a b) (Nat.pair u 0) = eval a u := by
  rw [eval,Nat.unpaired,pi]
  rfl

theorem precSClean (pi:UnpairPair) (a b:Code) (u m:Nat) : eval (.prec a b) (Nat.pair u (m+1)) =
    (eval (.prec a b) (Nat.pair u m)).bind (fun y => eval b (Nat.pair u (Nat.pair m y))) := by
  rw [eval,Nat.unpaired,pi]
  rw [Nat.unpaired,pi]
  rfl

theorem addShift (i m:Nat) : i+(m+1)=i+1+m := (Nat.add_succ i m).trans (Nat.succ_add i m).symm

theorem nativeSoundTree (pi:UnpairPair) {k c n x} (h:Exec k c n x) : x ∈ eval c n := by
  induction h with
  | zero hn=>change 0 ∈ Part.some 0; exact Part.mem_some _
  | succ hn=>change _ ∈ Part.some _; exact Part.mem_some _
  | @left k n a b hn p=>
      rw [←p]
      change a ∈ Part.some (Nat.unpair (Nat.pair a b)).1
      rw [pi]
      exact Part.mem_some _
  | @right k n a b hn p=>
      rw [←p]
      change b ∈ Part.some (Nat.unpair (Nat.pair a b)).2
      rw [pi]
      exact Part.mem_some _
  | pair hn f g hf hg=>exact (pairNative _ _ _ _).mpr ⟨_,hf,_,hg,rfl⟩
  | comp hn f g hf hg=>exact (compNative _ _ _ _).mpr ⟨_,hf,hg⟩
  | prec0 hn p f hf=>rw [←p,prec0Clean pi];exact hf
  | precS hn p f g hf hg=>rw [←p,precSClean pi];exact Part.mem_bind hf hg
  | @find0 k n a u m hn p f hf=>
    rw [←p] at hf ⊢
    apply (findNative pi _ _ _ _).mpr
    refine ⟨0,⟨?_,?_⟩,Nat.zero_add m⟩
    · rw [Nat.zero_add]; exact hf
    · intro i hi; exact (Nat.not_lt_zero _ hi).elim
  | @findS k n a u m y x hn p f hy next hf hg=>
    rw [←p] at hf ⊢
    apply (findNative pi _ _ _ _).mp at hg; apply (findNative pi _ _ _ _).mpr
    obtain ⟨j,⟨hj,hprev⟩,he⟩:=hg
    refine ⟨j+1,⟨?_,?_⟩,(addShift j m).symm.trans he⟩
    · rw [←addShift j m]; exact hj
    · intro i hi
      cases i with
      | zero=>refine ⟨y,?_,hy⟩; rw [Nat.zero_add]; exact hf
      | succ i=>obtain ⟨z,hz,hz0⟩:=hprev (Nat.lt_of_succ_lt_succ hi)
                refine ⟨z,?_,hz0⟩; rw [←addShift i m]; exact hz

#print axioms prec0Clean
#print axioms precSClean
#print axioms addShift

theorem exact : ∀ {k : Nat} {c : Code} {n x : Nat}, evalCF k c n = some x → x ∈ eval c n := by
  intro k c n x h
  let cert := oldCert
  exact nativeSoundTree (pairInv cert) (execComplete (pairInv cert) (unpairInv cert) ⟨k,c⟩ n x h)

#print axioms Peanlib.PartrecEval.evalCF
#print axioms Peanlib.PartrecEval.execComplete
#print axioms Peanlib.PartrecEval.oldCert
#print axioms Peanlib.PartrecEval.pairInv
#print axioms Peanlib.PartrecEval.unpairInv
#print axioms nativeSoundTree
#print axioms exact
end Peanlib.SemanticUpgrade.PartrecEvalSound