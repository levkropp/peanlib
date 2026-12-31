import AtomMoreHost
namespace Peanlib.EDSAtomIndex
open Peanlib.QuadClassRing
variable {R:Type u} [CommRing R]

private theorem addSwapMiddle (x s y t:Int) : Int.add (Int.add x s) (Int.add y t)=Int.add (Int.add x y) (Int.add s t) := by
  rw [q_int_add_assoc x s (Int.add y t),←q_int_add_assoc s y t,q_int_add_comm s y,q_int_add_assoc y s t,←q_int_add_assoc x y (Int.add s t)]

private theorem shiftSum (p q s:Int) : Int.add (Int.add (Int.mul (Int.ofNat 2) p) s) (Int.add (Int.mul (Int.ofNat 2) q) s)=Int.mul (Int.ofNat 2) (Int.add (Int.add p q) s) := by
  rw [addSwapMiddle,eds_even_sum_index,eds_double_add,←q_int_mul_add]

private theorem shiftSub (x y s:Int) : Int.add (Int.add x s) (Int.neg (Int.add y s))=Int.add x (Int.neg y) := by
  rw [q_int_neg_add,addSwapMiddle,q_int_sub_self]
  exact (q_int_add_comm _ 0).trans (q_int_zero_add _)

theorem shiftedAtom (W:Int→R) (p q s:Int) :
    atomCF W (Int.add (Int.mul (Int.ofNat 2) p) s) (Int.add (Int.mul (Int.ofNat 2) q) s)=W (Int.add (Int.add p q) s)*W (Int.add p (Int.neg q)) := by
  unfold atomCF
  exact congrArg₂ (·*·)
    (congrArg W ((congrArg (fun z:Int=>Int.tdiv z 2) (shiftSum p q s)).trans (halfDouble _)))
    (congrArg W ((congrArg (fun z:Int=>Int.tdiv z 2) ((shiftSub (Int.mul (Int.ofNat 2) p) (Int.mul (Int.ofNat 2) q) s).trans (eds_even_sub_index p q))).trans (halfDouble _)))

theorem rightShiftAtom (W:Int→R) (p s:Int) :
    atomCF W (Int.add (Int.mul (Int.ofNat 2) p) s) s=W (Int.add p s)*W p := by
  have e : Int.add (Int.mul (Int.ofNat 2) 0) s=s := (congrArg (fun z:Int=>Int.add z s) (q_int_mul_zero 2)).trans (q_int_zero_add s)
  have a : Int.add p 0=p := (q_int_add_comm p 0).trans (q_int_zero_add p)
  calc
    _ = atomCF W (Int.add (Int.mul (Int.ofNat 2) p) s) (Int.add (Int.mul (Int.ofNat 2) 0) s) := congrArg (atomCF W (Int.add (Int.mul (Int.ofNat 2) p) s)) e.symm
    _ = W (Int.add (Int.add p 0) s)*W (Int.add p (Int.neg 0)) := shiftedAtom W p 0 s
    _ = W (Int.add p s)*W p := congrArg₂ (·*·) (congrArg W (congrArg (fun z:Int=>Int.add z s) a)) (congrArg W (q_int_sub_zero p))

theorem exactRelChange (W:Int→R) (p q r s:Int) :
    IsEllipticNet.rel W p q r s = atomRelCF W (Int.add (Int.mul (Int.ofNat 2) p) s) (Int.add (Int.mul (Int.ofNat 2) q) s) (Int.add (Int.mul (Int.ofNat 2) r) s) s := by
  unfold IsEllipticNet.rel atomRelCF
  rw [shiftedAtom,shiftedAtom,shiftedAtom,rightShiftAtom,rightShiftAtom,rightShiftAtom]
  rw [mul_assoc (W (p+q+s)*W (p-q)),mul_assoc (W (p+r+s)*W (p-r)),mul_assoc (W (q+r+s)*W (q-r))]
  rw [mul_comm (W (q+r+s)*W (q-r))]
  rfl
private theorem shiftDoubleCancel (a d:Int) :
    Int.add (Int.mul (Int.ofNat 2) (Int.add a (Int.neg d))) (Int.mul (Int.ofNat 2) d) = Int.mul (Int.ofNat 2) a :=
  (q_int_mul_add (Int.ofNat 2) (Int.add a (Int.neg d)) d).symm.trans
    (congrArg (Int.mul (Int.ofNat 2)) (q_int_sub_add_cancel a d))

theorem exactRelDouble (W:Int→R)(a b c d:Int) :
    atomRelCF W (Int.mul (Int.ofNat 2) a) (Int.mul (Int.ofNat 2) b) (Int.mul (Int.ofNat 2) c) (Int.mul (Int.ofNat 2) d) =
    IsEllipticNet.rel W (Int.add a (Int.neg d)) (Int.add b (Int.neg d)) (Int.add c (Int.neg d)) (Int.mul (Int.ofNat 2) d) := by
  have h:=exactRelChange W (Int.add a (Int.neg d)) (Int.add b (Int.neg d)) (Int.add c (Int.neg d)) (Int.mul (Int.ofNat 2) d)
  rw [shiftDoubleCancel,shiftDoubleCancel,shiftDoubleCancel] at h
  exact h.symm
private theorem negShift (p s:Int) :
    Int.add (Int.mul (Int.ofNat 2) (Int.neg p)) (Int.neg s) = Int.neg (Int.add (Int.mul (Int.ofNat 2) p) s) :=
  (congrArg (fun z:Int=>Int.add z (Int.neg s)) (q_int_mul_neg (Int.ofNat 2) p)).trans
    (q_int_neg_add (Int.mul (Int.ofNat 2) p) s).symm

theorem exactRelAllNeg {W:Int→R}(odd:oddClean W)(p q r s:Int) :
    IsEllipticNet.rel W (Int.neg p) (Int.neg q) (Int.neg r) (Int.neg s) = IsEllipticNet.rel W p q r s := by
  calc
    _ = atomRelCF W (Int.add (Int.mul (Int.ofNat 2) (Int.neg p)) (Int.neg s))
         (Int.add (Int.mul (Int.ofNat 2) (Int.neg q)) (Int.neg s))
         (Int.add (Int.mul (Int.ofNat 2) (Int.neg r)) (Int.neg s)) (Int.neg s) := exactRelChange W _ _ _ _
    _ = atomRelCF W (Int.add (Int.mul (Int.ofNat 2) p) s) (Int.add (Int.mul (Int.ofNat 2) q) s)
         (Int.add (Int.mul (Int.ofNat 2) r) s) s := by
      rw [negShift,negShift,negShift,exactRelNeg1 odd,exactRelNeg2 odd,exactRelNeg3 odd,exactRelNeg4]
    _ = _ := (exactRelChange W p q r s).symm
#print axioms negShift
#print axioms exactRelAllNeg
#print axioms shiftDoubleCancel
#print axioms exactRelDouble
#print axioms addSwapMiddle
#print axioms shiftSum
#print axioms shiftSub
#print axioms shiftedAtom
#print axioms rightShiftAtom
#print axioms exactRelChange
end Peanlib.EDSAtomIndex
