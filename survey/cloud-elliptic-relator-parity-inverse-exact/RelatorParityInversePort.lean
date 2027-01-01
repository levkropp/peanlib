import RelatorChangePort
import IntDivGraph
namespace Peanlib.EDSParityInverse
open Peanlib.EDSAtomIndex Peanlib.QuadClassRing Peanlib.SignedEncoding Peanlib.SignedCongr Peanlib.SignedDiv
universe u
private theorem parityShift (a d:Int) (h:Int.emod d 2=Int.emod a 2) :
    Int.add (Int.mul (Int.ofNat 2) (Int.ediv (Int.sub a d) 2)) d = a := by
  have hm : Int.ModEq (Int.ofNat 2) a d := h.symm
  have hc : rawCongr (encode (Int.ofNat 2)) (encode a) (encode d) := by
    apply (rawModEq _ _ _).mpr
    rw [decode_encode,decode_encode,decode_encode]
    exact hm
  obtain ⟨k,hk⟩ := (rawCongrDecode _ _ _).mp hc
  rw [decode_encode,decode_encode,decode_encode] at hk
  have he : Int.sub a d = Int.mul (Int.ofNat 2) k := by
    rw [hk]
    change Int.add (Int.add d (Int.mul (Int.ofNat 2) k)) (Int.neg d)=_
    rw [q_int_add_comm d _,q_int_add_assoc,q_int_sub_self]
    exact (q_int_add_comm _ (Int.ofNat 0)).trans (q_int_zero_add _)
  have hq := edivExact (Int.ofNat 2) (Int.sub a d) ⟨k,he⟩
  calc
    _=Int.add (Int.sub a d) d:=congrArg (fun z:Int=>Int.add z d) hq.symm
    _=a:=q_int_sub_add_cancel a d
theorem atomRelEq {R:Type u} [CommRing R] (W:Int→R) {a b c d:Int}
    (parity:Int.emod d 2=Int.emod a 2 ∧ Int.emod d 2=Int.emod b 2 ∧ Int.emod d 2=Int.emod c 2) :
    atomRelCF W a b c d=IsEllipticNet.rel W (Int.ediv (Int.sub a d) 2) (Int.ediv (Int.sub b d) 2) (Int.ediv (Int.sub c d) 2) d := by
  have h:=exactRelChange W (Int.ediv (Int.sub a d) 2) (Int.ediv (Int.sub b d) 2) (Int.ediv (Int.sub c d) 2) d
  rw [parityShift a d parity.1,parityShift b d parity.2.1,parityShift c d parity.2.2] at h
  exact h.symm
private theorem swapMiddle (x y z w:Int) :
    Int.add (Int.add x y) (Int.add z w)=Int.add (Int.add x z) (Int.add y w) := by
  rw [q_int_add_assoc x y (Int.add z w),←q_int_add_assoc y z w,q_int_add_comm y z,q_int_add_assoc z y w,←q_int_add_assoc x z (Int.add y w)]
private theorem doubleAdd (x:Int) : Int.add x x=Int.mul (Int.ofNat 2) x := by
  have e:=q_int_add_mul (Int.ofNat 1) (Int.ofNat 1) x
  rw [q_int_one_mul] at e
  exact e.symm
private theorem evenTotal (a b c d:Int)
    (parity:Int.emod d 2=Int.emod a 2 ∧ Int.emod d 2=Int.emod b 2 ∧ Int.emod d 2=Int.emod c 2) :
    Int.mul (Int.ofNat 2) (Int.ediv (Int.add (Int.add (Int.add a b) c) d) 2)=Int.add (Int.add (Int.add a b) c) d := by
  let p:=Int.ediv (Int.sub a d) 2
  let q:=Int.ediv (Int.sub b d) 2
  let r:=Int.ediv (Int.sub c d) 2
  have pa:=parityShift a d parity.1
  have qb:=parityShift b d parity.2.1
  have rc:=parityShift c d parity.2.2
  have eq : Int.add (Int.add (Int.add a b) c) d =
      Int.mul (Int.ofNat 2) (Int.add (Int.add (Int.add p q) d) (Int.add r d)) := by
    calc
      _=Int.add (Int.add a b) (Int.add c d) := q_int_add_assoc (Int.add a b) c d
      _=Int.add (Int.add (Int.add (Int.mul (Int.ofNat 2) p) d) (Int.add (Int.mul (Int.ofNat 2) q) d))
           (Int.add (Int.add (Int.mul (Int.ofNat 2) r) d) d) :=
        congrArg₂ Int.add (congrArg₂ Int.add pa.symm qb.symm) (congrArg (fun t:Int=>Int.add t d) rc.symm)
      _=Int.add (Int.add (Int.add (Int.mul (Int.ofNat 2) p) (Int.mul (Int.ofNat 2) q)) (Int.add d d))
           (Int.add (Int.mul (Int.ofNat 2) r) (Int.add d d)) := congrArg₂ Int.add (swapMiddle _ _ _ _) (q_int_add_assoc _ _ _)
      _=_ := by rw [doubleAdd,←q_int_mul_add,←q_int_mul_add,←q_int_mul_add,←q_int_mul_add]
  exact (edivExact (Int.ofNat 2) _ ⟨_,eq⟩).symm
private theorem avgSum (a b c d h:Int)
    (H:Int.mul (Int.ofNat 2) h=Int.add (Int.add a b) (Int.add c d)) :
    Int.add (Int.sub h d) (Int.sub h c)=Int.add a b := by
  change Int.add (Int.add h (Int.neg d)) (Int.add h (Int.neg c))=_
  rw [swapMiddle,doubleAdd,H,←q_int_neg_add,q_int_add_comm d c,q_int_add_assoc,q_int_sub_self]
  exact (q_int_add_comm _ (Int.ofNat 0)).trans (q_int_zero_add _)
private theorem avgDiff (h c d:Int) :
    Int.add (Int.sub h d) (Int.neg (Int.sub h c))=Int.add c (Int.neg d) := by
  change Int.add (Int.add h (Int.neg d)) (Int.neg (Int.add h (Int.neg c)))=_
  rw [q_int_neg_add,swapMiddle,q_int_sub_self,q_int_zero_add]
  rw [q_int_add_comm]
  -- native double negation follows by two constructor cases
  congr 1
  cases c with
  | ofNat a=>cases a <;> rfl
  | negSucc a=>rfl
private theorem flipProduct {R:Type u} [CommRing R] (A B C D:R) :
    (A*D)*(C*B)=(A*B)*(C*D) := by
  calc
    _=A*((D*C)*B):=(mul_assoc A D (C*B)).trans (congrArg (A*·) (mul_assoc D C B).symm)
    _=A*(B*(C*D)):=congrArg (A*·) ((mul_comm (D*C) B).trans (congrArg (B*·) (mul_comm D C)))
    _=_:=(mul_assoc A B (C*D)).symm
private theorem avgAtomPair {R:Type u} [CommRing R] (W:Int→R) (h a b c d:Int)
    (H:Int.mul (Int.ofNat 2) h=Int.add (Int.add a b) (Int.add c d)) :
    atomCF W (Int.sub h d) (Int.sub h c)*atomCF W (Int.sub h b) (Int.sub h a)=
        atomCF W a b*atomCF W c d := by
  have H' : Int.mul (Int.ofNat 2) h=Int.add (Int.add c d) (Int.add a b) := H.trans (q_int_add_comm _ _)
  unfold atomCF
  rw [avgSum a b c d h H,avgSum c d a b h H',avgDiff,avgDiff]
  exact flipProduct _ _ _ _
theorem atomRelAvgSub {R:Type u} [CommRing R] (W:Int→R) {a b c d:Int}
    (parity:Int.emod d 2=Int.emod a 2 ∧ Int.emod d 2=Int.emod b 2 ∧ Int.emod d 2=Int.emod c 2) :
    let h:=Int.ediv (Int.add (Int.add (Int.add a b) c) d) 2
    atomRelCF W (Int.sub h d) (Int.sub h c) (Int.sub h b) (Int.sub h a)=atomRelCF W a b c d := by
  let h:=Int.ediv (Int.add (Int.add (Int.add a b) c) d) 2
  have H:Int.mul (Int.ofNat 2) h=Int.add (Int.add a b) (Int.add c d) :=
    (evenTotal a b c d parity).trans (q_int_add_assoc (Int.add a b) c d)
  have H2:Int.mul (Int.ofNat 2) h=Int.add (Int.add a c) (Int.add b d) := H.trans (swapMiddle a b c d)
  have H3:Int.mul (Int.ofNat 2) h=Int.add (Int.add b c) (Int.add a d) := by
    rw [H,q_int_add_comm a b,swapMiddle b a c d]
  change atomRelCF W (Int.sub h d) (Int.sub h c) (Int.sub h b) (Int.sub h a)=_
  unfold atomRelCF
  rw [avgAtomPair W h a b c d H,avgAtomPair W h a c b d H2,avgAtomPair W h b c a d H3,mul_comm (atomCF W b c)]
end Peanlib.EDSParityInverse
#print axioms Peanlib.EDSParityInverse.atomRelEq
#print axioms Peanlib.EDSParityInverse.atomRelAvgSub
