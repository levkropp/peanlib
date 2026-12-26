import Replay
import BinaryBitwiseSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096
namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryBits Peanlib.ScopeListSum
theorem PosNum_shiftl_succ_eq_bit0_shiftl (a:PosNum) (n:Nat) : PosNum.shiftl a n.succ=PosNum.bit0 (PosNum.shiftl a n) := by
  have B : BinaryCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a b p n e f P N h k
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no (claim a b p n e f P N h k))
    · intro a b p h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>claim a b p h no))
    · intro a b n h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>claim a b n h no)))
    · intro a d q r h hr no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>claim a d q r h hr no))))
    · intro a d q r t h hr he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>claim a d q r t h hr he no)))))
    · intro a d q r e hr he hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a d q r e hr he hb no))))))
    · intro a d hp no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a d hp no)))))))
    · intro a d q r p z h k no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>claim a d q r p z h k no))))))))
    · intro a b h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>no (claim a b h))))))))))
    · intro d a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim d a no))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a no)))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun claim _=>claim a no))))))))))))
    · intro a p h hp
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun claim _=>no (claim a p h hp))))))))))))))
  have K : CmpCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a b e f h he hf no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun claim _=>claim a b e f h he hf no))))))))))))))
    · intro a b e f h hef no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun claim _=>claim a b e f h hef no)))))))))))))))
    · intro a e h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun claim _=>claim a e h no))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun claim _=>claim a b h no)))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun claim _=>claim a b h no))))))))))))))))))
    · intro a b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun claim _=>claim a b no)))))))))))))))))))
  have G : GcdCert := by
    refine ⟨B,K,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a e he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun claim _=>claim a e he no))))))))))))))))))))
    · intro a p e ha he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun claim _=>claim a p e ha he no)))))))))))))))))))))
    · intro a b p q ha hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun claim _=>claim a b p q ha hb no))))))))))))))))))))))
    · intro a b hab h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun claim _=>no (claim a b hab h))))))))))))))))))))))))
    · intro a b p q r ha hab hr hsplit hbound no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun claim _=>claim a b p q r ha hab hr hsplit hbound no))))))))))))))))))))))))
    · intro a b q r g hr hsplit hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun claim _=>claim a b q r g hr hsplit hg no)))))))))))))))))))))))))
    · intro b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun claim _=>claim b no))))))))))))))))))))))))))
    · intro a b g hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun claim _=>claim a b g hg no)))))))))))))))))))))))))))
    · intro b n no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun claim _=>claim b n no))))))))))))))))))))))))))))
    · intro a n m x y ha hnm hx hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun claim _=>claim a n m x y ha hnm hx hy no)))))))))))))))))))))))))))))
    · intro a n x hx m y hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun claim _=>claim a n x hx m y hy no))))))))))))))))))))))))))))))
  have C : CastCert := by
    refine ⟨G,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun claim _=>no (claim a))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))))
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun _ claim=>no (claim a))))))))))))))))))))))))))))))))))))))
  exact pShiftNextCF C a n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PosNum.shiftl_succ_eq_bit0_shiftl
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PosNum_shiftl_succ_eq_bit0_shiftl
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PosNum.shiftl_succ_eq_bit0_shiftl"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PosNum_shiftl_succ_eq_bit0_shiftl
 unless ax.isEmpty do throwError "Axioms in PosNum.shiftl_succ_eq_bit0_shiftl: {ax}"
 logInfo "exact zero-axiom: PosNum.shiftl_succ_eq_bit0_shiftl"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryBits Peanlib.ScopeListSum
theorem Num_castNum_shiftLeft (a:Num) (n:Nat) : nVal (Num.shiftl a n)=Nat.shiftLeft (nVal a) n := by
  have B : BinaryCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a b p n e f P N h k
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no (claim a b p n e f P N h k))
    · intro a b p h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>claim a b p h no))
    · intro a b n h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>claim a b n h no)))
    · intro a d q r h hr no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>claim a d q r h hr no))))
    · intro a d q r t h hr he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>claim a d q r t h hr he no)))))
    · intro a d q r e hr he hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a d q r e hr he hb no))))))
    · intro a d hp no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a d hp no)))))))
    · intro a d q r p z h k no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>claim a d q r p z h k no))))))))
    · intro a b h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>no (claim a b h))))))))))
    · intro d a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim d a no))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a no)))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun claim _=>claim a no))))))))))))
    · intro a p h hp
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun claim _=>no (claim a p h hp))))))))))))))
  have K : CmpCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a b e f h he hf no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun claim _=>claim a b e f h he hf no))))))))))))))
    · intro a b e f h hef no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun claim _=>claim a b e f h hef no)))))))))))))))
    · intro a e h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun claim _=>claim a e h no))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun claim _=>claim a b h no)))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun claim _=>claim a b h no))))))))))))))))))
    · intro a b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun claim _=>claim a b no)))))))))))))))))))
  have G : GcdCert := by
    refine ⟨B,K,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a e he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun claim _=>claim a e he no))))))))))))))))))))
    · intro a p e ha he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun claim _=>claim a p e ha he no)))))))))))))))))))))
    · intro a b p q ha hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun claim _=>claim a b p q ha hb no))))))))))))))))))))))
    · intro a b hab h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun claim _=>no (claim a b hab h))))))))))))))))))))))))
    · intro a b p q r ha hab hr hsplit hbound no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun claim _=>claim a b p q r ha hab hr hsplit hbound no))))))))))))))))))))))))
    · intro a b q r g hr hsplit hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun claim _=>claim a b q r g hr hsplit hg no)))))))))))))))))))))))))
    · intro b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun claim _=>claim b no))))))))))))))))))))))))))
    · intro a b g hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun claim _=>claim a b g hg no)))))))))))))))))))))))))))
    · intro b n no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun claim _=>claim b n no))))))))))))))))))))))))))))
    · intro a n m x y ha hnm hx hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun claim _=>claim a n m x y ha hnm hx hy no)))))))))))))))))))))))))))))
    · intro a n x hx m y hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun claim _=>claim a n x hx m y hy no))))))))))))))))))))))))))))))
  have C : CastCert := by
    refine ⟨G,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun claim _=>no (claim a))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))))
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun _ claim=>no (claim a))))))))))))))))))))))))))))))))))))))
  exact nShiftCF C a n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Num.castNum_shiftLeft
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.Num_castNum_shiftLeft
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Num.castNum_shiftLeft"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.Num_castNum_shiftLeft
 unless ax.isEmpty do throwError "Axioms in Num.castNum_shiftLeft: {ax}"
 logInfo "exact zero-axiom: Num.castNum_shiftLeft"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryBits Peanlib.ScopeListSum
theorem Num_castNum_shiftRight (a:Num) (n:Nat) : nVal (Num.shiftr a n)=Nat.shiftRight (nVal a) n := by
  have B : BinaryCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a b p n e f P N h k
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no (claim a b p n e f P N h k))
    · intro a b p h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>claim a b p h no))
    · intro a b n h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>claim a b n h no)))
    · intro a d q r h hr no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>claim a d q r h hr no))))
    · intro a d q r t h hr he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>claim a d q r t h hr he no)))))
    · intro a d q r e hr he hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a d q r e hr he hb no))))))
    · intro a d hp no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a d hp no)))))))
    · intro a d q r p z h k no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>claim a d q r p z h k no))))))))
    · intro a b h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>no (claim a b h))))))))))
    · intro d a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim d a no))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a no)))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun claim _=>claim a no))))))))))))
    · intro a p h hp
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun claim _=>no (claim a p h hp))))))))))))))
  have K : CmpCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a b e f h he hf no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun claim _=>claim a b e f h he hf no))))))))))))))
    · intro a b e f h hef no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun claim _=>claim a b e f h hef no)))))))))))))))
    · intro a e h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun claim _=>claim a e h no))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun claim _=>claim a b h no)))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun claim _=>claim a b h no))))))))))))))))))
    · intro a b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun claim _=>claim a b no)))))))))))))))))))
  have G : GcdCert := by
    refine ⟨B,K,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a e he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun claim _=>claim a e he no))))))))))))))))))))
    · intro a p e ha he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun claim _=>claim a p e ha he no)))))))))))))))))))))
    · intro a b p q ha hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun claim _=>claim a b p q ha hb no))))))))))))))))))))))
    · intro a b hab h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun claim _=>no (claim a b hab h))))))))))))))))))))))))
    · intro a b p q r ha hab hr hsplit hbound no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun claim _=>claim a b p q r ha hab hr hsplit hbound no))))))))))))))))))))))))
    · intro a b q r g hr hsplit hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun claim _=>claim a b q r g hr hsplit hg no)))))))))))))))))))))))))
    · intro b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun claim _=>claim b no))))))))))))))))))))))))))
    · intro a b g hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun claim _=>claim a b g hg no)))))))))))))))))))))))))))
    · intro b n no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun claim _=>claim b n no))))))))))))))))))))))))))))
    · intro a n m x y ha hnm hx hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun claim _=>claim a n m x y ha hnm hx hy no)))))))))))))))))))))))))))))
    · intro a n x hx m y hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun claim _=>claim a n x hx m y hy no))))))))))))))))))))))))))))))
  have C : CastCert := by
    refine ⟨G,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun claim _=>no (claim a))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))))
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun _ claim=>no (claim a))))))))))))))))))))))))))))))))))))))
  exact nShiftrCF C a n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Num.castNum_shiftRight
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.Num_castNum_shiftRight
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Num.castNum_shiftRight"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.Num_castNum_shiftRight
 unless ax.isEmpty do throwError "Axioms in Num.castNum_shiftRight: {ax}"
 logInfo "exact zero-axiom: Num.castNum_shiftRight"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryBits Peanlib.ScopeListSum
theorem Num_castNum_testBit (a:Num) (n:Nat) : Num.testBit a n=cleanTest (nVal a) n := by
  have B : BinaryCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a b p n e f P N h k
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no (claim a b p n e f P N h k))
    · intro a b p h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>claim a b p h no))
    · intro a b n h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>claim a b n h no)))
    · intro a d q r h hr no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>claim a d q r h hr no))))
    · intro a d q r t h hr he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>claim a d q r t h hr he no)))))
    · intro a d q r e hr he hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a d q r e hr he hb no))))))
    · intro a d hp no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a d hp no)))))))
    · intro a d q r p z h k no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>claim a d q r p z h k no))))))))
    · intro a b h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>no (claim a b h))))))))))
    · intro d a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim d a no))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a no)))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun claim _=>claim a no))))))))))))
    · intro a p h hp
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun claim _=>no (claim a p h hp))))))))))))))
  have K : CmpCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a b e f h he hf no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun claim _=>claim a b e f h he hf no))))))))))))))
    · intro a b e f h hef no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun claim _=>claim a b e f h hef no)))))))))))))))
    · intro a e h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun claim _=>claim a e h no))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun claim _=>claim a b h no)))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun claim _=>claim a b h no))))))))))))))))))
    · intro a b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun claim _=>claim a b no)))))))))))))))))))
  have G : GcdCert := by
    refine ⟨B,K,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a e he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun claim _=>claim a e he no))))))))))))))))))))
    · intro a p e ha he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun claim _=>claim a p e ha he no)))))))))))))))))))))
    · intro a b p q ha hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun claim _=>claim a b p q ha hb no))))))))))))))))))))))
    · intro a b hab h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun claim _=>no (claim a b hab h))))))))))))))))))))))))
    · intro a b p q r ha hab hr hsplit hbound no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun claim _=>claim a b p q r ha hab hr hsplit hbound no))))))))))))))))))))))))
    · intro a b q r g hr hsplit hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun claim _=>claim a b q r g hr hsplit hg no)))))))))))))))))))))))))
    · intro b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun claim _=>claim b no))))))))))))))))))))))))))
    · intro a b g hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun claim _=>claim a b g hg no)))))))))))))))))))))))))))
    · intro b n no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun claim _=>claim b n no))))))))))))))))))))))))))))
    · intro a n m x y ha hnm hx hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun claim _=>claim a n m x y ha hnm hx hy no)))))))))))))))))))))))))))))
    · intro a n x hx m y hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun claim _=>claim a n x hx m y hy no))))))))))))))))))))))))))))))
  have C : CastCert := by
    refine ⟨G,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun claim _=>no (claim a))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))))
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun _ claim=>no (claim a))))))))))))))))))))))))))))))))))))))
  exact nTestCF C a n
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Num.castNum_testBit
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.Num_castNum_testBit
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Num.castNum_testBit"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.Num_castNum_testBit
 unless ax.isEmpty do throwError "Axioms in Num.castNum_testBit: {ax}"
 logInfo "exact zero-axiom: Num.castNum_testBit"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryBits Peanlib.ScopeListSum
theorem Num_castNum_or (a b:Num) : nVal (nLorClean a b)=cleanNatBitwise or (nVal a) (nVal b) := by
  have B : BinaryCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a b p n e f P N h k
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no (claim a b p n e f P N h k))
    · intro a b p h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>claim a b p h no))
    · intro a b n h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>claim a b n h no)))
    · intro a d q r h hr no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>claim a d q r h hr no))))
    · intro a d q r t h hr he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>claim a d q r t h hr he no)))))
    · intro a d q r e hr he hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a d q r e hr he hb no))))))
    · intro a d hp no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a d hp no)))))))
    · intro a d q r p z h k no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>claim a d q r p z h k no))))))))
    · intro a b h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>no (claim a b h))))))))))
    · intro d a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim d a no))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a no)))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun claim _=>claim a no))))))))))))
    · intro a p h hp
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun claim _=>no (claim a p h hp))))))))))))))
  have K : CmpCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a b e f h he hf no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun claim _=>claim a b e f h he hf no))))))))))))))
    · intro a b e f h hef no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun claim _=>claim a b e f h hef no)))))))))))))))
    · intro a e h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun claim _=>claim a e h no))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun claim _=>claim a b h no)))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun claim _=>claim a b h no))))))))))))))))))
    · intro a b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun claim _=>claim a b no)))))))))))))))))))
  have G : GcdCert := by
    refine ⟨B,K,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a e he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun claim _=>claim a e he no))))))))))))))))))))
    · intro a p e ha he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun claim _=>claim a p e ha he no)))))))))))))))))))))
    · intro a b p q ha hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun claim _=>claim a b p q ha hb no))))))))))))))))))))))
    · intro a b hab h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun claim _=>no (claim a b hab h))))))))))))))))))))))))
    · intro a b p q r ha hab hr hsplit hbound no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun claim _=>claim a b p q r ha hab hr hsplit hbound no))))))))))))))))))))))))
    · intro a b q r g hr hsplit hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun claim _=>claim a b q r g hr hsplit hg no)))))))))))))))))))))))))
    · intro b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun claim _=>claim b no))))))))))))))))))))))))))
    · intro a b g hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun claim _=>claim a b g hg no)))))))))))))))))))))))))))
    · intro b n no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun claim _=>claim b n no))))))))))))))))))))))))))))
    · intro a n m x y ha hnm hx hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun claim _=>claim a n m x y ha hnm hx hy no)))))))))))))))))))))))))))))
    · intro a n x hx m y hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun claim _=>claim a n x hx m y hy no))))))))))))))))))))))))))))))
  have C : CastCert := by
    refine ⟨G,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun claim _=>no (claim a))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))))
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun _ claim=>no (claim a))))))))))))))))))))))))))))))))))))))
  exact lorCF C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Num.castNum_or
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.Num_castNum_or
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Num.castNum_or"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.Num_castNum_or
 unless ax.isEmpty do throwError "Axioms in Num.castNum_or: {ax}"
 logInfo "exact zero-axiom: Num.castNum_or"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryBits Peanlib.ScopeListSum
theorem Num_castNum_and (a b:Num) : nVal (nLandClean a b)=cleanNatBitwise and (nVal a) (nVal b) := by
  have B : BinaryCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a b p n e f P N h k
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no (claim a b p n e f P N h k))
    · intro a b p h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>claim a b p h no))
    · intro a b n h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>claim a b n h no)))
    · intro a d q r h hr no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>claim a d q r h hr no))))
    · intro a d q r t h hr he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>claim a d q r t h hr he no)))))
    · intro a d q r e hr he hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a d q r e hr he hb no))))))
    · intro a d hp no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a d hp no)))))))
    · intro a d q r p z h k no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>claim a d q r p z h k no))))))))
    · intro a b h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>no (claim a b h))))))))))
    · intro d a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim d a no))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a no)))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun claim _=>claim a no))))))))))))
    · intro a p h hp
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun claim _=>no (claim a p h hp))))))))))))))
  have K : CmpCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a b e f h he hf no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun claim _=>claim a b e f h he hf no))))))))))))))
    · intro a b e f h hef no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun claim _=>claim a b e f h hef no)))))))))))))))
    · intro a e h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun claim _=>claim a e h no))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun claim _=>claim a b h no)))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun claim _=>claim a b h no))))))))))))))))))
    · intro a b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun claim _=>claim a b no)))))))))))))))))))
  have G : GcdCert := by
    refine ⟨B,K,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a e he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun claim _=>claim a e he no))))))))))))))))))))
    · intro a p e ha he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun claim _=>claim a p e ha he no)))))))))))))))))))))
    · intro a b p q ha hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun claim _=>claim a b p q ha hb no))))))))))))))))))))))
    · intro a b hab h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun claim _=>no (claim a b hab h))))))))))))))))))))))))
    · intro a b p q r ha hab hr hsplit hbound no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun claim _=>claim a b p q r ha hab hr hsplit hbound no))))))))))))))))))))))))
    · intro a b q r g hr hsplit hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun claim _=>claim a b q r g hr hsplit hg no)))))))))))))))))))))))))
    · intro b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun claim _=>claim b no))))))))))))))))))))))))))
    · intro a b g hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun claim _=>claim a b g hg no)))))))))))))))))))))))))))
    · intro b n no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun claim _=>claim b n no))))))))))))))))))))))))))))
    · intro a n m x y ha hnm hx hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun claim _=>claim a n m x y ha hnm hx hy no)))))))))))))))))))))))))))))
    · intro a n x hx m y hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun claim _=>claim a n x hx m y hy no))))))))))))))))))))))))))))))
  have C : CastCert := by
    refine ⟨G,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun claim _=>no (claim a))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))))
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun _ claim=>no (claim a))))))))))))))))))))))))))))))))))))))
  exact landCF C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Num.castNum_and
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.Num_castNum_and
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Num.castNum_and"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.Num_castNum_and
 unless ax.isEmpty do throwError "Axioms in Num.castNum_and: {ax}"
 logInfo "exact zero-axiom: Num.castNum_and"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryBits Peanlib.ScopeListSum
theorem Num_castNum_ldiff (a b:Num) : nVal (nLdiffClean a b)=cleanNatBitwise diffBool (nVal a) (nVal b) := by
  have B : BinaryCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a b p n e f P N h k
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no (claim a b p n e f P N h k))
    · intro a b p h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>claim a b p h no))
    · intro a b n h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>claim a b n h no)))
    · intro a d q r h hr no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>claim a d q r h hr no))))
    · intro a d q r t h hr he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>claim a d q r t h hr he no)))))
    · intro a d q r e hr he hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a d q r e hr he hb no))))))
    · intro a d hp no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a d hp no)))))))
    · intro a d q r p z h k no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>claim a d q r p z h k no))))))))
    · intro a b h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>no (claim a b h))))))))))
    · intro d a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim d a no))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a no)))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun claim _=>claim a no))))))))))))
    · intro a p h hp
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun claim _=>no (claim a p h hp))))))))))))))
  have K : CmpCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a b e f h he hf no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun claim _=>claim a b e f h he hf no))))))))))))))
    · intro a b e f h hef no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun claim _=>claim a b e f h hef no)))))))))))))))
    · intro a e h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun claim _=>claim a e h no))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun claim _=>claim a b h no)))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun claim _=>claim a b h no))))))))))))))))))
    · intro a b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun claim _=>claim a b no)))))))))))))))))))
  have G : GcdCert := by
    refine ⟨B,K,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a e he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun claim _=>claim a e he no))))))))))))))))))))
    · intro a p e ha he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun claim _=>claim a p e ha he no)))))))))))))))))))))
    · intro a b p q ha hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun claim _=>claim a b p q ha hb no))))))))))))))))))))))
    · intro a b hab h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun claim _=>no (claim a b hab h))))))))))))))))))))))))
    · intro a b p q r ha hab hr hsplit hbound no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun claim _=>claim a b p q r ha hab hr hsplit hbound no))))))))))))))))))))))))
    · intro a b q r g hr hsplit hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun claim _=>claim a b q r g hr hsplit hg no)))))))))))))))))))))))))
    · intro b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun claim _=>claim b no))))))))))))))))))))))))))
    · intro a b g hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun claim _=>claim a b g hg no)))))))))))))))))))))))))))
    · intro b n no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun claim _=>claim b n no))))))))))))))))))))))))))))
    · intro a n m x y ha hnm hx hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun claim _=>claim a n m x y ha hnm hx hy no)))))))))))))))))))))))))))))
    · intro a n x hx m y hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun claim _=>claim a n x hx m y hy no))))))))))))))))))))))))))))))
  have C : CastCert := by
    refine ⟨G,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun claim _=>no (claim a))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))))
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun _ claim=>no (claim a))))))))))))))))))))))))))))))))))))))
  exact ldiffCF C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Num.castNum_ldiff
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.Num_castNum_ldiff
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Num.castNum_ldiff"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.Num_castNum_ldiff
 unless ax.isEmpty do throwError "Axioms in Num.castNum_ldiff: {ax}"
 logInfo "exact zero-axiom: Num.castNum_ldiff"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryBits Peanlib.ScopeListSum
theorem Num_castNum_xor (a b:Num) : nVal (Num.lxor a b)=cleanNatBitwise xor (nVal a) (nVal b) := by
  have B : BinaryCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a b p n e f P N h k
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no (claim a b p n e f P N h k))
    · intro a b p h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>claim a b p h no))
    · intro a b n h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>claim a b n h no)))
    · intro a d q r h hr no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>claim a d q r h hr no))))
    · intro a d q r t h hr he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>claim a d q r t h hr he no)))))
    · intro a d q r e hr he hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a d q r e hr he hb no))))))
    · intro a d hp no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a d hp no)))))))
    · intro a d q r p z h k no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>claim a d q r p z h k no))))))))
    · intro a b h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>no (claim a b h))))))))))
    · intro d a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim d a no))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a no)))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun claim _=>claim a no))))))))))))
    · intro a p h hp
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun claim _=>no (claim a p h hp))))))))))))))
  have K : CmpCert := by
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · intro a b e f h he hf no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun claim _=>claim a b e f h he hf no))))))))))))))
    · intro a b e f h hef no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun claim _=>claim a b e f h hef no)))))))))))))))
    · intro a e h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun claim _=>claim a e h no))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun claim _=>claim a b h no)))))))))))))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun claim _=>claim a b h no))))))))))))))))))
    · intro a b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun claim _=>claim a b no)))))))))))))))))))
  have G : GcdCert := by
    refine ⟨B,K,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a e he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun claim _=>claim a e he no))))))))))))))))))))
    · intro a p e ha he no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun claim _=>claim a p e ha he no)))))))))))))))))))))
    · intro a b p q ha hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun claim _=>claim a b p q ha hb no))))))))))))))))))))))
    · intro a b hab h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun claim _=>no (claim a b hab h))))))))))))))))))))))))
    · intro a b p q r ha hab hr hsplit hbound no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun claim _=>claim a b p q r ha hab hr hsplit hbound no))))))))))))))))))))))))
    · intro a b q r g hr hsplit hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun claim _=>claim a b q r g hr hsplit hg no)))))))))))))))))))))))))
    · intro b no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun claim _=>claim b no))))))))))))))))))))))))))
    · intro a b g hg no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun claim _=>claim a b g hg no)))))))))))))))))))))))))))
    · intro b n no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun claim _=>claim b n no))))))))))))))))))))))))))))
    · intro a n m x y ha hnm hx hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun claim _=>claim a n m x y ha hnm hx hy no)))))))))))))))))))))))))))))
    · intro a n x hx m y hy no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun claim _=>claim a n x hx m y hy no))))))))))))))))))))))))))))))
  have C : CastCert := by
    refine ⟨G,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun claim _=>no (claim a))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun claim _=>no (claim a b)))))))))))))))))))))))))))))))))))))
    · intro a b
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun claim _=>no (claim a b))))))))))))))))))))))))))))))))))))))
    · intro a
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ t23=>t23 (fun _ t24=>t24 (fun _ t25=>t25 (fun _ t26=>t26 (fun _ t27=>t27 (fun _ t28=>t28 (fun _ t29=>t29 (fun _ t30=>t30 (fun _ t31=>t31 (fun _ t32=>t32 (fun _ t33=>t33 (fun _ t34=>t34 (fun _ t35=>t35 (fun _ claim=>no (claim a))))))))))))))))))))))))))))))))))))))
  exact xorCF C a b
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Num.castNum_xor
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.Num_castNum_xor
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Num.castNum_xor"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.Num_castNum_xor
 unless ax.isEmpty do throwError "Axioms in Num.castNum_xor: {ax}"
 logInfo "exact zero-axiom: Num.castNum_xor"
