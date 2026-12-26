import Replay
import BinaryBitwiseSupport
import MinFacDefeq
import Mathlib.Data.Num.Prime
set_option maxHeartbeats 0
set_option maxRecDepth 4096
namespace Peanlib.CheckedBinaryMinFac
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryBits Peanlib.Compare
theorem CC : CastCert := by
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
  exact C
noncomputable def pdvdDec (a b:PosNum) : Decidable (numDvd (.pos a) (.pos b)) :=
 @decidable_of_iff' (numDvd (.pos a) (.pos b)) (numModClean (.pos b) (.pos a)=.zero) (dvdModCF CC.g.bin (.pos a) (.pos b)) (instDecidableEqNum (numModClean (.pos b) (.pos a)) .zero)
noncomputable def pltDec (a b:PosNum) : Decidable (pLt a b) := instDecidableEqOrdering (pCmpClean a b) .lt
abbrev MB (f:Nat) := @Nat.below.{1} (fun _=>PosNum→PosNum) f
noncomputable def auxStep (n:PosNum) (f:Nat) (r:MB f) (k:PosNum) : PosNum :=
 (Nat.casesOn (motive:=fun f=>MB f→PosNum) f (fun _=>n)
   (fun _ r=>@ite PosNum (pLt n (k.bit1*k.bit1)) (pltDec n (k.bit1*k.bit1)) n
      (@ite PosNum (numDvd (.pos k.bit1) (.pos n)) (pdvdDec k.bit1 n) k.bit1 (r.1 k.succ)))) r
noncomputable def pAux (n:PosNum) (f:Nat) (k:PosNum) : PosNum := @Nat.brecOn.{1} (fun _=>PosNum→PosNum) f (auxStep n) k
noncomputable def pMin : PosNum→PosNum
 | .one => 1
 | .bit0 _ => 2
 | .bit1 n => pAux (.bit1 n) (pVal n) 1
noncomputable def nMin : Num→PosNum
 | .zero => 2
 | .pos n => pMin n
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let env ← getEnv
 for (raw,saved) in [(``PosNum.minFacAux,``pAux),(``PosNum.minFac,``pMin),(``Num.minFac,``nMin)] do
   let .ok true := Kernel.isDefEq env {} (mkConst raw) (mkConst saved) | throwError "binary minFac computation mismatch: {raw}"
   unless (← collectAxioms saved).isEmpty do throwError "binary minFac computation leaks axioms: {saved}"
   logInfo m!"exact clean binary minFac: {raw}"
open Peanlib.ScopeListSum in
abbrev NG (n k f:Nat) (h:minFacMeasure n k<f) := WellFounded.Nat.fix.go (minFacMeasure n) (cleanMinFacStep n) f k h
open Peanlib.ScopeListSum in
theorem natGoCongr (n:Nat) : ∀ f g k (hf:minFacMeasure n k<f) (hg:minFacMeasure n k<g), NG n k f hf=NG n k g hg := by
 intro f
 induction f with
 | zero => intro g k hf hg;exact False.elim (Nat.not_lt_zero _ hf)
 | succ f ih =>
   intro g k hf hg
   cases g with
   | zero => exact False.elim (Nat.not_lt_zero _ hg)
   | succ g =>
     change (if h1 : n<k*k then n else @dite Nat (k∣n) (cleanDvdDec k n) (fun _=>k) (fun _=>NG n (k+2) f (Nat.lt_of_lt_of_le (minFacMeasureDecrease n k h1) (Nat.le_of_lt_succ hf)))) =
       (if h1 : n<k*k then n else @dite Nat (k∣n) (cleanDvdDec k n) (fun _=>k) (fun _=>NG n (k+2) g (Nat.lt_of_lt_of_le (minFacMeasureDecrease n k h1) (Nat.le_of_lt_succ hg))))
     by_cases h:n<k*k
     · rw [dif_pos h,dif_pos h]
     · rw [dif_neg h,dif_neg h]
       let : Decidable (k∣n) := cleanDvdDec k n
       by_cases hd:k∣n
       · rw [dif_pos hd,dif_pos hd]
       · rw [dif_neg hd,dif_neg hd]
         exact ih _ _ _ _
open Peanlib.ScopeListSum in
theorem natMinStep (n k:Nat) : cleanMinFacAux n k=if n<k*k then n else @ite Nat (k∣n) (cleanDvdDec k n) k (cleanMinFacAux n (k+2)) := by
 let f:=minFacMeasure n k
 have e:cleanMinFacAux n k=NG n k (f+1) (Nat.lt_succ_self _) := by
   unfold cleanMinFacAux WellFounded.Nat.fix
   apply natGoCongr
 rw [e]
 change (if h1:n<k*k then n else @dite Nat (k∣n) (cleanDvdDec k n) (fun _=>k) (fun _=>NG n (k+2) f (Nat.lt_of_lt_of_le (minFacMeasureDecrease n k h1) (Nat.le_refl f)))) = _
 by_cases h:n<k*k
 · rw [dif_pos h,if_pos h]
 · rw [dif_neg h,if_neg h]
   let : Decidable (k∣n) := cleanDvdDec k n
   by_cases hd:k∣n
   · rw [dif_pos hd,if_pos hd]
   · rw [dif_neg hd,if_neg hd]
     unfold cleanMinFacAux WellFounded.Nat.fix
     apply natGoCongr

theorem pAuxSucc (n:PosNum) (f:Nat) (k:PosNum) : pAux n f.succ k = @ite PosNum (pLt n (k.bit1*k.bit1)) (pltDec n (k.bit1*k.bit1)) n (@ite PosNum (numDvd (.pos k.bit1) (.pos n)) (pdvdDec k.bit1 n) k.bit1 (pAux n f k.succ)) := rfl
theorem sqrtSmall (n k:Nat) (h:n.sqrt<k) : n<k*k :=
 Nat.lt_of_lt_of_le (Peanlib.ScopeListSum.MinFacRoot.rootCorrect n).2 (Nat.mul_le_mul h h)
theorem oddNext (C:CastCert) (k:PosNum) : pVal k.succ.bit1=pVal k.bit1+2 := by
 change pVal k.succ+pVal k.succ+1=(pVal k+pVal k+1)+2
 rw [pSuccCF C]
 rw [C.succOdd]
open Peanlib.ScopeListSum in
theorem auxCF (C:CastCert) (f:Nat) (n k:PosNum) (h:Nat.sqrt (pVal n)<f+pVal k.bit1) : pVal (pAux n f k)=cleanMinFacAux (pVal n) (pVal k.bit1) := by
 induction f generalizing k with
 | zero =>
   change pVal n=cleanMinFacAux (pVal n) (pVal k.bit1)
   rw [natMinStep]
   have ht:Nat.sqrt (pVal n)<pVal k.bit1 := by rw [Nat.zero_add] at h;exact h
   rw [if_pos (sqrtSmall _ _ ht)]
 | succ f ih =>
   rw [pAuxSucc,natMinStep]
   let : Decidable (pLt n (k.bit1*k.bit1)) := pltDec n (k.bit1*k.bit1)
   let : Decidable (numDvd (.pos k.bit1) (.pos n)) := pdvdDec k.bit1 n
   let : Decidable (pVal k.bit1∣pVal n) := cleanDvdDec (pVal k.bit1) (pVal n)
   have ht:=pLtCF C.g.cmp n (k.bit1*k.bit1)
   rw [pMulCF C] at ht
   by_cases b:pVal n<pVal k.bit1*pVal k.bit1
   · rw [if_pos b,if_pos (ht.mp b)]
   · rw [if_neg b,if_neg (fun hh=>b (ht.mpr hh))]
     have hd:nVal (.pos k.bit1)∣nVal (.pos n)↔numDvd (.pos k.bit1) (.pos n) := nDvdCF C _ _
     by_cases d:pVal k.bit1∣pVal n
     · rw [if_pos d,if_pos (hd.mp d)]
     · rw [if_neg d,if_neg (fun hh=>d (hd.mpr hh))]
       have nh:Nat.sqrt (pVal n)<f+pVal k.succ.bit1 := by
         rw [oddNext C,← Nat.add_assoc]
         rw [Nat.succ_add] at h
         exact Nat.lt_trans h (Nat.lt_succ_self _)
       rw [ih k.succ nh,oddNext C]
theorem sqrtBound (n k:Nat) (h:n<k*k) : Nat.sqrt n<k := by
 apply Nat.lt_of_not_ge
 intro e
 exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul e e) (Peanlib.ScopeListSum.MinFacRoot.rootCorrect n).1) h
theorem oddSquareBound (a:Nat) : a+a+1<(a+3)*(a+3) := by
 have e:(a+1)*(a+1)=a*a+(a+a+1) := by
   rw [Nat.mul_succ,Nat.succ_mul,Nat.add_assoc,Nat.add_assoc]
 have h:(a+a+1)≤(a+1)*(a+1) := e.symm ▸ Nat.le_add_left _ _
 have lt1:a+1<a+3 := Nat.lt_trans (Nat.lt_succ_self (a+1)) (Nat.lt_succ_self (a+2))
 have lt2:(a+1)*(a+1)<(a+3)*(a+1) := Nat.mul_lt_mul_of_pos_right lt1 (Nat.succ_pos _)
 have le3:(a+3)*(a+1)≤(a+3)*(a+3) := Nat.mul_le_mul_left _ (Nat.le_of_lt lt1)
 exact Nat.lt_of_le_of_lt h (Nat.lt_of_lt_of_le lt2 le3)
open Peanlib.ScopeListSum in
theorem pMinCF (C:CastCert) (a:PosNum) : pVal (pMin a)=cleanMinFac (pVal a) := by
 cases a with
 | one => rfl
 | bit0 a =>
   change 2=cleanMinFac (pVal a+pVal a)
   have h:2∣pVal a+pVal a := ⟨pVal a,(C.double _).symm⟩
   unfold cleanMinFac
   let : Decidable (2∣pVal a+pVal a) := cleanDvdDec 2 _
   rw [if_pos h]
 | bit1 a =>
   change pVal (pAux (.bit1 a) (pVal a) .one)=cleanMinFac (pVal (.bit1 a))
   have h:Nat.sqrt (pVal (.bit1 a))<pVal a+pVal (PosNum.bit1 .one) := sqrtBound _ _ (oddSquareBound (pVal a))
   rw [auxCF C _ _ _ h]
   unfold cleanMinFac
   have hn:¬2∣pVal (.bit1 a) := by
     intro hd
     have hm:=(dvdModClean 2 _).mp hd
     have r:=(divBit C (pVal a) true).2
     change (2*pVal a+1)%2=1 at r
     rw [C.double] at r
     change (pVal a+pVal a+1)%2=0 at hm
     exact Nat.noConfusion (r.symm.trans hm)
   let : Decidable (2∣pVal (.bit1 a)) := cleanDvdDec 2 _
   rw [if_neg hn]
   rfl
open Peanlib.ScopeListSum in
theorem nMinCF (C:CastCert) (a:Num) : pVal (nMin a)=cleanMinFac (nVal a) := by
 cases a with
 | zero => rfl
 | pos a => exact pMinCF C a
end Peanlib.CheckedBinaryMinFac
#print axioms Peanlib.CheckedBinaryMinFac.pAux
#print axioms Peanlib.CheckedBinaryMinFac.natGoCongr
#print axioms Peanlib.CheckedBinaryMinFac.natMinStep
#print axioms Peanlib.CheckedBinaryMinFac.auxCF
#print axioms Peanlib.CheckedBinaryMinFac.pMinCF
#print axioms Peanlib.CheckedBinaryMinFac.nMinCF
