import Replay
import BinaryMinFacSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096
namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryBits Peanlib.ScopeListSum Peanlib.CheckedBinaryMinFac
theorem PosNum_minFacAux_to_nat {f:Nat} {n k:PosNum} (h:Nat.sqrt (pVal n)<f+pVal k.bit1) : pVal (pAux n f k)=cleanMinFacAux (pVal n) (pVal k.bit1) := by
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
  exact Peanlib.CheckedBinaryMinFac.auxCF C f n k h
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PosNum.minFacAux_to_nat
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PosNum_minFacAux_to_nat
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PosNum.minFacAux_to_nat"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PosNum_minFacAux_to_nat
 unless ax.isEmpty do throwError "Axioms in PosNum.minFacAux_to_nat: {ax}"
 logInfo "exact zero-axiom: PosNum.minFacAux_to_nat"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryBits Peanlib.ScopeListSum Peanlib.CheckedBinaryMinFac
theorem PosNum_minFac_to_nat (a:PosNum) : pVal (pMin a)=cleanMinFac (pVal a) := by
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
  exact pMinCF C a
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PosNum.minFac_to_nat
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PosNum_minFac_to_nat
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PosNum.minFac_to_nat"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PosNum_minFac_to_nat
 unless ax.isEmpty do throwError "Axioms in PosNum.minFac_to_nat: {ax}"
 logInfo "exact zero-axiom: PosNum.minFac_to_nat"

namespace Peanlib.CheckedQuadPort
open Peanlib.BinaryNat Peanlib.CheckedBinaryDiv Peanlib.CheckedBinaryCompare Peanlib.CheckedBinaryGcd Peanlib.Compare Peanlib.BitView Peanlib.CheckedBinaryCast Peanlib.CheckedBinaryBits Peanlib.ScopeListSum Peanlib.CheckedBinaryMinFac
theorem Num_minFac_to_nat (a:Num) : pVal (nMin a)=cleanMinFac (nVal a) := by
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
  exact nMinCF C a
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Num.minFac_to_nat
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.Num_minFac_to_nat
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Num.minFac_to_nat"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.Num_minFac_to_nat
 unless ax.isEmpty do throwError "Axioms in Num.minFac_to_nat: {ax}"
 logInfo "exact zero-axiom: Num.minFac_to_nat"
