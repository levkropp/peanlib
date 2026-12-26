import Replay
import IsPellSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Peanlib.CheckedQuadPort
open Peanlib.CheckedQuad Peanlib.CheckedQuad.Signed Peanlib.CheckedIsPell
theorem isPell_mul {d:Int} {b c:Zsqrtd d} (hb:isPellClean b) (hc:isPellClean c) : isPellClean (qmul b c) := by
  have hm : ∀ n m:Zsqrtd d, qnorm (qmul n m)=qnorm n*qnorm m := by
    intro n m
    cases n with
    | mk x y =>
      cases m with
      | mk u v =>
        have h : (((((x)*(u))+(((d)*(y))*(v)))*(((x)*(u))+(((d)*(y))*(v))))-(((d)*(((x)*(v))+((y)*(u))))*(((x)*(v))+((y)*(u)))))=((((x)*(x))-(((d)*(y))*(y)))*(((u)*(u))-(((d)*(v))*(v)))) := by
          have E : Eqv (rawAdd (rawMul (rawAdd (rawMul (encode (x)) (encode (u))) (rawMul (rawMul (encode (d)) (encode (y))) (encode (v)))) (rawAdd (rawMul (encode (x)) (encode (u))) (rawMul (rawMul (encode (d)) (encode (y))) (encode (v))))) (rawNeg (rawMul (rawMul (encode (d)) (rawAdd (rawMul (encode (x)) (encode (v))) (rawMul (encode (y)) (encode (u))))) (rawAdd (rawMul (encode (x)) (encode (v))) (rawMul (encode (y)) (encode (u))))))) (rawMul (rawAdd (rawMul (encode (x)) (encode (x))) (rawNeg (rawMul (rawMul (encode (d)) (encode (y))) (encode (y))))) (rawAdd (rawMul (encode (u)) (encode (u))) (rawNeg (rawMul (rawMul (encode (d)) (encode (v))) (encode (v)))))) := by
            unfold Eqv
            apply Decidable.byContradiction
            intro no
            cases x with
            | ofNat x =>
              cases u with
              | ofNat u =>
                cases d with
                | ofNat d =>
                  cases y with
                  | ofNat y =>
                    cases v with
                    | ofNat v =>
                      exact Replay.exportedNegative (fun f0 _ => no (f0 x u d y v))
                    | negSucc v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun f1 _ => no (f1 x u d y (v+1))))
                  | negSucc y =>
                    cases v with
                    | ofNat v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun f2 _ => no (f2 x u d (y+1) v))))
                    | negSucc v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun f3 _ => no (f3 x u d (y+1) (v+1))))))
                | negSucc d =>
                  cases y with
                  | ofNat y =>
                    cases v with
                    | ofNat v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun f4 _ => no (f4 x u (d+1) y v))))))
                    | negSucc v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun f5 _ => no (f5 x u (d+1) y (v+1))))))))
                  | negSucc y =>
                    cases v with
                    | ofNat v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun f6 _ => no (f6 x u (d+1) (y+1) v))))))))
                    | negSucc v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun f7 _ => no (f7 x u (d+1) (y+1) (v+1))))))))))
              | negSucc u =>
                cases d with
                | ofNat d =>
                  cases y with
                  | ofNat y =>
                    cases v with
                    | ofNat v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun f8 _ => no (f8 x (u+1) d y v))))))))))
                    | negSucc v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun f9 _ => no (f9 x (u+1) d y (v+1))))))))))))
                  | negSucc y =>
                    cases v with
                    | ofNat v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun f10 _ => no (f10 x (u+1) d (y+1) v))))))))))))
                    | negSucc v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun f11 _ => no (f11 x (u+1) d (y+1) (v+1))))))))))))))
                | negSucc d =>
                  cases y with
                  | ofNat y =>
                    cases v with
                    | ofNat v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun f12 _ => no (f12 x (u+1) (d+1) y v))))))))))))))
                    | negSucc v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun f13 _ => no (f13 x (u+1) (d+1) y (v+1))))))))))))))))
                  | negSucc y =>
                    cases v with
                    | ofNat v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun f14 _ => no (f14 x (u+1) (d+1) (y+1) v))))))))))))))))
                    | negSucc v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun f15 _ => no (f15 x (u+1) (d+1) (y+1) (v+1))))))))))))))))))
            | negSucc x =>
              cases u with
              | ofNat u =>
                cases d with
                | ofNat d =>
                  cases y with
                  | ofNat y =>
                    cases v with
                    | ofNat v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun f16 _ => no (f16 (x+1) u d y v))))))))))))))))))
                    | negSucc v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun f17 _ => no (f17 (x+1) u d y (v+1))))))))))))))))))))
                  | negSucc y =>
                    cases v with
                    | ofNat v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun f18 _ => no (f18 (x+1) u d (y+1) v))))))))))))))))))))
                    | negSucc v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun f19 _ => no (f19 (x+1) u d (y+1) (v+1))))))))))))))))))))))
                | negSucc d =>
                  cases y with
                  | ofNat y =>
                    cases v with
                    | ofNat v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun _ t19 => t19 (fun f20 _ => no (f20 (x+1) u (d+1) y v))))))))))))))))))))))
                    | negSucc v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun _ t19 => t19 (fun _ t20 => t20 (fun f21 _ => no (f21 (x+1) u (d+1) y (v+1))))))))))))))))))))))))
                  | negSucc y =>
                    cases v with
                    | ofNat v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun _ t19 => t19 (fun _ t20 => t20 (fun _ t21 => t21 (fun f22 _ => no (f22 (x+1) u (d+1) (y+1) v))))))))))))))))))))))))
                    | negSucc v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun _ t19 => t19 (fun _ t20 => t20 (fun _ t21 => t21 (fun _ t22 => t22 (fun f23 _ => no (f23 (x+1) u (d+1) (y+1) (v+1))))))))))))))))))))))))))
              | negSucc u =>
                cases d with
                | ofNat d =>
                  cases y with
                  | ofNat y =>
                    cases v with
                    | ofNat v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun _ t19 => t19 (fun _ t20 => t20 (fun _ t21 => t21 (fun _ t22 => t22 (fun _ t23 => t23 (fun f24 _ => no (f24 (x+1) (u+1) d y v))))))))))))))))))))))))))
                    | negSucc v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun _ t19 => t19 (fun _ t20 => t20 (fun _ t21 => t21 (fun _ t22 => t22 (fun _ t23 => t23 (fun _ t24 => t24 (fun f25 _ => no (f25 (x+1) (u+1) d y (v+1))))))))))))))))))))))))))))
                  | negSucc y =>
                    cases v with
                    | ofNat v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun _ t19 => t19 (fun _ t20 => t20 (fun _ t21 => t21 (fun _ t22 => t22 (fun _ t23 => t23 (fun _ t24 => t24 (fun _ t25 => t25 (fun f26 _ => no (f26 (x+1) (u+1) d (y+1) v))))))))))))))))))))))))))))
                    | negSucc v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun _ t19 => t19 (fun _ t20 => t20 (fun _ t21 => t21 (fun _ t22 => t22 (fun _ t23 => t23 (fun _ t24 => t24 (fun _ t25 => t25 (fun _ t26 => t26 (fun f27 _ => no (f27 (x+1) (u+1) d (y+1) (v+1))))))))))))))))))))))))))))))
                | negSucc d =>
                  cases y with
                  | ofNat y =>
                    cases v with
                    | ofNat v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun _ t19 => t19 (fun _ t20 => t20 (fun _ t21 => t21 (fun _ t22 => t22 (fun _ t23 => t23 (fun _ t24 => t24 (fun _ t25 => t25 (fun _ t26 => t26 (fun _ t27 => t27 (fun f28 _ => no (f28 (x+1) (u+1) (d+1) y v))))))))))))))))))))))))))))))
                    | negSucc v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun _ t19 => t19 (fun _ t20 => t20 (fun _ t21 => t21 (fun _ t22 => t22 (fun _ t23 => t23 (fun _ t24 => t24 (fun _ t25 => t25 (fun _ t26 => t26 (fun _ t27 => t27 (fun _ t28 => t28 (fun f29 _ => no (f29 (x+1) (u+1) (d+1) y (v+1))))))))))))))))))))))))))))))))
                  | negSucc y =>
                    cases v with
                    | ofNat v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun _ t19 => t19 (fun _ t20 => t20 (fun _ t21 => t21 (fun _ t22 => t22 (fun _ t23 => t23 (fun _ t24 => t24 (fun _ t25 => t25 (fun _ t26 => t26 (fun _ t27 => t27 (fun _ t28 => t28 (fun _ t29 => t29 (fun f30 t30 => no (f30 (x+1) (u+1) (d+1) (y+1) v))))))))))))))))))))))))))))))))
                    | negSucc v =>
                      exact Replay.exportedNegative (fun _ t0 => t0 (fun _ t1 => t1 (fun _ t2 => t2 (fun _ t3 => t3 (fun _ t4 => t4 (fun _ t5 => t5 (fun _ t6 => t6 (fun _ t7 => t7 (fun _ t8 => t8 (fun _ t9 => t9 (fun _ t10 => t10 (fun _ t11 => t11 (fun _ t12 => t12 (fun _ t13 => t13 (fun _ t14 => t14 (fun _ t15 => t15 (fun _ t16 => t16 (fun _ t17 => t17 (fun _ t18 => t18 (fun _ t19 => t19 (fun _ t20 => t20 (fun _ t21 => t21 (fun _ t22 => t22 (fun _ t23 => t23 (fun _ t24 => t24 (fun _ t25 => t25 (fun _ t26 => t26 (fun _ t27 => t27 (fun _ t28 => t28 (fun _ t29 => t29 (fun f30 t30 => no (t30 (x+1) (u+1) (d+1) (y+1) (v+1)))))))))))))))))))))))))))))))))
          exact (add_correct _ _ (mul_correct _ _ (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (u))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (decode_encode (v)))) (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (u))) (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (decode_encode (v))))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (v))) (mul_correct _ _ (decode_encode (y)) (decode_encode (u))))) (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (v))) (mul_correct _ _ (decode_encode (y)) (decode_encode (u))))))).symm.trans (((eqv_iff _ _).mp E).trans (mul_correct _ _ (add_correct _ _ (mul_correct _ _ (decode_encode (x)) (decode_encode (x))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (y))) (decode_encode (y))))) (add_correct _ _ (mul_correct _ _ (decode_encode (u)) (decode_encode (u))) (neg_correct _ (mul_correct _ _ (mul_correct _ _ (decode_encode (d)) (decode_encode (v))) (decode_encode (v)))))))
        exact h
  apply (normIff _).mpr
  exact (hm b c).trans ((congrArg₂ (fun x y:Int=>x*y) ((normIff b).mp hb) ((normIff c).mp hc)).trans rfl)
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``Pell.isPell_mul
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.isPell_mul
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: Pell.isPell_mul"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.isPell_mul
 unless ax.isEmpty do throwError "Axioms in Pell.isPell_mul: {ax}"
 logInfo "exact zero-axiom: Pell.isPell_mul"
