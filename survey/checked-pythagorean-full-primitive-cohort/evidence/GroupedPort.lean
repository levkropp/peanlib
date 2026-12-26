import Replay
import PythagoreanPrimitiveSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096
namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA Peanlib.CheckedQuad.Signed
theorem PythagoreanTriple_isPrimitiveClassified_of_coprime_of_odd_of_pos {a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) (hbo:b%2=1) (hzpos:0<c) : Primitive a b := by
  have B : PyCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no claim)
    · intro a b c h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>no (claim a b c h)))
    · intro a b c k h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>no (claim a b c k h))))
    · intro a b c k nz h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>no (claim a b c k nz h)))))
    · intro a h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>no (claim a h))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a b h no))))))
    · intro a b c h cp
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a b c h cp no)))))))
    · intro r h nz
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>no (claim r h nz)))))))))
    · intro a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>claim a h no)))))))))
    · intro a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim a h no))))))))))
    · intro a h
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a h)))))))))))
    · intro a b c r t h cp hr ht no1 no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun claim _=>claim a b c r t h cp hr ht no1 no))))))))))))
  have D : DivCert := by
    refine ⟨B,?_,?_,?_,?_⟩
    · intro d a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun claim _=>claim d a h no)))))))))))))
    · intro d a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun claim _=>claim d a h no))))))))))))))
    · intro a b c g h gh no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun claim _=>claim a b c g h gh no)))))))))))))))
    · intro a b c h cp d da db
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun claim _=>no (claim a b c h cp d da db)))))))))))))))))
  have K : ClassCert := by
    refine ⟨D,?_,?_,?_⟩
    · intro ap an bp bn cp cn
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun claim _=>no (claim ap an bp bn cp cn))))))))))))))))))
    · intro ap an
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun claim _=>no (claim ap an)))))))))))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun claim _=>claim a no)))))))))))))))))))
  have C : ParamCert := by
    refine ⟨K,?_,?_,?_,?_,?_,?_⟩
    · intro a b z cp h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun claim _=>claim a b z cp h no))))))))))))))))))))
    · intro a r h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun claim _=>claim a r h no)))))))))))))))))))))
    · intro a b c r h ha hb hc
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun claim _=>no (claim a b c r h ha hb hc)))))))))))))))))))))))
    · intro a b c h hc ha hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun claim _=>claim a b c h hc ha hb no)))))))))))))))))))))))
    · intro m n b r t h hb hm hn no1 no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun claim _=>claim m n b r t h hb hm hn no1 no))))))))))))))))))))))))
    · intro a b g x y gh nz hx hy d dx dy
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ claim=>no (claim a b g x y gh nz hx hy d dx dy)))))))))))))))))))))))))
  exact primitiveOddCF C h hc hbo
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.isPrimitiveClassified_of_coprime_of_odd_of_pos
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_isPrimitiveClassified_of_coprime_of_odd_of_pos
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.isPrimitiveClassified_of_coprime_of_odd_of_pos"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_isPrimitiveClassified_of_coprime_of_odd_of_pos
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.isPrimitiveClassified_of_coprime_of_odd_of_pos: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.isPrimitiveClassified_of_coprime_of_odd_of_pos"

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA Peanlib.CheckedQuad.Signed
theorem PythagoreanTriple_isPrimitiveClassified_of_coprime_of_pos {a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) (hzpos:0<c) : Primitive a b := by
  have B : PyCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no claim)
    · intro a b c h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>no (claim a b c h)))
    · intro a b c k h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>no (claim a b c k h))))
    · intro a b c k nz h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>no (claim a b c k nz h)))))
    · intro a h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>no (claim a h))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a b h no))))))
    · intro a b c h cp
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a b c h cp no)))))))
    · intro r h nz
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>no (claim r h nz)))))))))
    · intro a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>claim a h no)))))))))
    · intro a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim a h no))))))))))
    · intro a h
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a h)))))))))))
    · intro a b c r t h cp hr ht no1 no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun claim _=>claim a b c r t h cp hr ht no1 no))))))))))))
  have D : DivCert := by
    refine ⟨B,?_,?_,?_,?_⟩
    · intro d a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun claim _=>claim d a h no)))))))))))))
    · intro d a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun claim _=>claim d a h no))))))))))))))
    · intro a b c g h gh no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun claim _=>claim a b c g h gh no)))))))))))))))
    · intro a b c h cp d da db
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun claim _=>no (claim a b c h cp d da db)))))))))))))))))
  have K : ClassCert := by
    refine ⟨D,?_,?_,?_⟩
    · intro ap an bp bn cp cn
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun claim _=>no (claim ap an bp bn cp cn))))))))))))))))))
    · intro ap an
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun claim _=>no (claim ap an)))))))))))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun claim _=>claim a no)))))))))))))))))))
  have C : ParamCert := by
    refine ⟨K,?_,?_,?_,?_,?_,?_⟩
    · intro a b z cp h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun claim _=>claim a b z cp h no))))))))))))))))))))
    · intro a r h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun claim _=>claim a r h no)))))))))))))))))))))
    · intro a b c r h ha hb hc
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun claim _=>no (claim a b c r h ha hb hc)))))))))))))))))))))))
    · intro a b c h hc ha hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun claim _=>claim a b c h hc ha hb no)))))))))))))))))))))))
    · intro m n b r t h hb hm hn no1 no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun claim _=>claim m n b r t h hb hm hn no1 no))))))))))))))))))))))))
    · intro a b g x y gh nz hx hy d dx dy
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ claim=>no (claim a b g x y gh nz hx hy d dx dy)))))))))))))))))))))))))
  exact primitiveCF C h hc
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.isPrimitiveClassified_of_coprime_of_pos
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_isPrimitiveClassified_of_coprime_of_pos
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.isPrimitiveClassified_of_coprime_of_pos"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_isPrimitiveClassified_of_coprime_of_pos
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.isPrimitiveClassified_of_coprime_of_pos: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.isPrimitiveClassified_of_coprime_of_pos"

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA Peanlib.CheckedQuad.Signed
theorem PythagoreanTriple_isPrimitiveClassified_of_coprime {a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) : Primitive a b := by
  have B : PyCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no claim)
    · intro a b c h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>no (claim a b c h)))
    · intro a b c k h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>no (claim a b c k h))))
    · intro a b c k nz h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>no (claim a b c k nz h)))))
    · intro a h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>no (claim a h))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a b h no))))))
    · intro a b c h cp
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a b c h cp no)))))))
    · intro r h nz
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>no (claim r h nz)))))))))
    · intro a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>claim a h no)))))))))
    · intro a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim a h no))))))))))
    · intro a h
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a h)))))))))))
    · intro a b c r t h cp hr ht no1 no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun claim _=>claim a b c r t h cp hr ht no1 no))))))))))))
  have D : DivCert := by
    refine ⟨B,?_,?_,?_,?_⟩
    · intro d a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun claim _=>claim d a h no)))))))))))))
    · intro d a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun claim _=>claim d a h no))))))))))))))
    · intro a b c g h gh no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun claim _=>claim a b c g h gh no)))))))))))))))
    · intro a b c h cp d da db
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun claim _=>no (claim a b c h cp d da db)))))))))))))))))
  have K : ClassCert := by
    refine ⟨D,?_,?_,?_⟩
    · intro ap an bp bn cp cn
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun claim _=>no (claim ap an bp bn cp cn))))))))))))))))))
    · intro ap an
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun claim _=>no (claim ap an)))))))))))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun claim _=>claim a no)))))))))))))))))))
  have C : ParamCert := by
    refine ⟨K,?_,?_,?_,?_,?_,?_⟩
    · intro a b z cp h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun claim _=>claim a b z cp h no))))))))))))))))))))
    · intro a r h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun claim _=>claim a r h no)))))))))))))))))))))
    · intro a b c r h ha hb hc
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun claim _=>no (claim a b c r h ha hb hc)))))))))))))))))))))))
    · intro a b c h hc ha hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun claim _=>claim a b c h hc ha hb no)))))))))))))))))))))))
    · intro m n b r t h hb hm hn no1 no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun claim _=>claim m n b r t h hb hm hn no1 no))))))))))))))))))))))))
    · intro a b g x y gh nz hx hy d dx dy
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ claim=>no (claim a b g x y gh nz hx hy d dx dy)))))))))))))))))))))))))
  exact primitiveCF C h hc
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.isPrimitiveClassified_of_coprime
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_isPrimitiveClassified_of_coprime
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.isPrimitiveClassified_of_coprime"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_isPrimitiveClassified_of_coprime
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.isPrimitiveClassified_of_coprime: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.isPrimitiveClassified_of_coprime"

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA Peanlib.CheckedQuad.Signed
theorem PythagoreanTriple_classified {a b c:Int} (h:ZTriple a b c) : Classified a b := by
  have B : PyCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no claim)
    · intro a b c h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>no (claim a b c h)))
    · intro a b c k h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>no (claim a b c k h))))
    · intro a b c k nz h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>no (claim a b c k nz h)))))
    · intro a h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>no (claim a h))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a b h no))))))
    · intro a b c h cp
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a b c h cp no)))))))
    · intro r h nz
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>no (claim r h nz)))))))))
    · intro a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>claim a h no)))))))))
    · intro a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim a h no))))))))))
    · intro a h
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a h)))))))))))
    · intro a b c r t h cp hr ht no1 no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun claim _=>claim a b c r t h cp hr ht no1 no))))))))))))
  have D : DivCert := by
    refine ⟨B,?_,?_,?_,?_⟩
    · intro d a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun claim _=>claim d a h no)))))))))))))
    · intro d a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun claim _=>claim d a h no))))))))))))))
    · intro a b c g h gh no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun claim _=>claim a b c g h gh no)))))))))))))))
    · intro a b c h cp d da db
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun claim _=>no (claim a b c h cp d da db)))))))))))))))))
  have K : ClassCert := by
    refine ⟨D,?_,?_,?_⟩
    · intro ap an bp bn cp cn
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun claim _=>no (claim ap an bp bn cp cn))))))))))))))))))
    · intro ap an
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun claim _=>no (claim ap an)))))))))))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun claim _=>claim a no)))))))))))))))))))
  have C : ParamCert := by
    refine ⟨K,?_,?_,?_,?_,?_,?_⟩
    · intro a b z cp h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun claim _=>claim a b z cp h no))))))))))))))))))))
    · intro a r h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun claim _=>claim a r h no)))))))))))))))))))))
    · intro a b c r h ha hb hc
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun claim _=>no (claim a b c r h ha hb hc)))))))))))))))))))))))
    · intro a b c h hc ha hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun claim _=>claim a b c h hc ha hb no)))))))))))))))))))))))
    · intro m n b r t h hb hm hn no1 no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun claim _=>claim m n b r t h hb hm hn no1 no))))))))))))))))))))))))
    · intro a b g x y gh nz hx hy d dx dy
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ claim=>no (claim a b g x y gh nz hx hy d dx dy)))))))))))))))))))))))))
  exact classifiedCF C h
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.classified
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_classified
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.classified"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_classified
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.classified: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.classified"

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA Peanlib.CheckedQuad.Signed
theorem PythagoreanTriple_coprime_classificationprime {a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) (ha:a%2=1) (hz:0<c) : Precise a b c := by
  have B : PyCert := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun claim _=>no claim)
    · intro a b c h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun claim _=>no (claim a b c h)))
    · intro a b c k h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun claim _=>no (claim a b c k h))))
    · intro a b c k nz h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun claim _=>no (claim a b c k nz h)))))
    · intro a h
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun claim _=>no (claim a h))))))
    · intro a b h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun claim _=>claim a b h no))))))
    · intro a b c h cp
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun claim _=>claim a b c h cp no)))))))
    · intro r h nz
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun claim _=>no (claim r h nz)))))))))
    · intro a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun claim _=>claim a h no)))))))))
    · intro a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun claim _=>claim a h no))))))))))
    · intro a h
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun claim _=>claim a h)))))))))))
    · intro a b c r t h cp hr ht no1 no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun claim _=>claim a b c r t h cp hr ht no1 no))))))))))))
  have D : DivCert := by
    refine ⟨B,?_,?_,?_,?_⟩
    · intro d a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun claim _=>claim d a h no)))))))))))))
    · intro d a h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun claim _=>claim d a h no))))))))))))))
    · intro a b c g h gh no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun claim _=>claim a b c g h gh no)))))))))))))))
    · intro a b c h cp d da db
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun claim _=>no (claim a b c h cp d da db)))))))))))))))))
  have K : ClassCert := by
    refine ⟨D,?_,?_,?_⟩
    · intro ap an bp bn cp cn
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun claim _=>no (claim ap an bp bn cp cn))))))))))))))))))
    · intro ap an
      unfold Eqv
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun claim _=>no (claim ap an)))))))))))))))))))
    · intro a no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun claim _=>claim a no)))))))))))))))))))
  have C : ParamCert := by
    refine ⟨K,?_,?_,?_,?_,?_,?_⟩
    · intro a b z cp h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun claim _=>claim a b z cp h no))))))))))))))))))))
    · intro a r h no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun claim _=>claim a r h no)))))))))))))))))))))
    · intro a b c r h ha hb hc
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun claim _=>no (claim a b c r h ha hb hc)))))))))))))))))))))))
    · intro a b c h hc ha hb no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun claim _=>claim a b c h hc ha hb no)))))))))))))))))))))))
    · intro m n b r t h hb hm hn no1 no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun claim _=>claim m n b r t h hb hm hn no1 no))))))))))))))))))))))))
    · intro a b g x y gh nz hx hy d dx dy
      apply Decidable.byContradiction
      intro no
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ t17=>t17 (fun _ t18=>t18 (fun _ t19=>t19 (fun _ t20=>t20 (fun _ t21=>t21 (fun _ t22=>t22 (fun _ claim=>no (claim a b g x y gh nz hx hy d dx dy)))))))))))))))))))))))))
  exact preciseCF C h hc ha hz
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.coprime_classification'
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_coprime_classificationprime
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.coprime_classification'"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_coprime_classificationprime
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.coprime_classification': {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.coprime_classification'"
