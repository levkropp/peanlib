import Replay
import PythagoreanClassSupport
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
set_option maxRecDepth 4096
namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA Peanlib.CheckedQuad.Signed
theorem PythagoreanTriple_gcd_dvd {a b c:Int} (h:ZTriple a b c) : Int.ofNat (Int.gcd a b)∣c := by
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
  have C : ClassCert := by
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
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ claim=>claim a no))))))))))))))))))
  exact gcdDvdCF D h
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.gcd_dvd
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_gcd_dvd
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.gcd_dvd"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_gcd_dvd
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.gcd_dvd: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.gcd_dvd"

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA Peanlib.CheckedQuad.Signed
theorem PythagoreanTriple_normalize {a b c:Int} (h:ZTriple a b c) : ZTriple (a/Int.ofNat (Int.gcd a b)) (b/Int.ofNat (Int.gcd a b)) (c/Int.ofNat (Int.gcd a b)) := by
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
  have C : ClassCert := by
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
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ claim=>claim a no))))))))))))))))))
  exact normalizeCF D h
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.normalize
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_normalize
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.normalize"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_normalize
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.normalize: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.normalize"

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA Peanlib.CheckedQuad.Signed
theorem PythagoreanTriple_coprime_of_coprime {a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) : Int.gcd b c=1 := by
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
  have C : ClassCert := by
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
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ claim=>claim a no))))))))))))))))))
  exact coprimeOtherCF D h hc
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.coprime_of_coprime
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_coprime_of_coprime
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.coprime_of_coprime"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_coprime_of_coprime
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.coprime_of_coprime: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.coprime_of_coprime"

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA Peanlib.CheckedQuad.Signed
theorem PythagoreanTriple_mul_isClassified {a b c:Int} (h:ZTriple a b c) (k:Int) (hc:Classified a b) : Classified (k*a) (k*b) := by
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
  have C : ClassCert := by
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
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ claim=>claim a no))))))))))))))))))
  exact mulClassCF C k hc
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.mul_isClassified
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_mul_isClassified
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.mul_isClassified"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_mul_isClassified
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.mul_isClassified: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.mul_isClassified"

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA Peanlib.CheckedQuad.Signed
theorem PythagoreanTriple_isClassified_of_isPrimitiveClassified {a b c:Int} (h:ZTriple a b c) (hp:Primitive a b) : Classified a b := by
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
  have C : ClassCert := by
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
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ claim=>claim a no))))))))))))))))))
  exact primitiveToClassCF C hp
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.isClassified_of_isPrimitiveClassified
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_isClassified_of_isPrimitiveClassified
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.isClassified_of_isPrimitiveClassified"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_isClassified_of_isPrimitiveClassified
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.isClassified_of_isPrimitiveClassified: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.isClassified_of_isPrimitiveClassified"

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA Peanlib.CheckedQuad.Signed
theorem PythagoreanTriple_isClassified_of_normalize_isPrimitiveClassified {a b c:Int} (h:ZTriple a b c) (hc:Primitive (a/Int.ofNat (Int.gcd a b)) (b/Int.ofNat (Int.gcd a b))) : Classified a b := by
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
  have C : ClassCert := by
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
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ claim=>claim a no))))))))))))))))))
  exact normPrimitiveToClassCF C hc
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.isClassified_of_normalize_isPrimitiveClassified
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_isClassified_of_normalize_isPrimitiveClassified
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.isClassified_of_normalize_isPrimitiveClassified"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_isClassified_of_normalize_isPrimitiveClassified
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.isClassified_of_normalize_isPrimitiveClassified: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.isClassified_of_normalize_isPrimitiveClassified"

namespace Peanlib.CheckedQuadPort
open Peanlib.Compare Peanlib.PythagoreanPA Peanlib.CheckedQuad.Signed
theorem PythagoreanTriple_isPrimitiveClassified_of_coprime_of_zero_left {a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) (ha:a=0) : Primitive a b := by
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
  have C : ClassCert := by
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
      exact Replay.exportedNegative (fun _ t0=>t0 (fun _ t1=>t1 (fun _ t2=>t2 (fun _ t3=>t3 (fun _ t4=>t4 (fun _ t5=>t5 (fun _ t6=>t6 (fun _ t7=>t7 (fun _ t8=>t8 (fun _ t9=>t9 (fun _ t10=>t10 (fun _ t11=>t11 (fun _ t12=>t12 (fun _ t13=>t13 (fun _ t14=>t14 (fun _ t15=>t15 (fun _ t16=>t16 (fun _ claim=>claim a no))))))))))))))))))
  exact primitiveZeroLeftCF C hc ha
end Peanlib.CheckedQuadPort
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 let s ← getConstInfo ``PythagoreanTriple.isPrimitiveClassified_of_coprime_of_zero_left
 let t ← getConstInfo ``Peanlib.CheckedQuadPort.PythagoreanTriple_isPrimitiveClassified_of_coprime_of_zero_left
 let .ok true := Kernel.isDefEq (← getEnv) {} s.type t.type | throwError "Type mismatch: PythagoreanTriple.isPrimitiveClassified_of_coprime_of_zero_left"
 let ax ← collectAxioms ``Peanlib.CheckedQuadPort.PythagoreanTriple_isPrimitiveClassified_of_coprime_of_zero_left
 unless ax.isEmpty do throwError "Axioms in PythagoreanTriple.isPrimitiveClassified_of_coprime_of_zero_left: {ax}"
 logInfo "exact zero-axiom: PythagoreanTriple.isPrimitiveClassified_of_coprime_of_zero_left"
