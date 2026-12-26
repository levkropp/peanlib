import Replay
import FintypeCardSemantic
namespace Peanlib.FintypeCardSemantic
open Peanlib.FinTableBase Peanlib.FinTable
theorem finiteCert : FiniteCert := fun no=>Replay.exportedNegative (fun old _=>old no)
theorem codedInjTarget : CodedInj := injectionLaw finiteCert
theorem codedSurjTarget : CodedSurj := surjectionLaw finiteCert
theorem codedBijTarget : CodedBij := fun m n a b hm hi hs=>Decidable.byContradiction (fun no=>Replay.exportedNegative (fun _ bij=>no (bij m n a b hm hi hs)))
theorem closedInjEquiv : RawInj.{u,v}↔CodedInj := injEquiv (appendLaw finiteCert)
theorem closedEmbedEquiv : RawEmbed.{u,v}↔CodedInj := embedEquiv (appendLaw finiteCert)
theorem closedSurjEquiv : RawSurj.{u,v}↔CodedSurj := surjEquiv (appendLaw finiteCert)
theorem closedCongrEquiv : RawCongr.{u,v}↔CodedBij := congrEquiv (appendLaw finiteCert)
end Peanlib.FintypeCardSemantic
#print axioms Peanlib.FintypeCardSemantic.finiteCert
#print axioms Peanlib.FintypeCardSemantic.codedInjTarget
#print axioms Peanlib.FintypeCardSemantic.codedSurjTarget
#print axioms Peanlib.FintypeCardSemantic.codedBijTarget
#print axioms Peanlib.FintypeCardSemantic.closedInjEquiv
#print axioms Peanlib.FintypeCardSemantic.closedEmbedEquiv
#print axioms Peanlib.FintypeCardSemantic.closedSurjEquiv
#print axioms Peanlib.FintypeCardSemantic.closedCongrEquiv
