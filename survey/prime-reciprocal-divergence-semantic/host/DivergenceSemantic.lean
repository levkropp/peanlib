import DivergenceEquivalence
import DivergenceReplay
namespace Peanlib.PrimeReciprocalDivergence
theorem coded : CodedTarget := DivergenceReplay.exportedNegative
theorem original : RawTarget := codedToRaw coded
end Peanlib.PrimeReciprocalDivergence
#print axioms Peanlib.PrimeReciprocalDivergence.coded
#print axioms Peanlib.PrimeReciprocalDivergence.original

