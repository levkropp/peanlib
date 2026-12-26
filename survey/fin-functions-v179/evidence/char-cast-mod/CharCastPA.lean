import Replay
import GraphHost
namespace Peanlib.CharCastMod
open Peanlib.Compare
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev NPair (P Q:Prop) := (P→Q→False)→False
abbrev NEx (P:Nat→Prop) := (∀ n,P n→False)→False
abbrev MD (p a b:Nat) := NEx fun x=>NEx fun y=>a+p*x=b+p*y
abbrev ND (p x:Nat) := NEx fun y=>p*y=x
abbrev NIff (P Q:Prop):=NPair (P→Q) (Q→P)
abbrev GapLaw := ∀ p a b x:Nat,a+x=b→NIff (MD p a b) (ND p x)
abbrev BoundLaw := ∀ p a b:Nat,MD p a b→nle (a+1) p→nle (b+1) p→a=b
abbrev ShiftLaw := ∀ p a b:Nat,MD p (p*a+b) b
abbrev AntiLaw := ∀ a b:Nat,ND a b→ND b a→a=b
abbrev ZeroLaw := ∀ p a:Nat,NIff (MD p a 0) (ND p a)
abbrev Bundle := NPair GapLaw (NPair BoundLaw (NPair ShiftLaw (NPair AntiLaw ZeroLaw)))
theorem cert : Bundle := Replay.exportedNegative

theorem gapPA {p a b x:Nat}(h:a+x=b) : a%p=b%p ↔ p∣x := by
  apply Stable.take;intro deny;apply cert;intro law _
  exact deny ((nBiIff (nModEqIff p a b) (nDvdIff p x)).mp (law p a b x h))
theorem boundPA {p a b:Nat}(h:a%p=b%p)(ha:a<p)(hb:b<p) : a=b := by
  apply Stable.take;intro deny;apply cert;intro _ q;apply q;intro law _
  exact deny (law p a b ((nModEqIff _ _ _).mpr h) ((nltIff _ _).mpr ha) ((nltIff _ _).mpr hb))
theorem shiftPA (p a b:Nat) : (p*a+b)%p=b%p := by
  apply Stable.take;intro deny;apply cert;intro _ q;apply q;intro _ r;apply r;intro law _
  exact deny ((nModEqIff _ _ _).mp (law p a b))
theorem antiPA {a b:Nat}(h:a∣b)(k:b∣a) : a=b := by
  apply Stable.take;intro deny;apply cert;intro _ q;apply q;intro _ r;apply r;intro _ s;apply s;intro law _
  exact deny (law a b ((nDvdIff _ _).mpr h) ((nDvdIff _ _).mpr k))
theorem zeroPA (p a:Nat) : a%p=0%p ↔ p∣a := by
  apply Stable.take;intro deny;apply cert;intro _ q;apply q;intro _ r;apply r;intro _ s;apply s;intro _ law
  exact deny ((nBiIff (nModEqIff _ _ _) (nDvdIff _ _)).mp (law p a))
end Peanlib.CharCastMod
#print axioms Peanlib.CharCastMod.cert
#print axioms Peanlib.CharCastMod.gapPA
#print axioms Peanlib.CharCastMod.boundPA
#print axioms Peanlib.CharCastMod.shiftPA
#print axioms Peanlib.CharCastMod.antiPA
#print axioms Peanlib.CharCastMod.zeroPA
