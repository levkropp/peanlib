import Replay
import FactorView
namespace Peanlib.PrimeCharPA
open Peanlib.Compare Peanlib.ScopeListSum
set_option maxHeartbeats 0
set_option maxRecDepth 100000
abbrev MD (p a b:Nat) := NEx fun x=>NEx fun y=>a+p*x=b+p*y
abbrev ND (p x:Nat) := NEx fun y=>p*y=x
abbrev NIff (P Q:Prop):=NPair (P→Q) (Q→P)
abbrev LG (a b l:Nat) := NPair (ND a l) (NPair (ND b l) (∀ d,ND a d→ND b d→ND l d))
abbrev InverseLaw := ∀ p n:Nat,PrimePA p→(ND p n→False)→NEx (fun i=>MD p (n*i) 1)
abbrev AntiLaw := ∀ a b:Nat,ND a b→ND b a→a=b
abbrev FactorLaw := ∀ p:Nat,PrimePA p→∀ d:Nat,ND d p→d≠1→d=p
abbrev LLeftLaw := ∀ a b l:Nat,LG a b l→ND a l
abbrev LRightLaw := ∀ a b l:Nat,LG a b l→ND b l
abbrev LLeastLaw := ∀ a b l d:Nat,LG a b l→ND a d→ND b d→ND l d
abbrev ZeroLaw := ∀ p a:Nat,NIff (MD p a 0) (ND p a)
abbrev Bundle := NPair InverseLaw (NPair AntiLaw (NPair FactorLaw (NPair LLeftLaw (NPair LRightLaw (NPair LLeastLaw ZeroLaw)))))
theorem cert : Bundle := Replay.exportedNegative

theorem inversePA {p n:Nat}(hp:factorPrime p)(hn:¬p∣n) : NEx (fun i=>MD p (n*i) 1) := by
  intro deny;apply cert;intro law _
  exact law p n (primePAFromValue p hp) (fun h=>hn ((nDvdIff _ _).mp h)) deny

theorem antiPA {a b:Nat}(h:a∣b)(k:b∣a) : a=b := by
  apply Stable.take;intro deny;apply cert;intro _ q;apply q;intro law _
  exact deny (law a b ((nDvdIff _ _).mpr h) ((nDvdIff _ _).mpr k))
theorem factorPA {p d:Nat}(hp:factorPrime p)(hd:d∣p)(h1:d≠1) : d=p := by
  apply Stable.take;intro deny;apply cert;intro _ q;apply q;intro _ r;apply r;intro law _
  exact deny (law p (primePAFromValue p hp) d ((nDvdIff _ _).mpr hd) h1)

theorem lcmLeftPA (a b:Nat) : a∣Nat.lcm a b := by
  apply Stable.take;intro deny;apply cert;intro _ q;apply q;intro _ r;apply r;intro _ s;apply s;intro law _
  exact deny ((nDvdIff _ _).mp (law a b (Nat.lcm a b) ((nLcmIff _ _ _).mpr rfl)))
theorem lcmRightPA (a b:Nat) : b∣Nat.lcm a b := by
  apply Stable.take;intro deny;apply cert;intro _ q;apply q;intro _ r;apply r;intro _ s;apply s;intro _ t;apply t;intro law _
  exact deny ((nDvdIff _ _).mp (law a b (Nat.lcm a b) ((nLcmIff _ _ _).mpr rfl)))
theorem lcmLeastPA {a b d:Nat}(ha:a∣d)(hb:b∣d) : Nat.lcm a b∣d := by
  apply Stable.take;intro deny;apply cert;intro _ q;apply q;intro _ r;apply r;intro _ s;apply s;intro _ t;apply t;intro _ u;apply u;intro law _
  exact deny ((nDvdIff _ _).mp (law a b (Nat.lcm a b) d ((nLcmIff _ _ _).mpr rfl) ((nDvdIff _ _).mpr ha) ((nDvdIff _ _).mpr hb)))
theorem zeroPA (p a:Nat) : a%p=0%p ↔ p∣a := by
  apply Stable.take;intro deny;apply cert;intro _ q;apply q;intro _ r;apply r;intro _ s;apply s;intro _ t;apply t;intro _ u;apply u;intro _ law
  exact deny ((nBiIff (nModEqIff _ _ _) (nDvdIff _ _)).mp (law p a))
end Peanlib.PrimeCharPA
#print axioms Peanlib.PrimeCharPA.cert
#print axioms Peanlib.PrimeCharPA.inversePA
#print axioms Peanlib.PrimeCharPA.antiPA
#print axioms Peanlib.PrimeCharPA.factorPA
#print axioms Peanlib.PrimeCharPA.lcmLeftPA
#print axioms Peanlib.PrimeCharPA.lcmRightPA
#print axioms Peanlib.PrimeCharPA.lcmLeastPA
#print axioms Peanlib.PrimeCharPA.zeroPA
