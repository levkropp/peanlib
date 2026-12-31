import PeriodReach
import GraphHost
namespace Peanlib.CloudPeriodCombined
open Function Peanlib.CloudPeriodReach Peanlib.CloudNatCastMapPrime Peanlib.Compare
universe u v
variable {A:Type u} {B:Type v} {f:A→A} {h:B→B} {x a:A} {b:B} {m n:Nat}
theorem compLcm {g:A→A} (hc:Function.Commute f g) (hf:IsPeriodicPt f m x) (hg:IsPeriodicPt g n x) :
    IsPeriodicPt (Function.comp f g) (Nat.lcm m n) x :=
  periodComp hc (transDvd hf (lcmLeast m n).1) (transDvd hg (lcmLeast m n).2.1)
private theorem gcdZero (b:Nat) : Nat.gcd 0 b=b :=
  ((greatestIff 0 b b).mp ⟨dvdToZero _,dvdSelf _,fun _ _ h=>h⟩).symm
private theorem gcdStep (a b:Nat) (ha:0<a) : Nat.gcd a b=Nat.gcd (b%a) a :=
  ((greatestIff a b (Nat.gcd (b%a) a)).mp (stepGreatest ha (gcdGreatest (b%a) a))).symm
theorem gcdPeriod (hm:IsPeriodicPt f m x) (hn:IsPeriodicPt f n x) : IsPeriodicPt f (Nat.gcd m n) x := by
  have e:∀ k:Nat,∀ i≤k,∀ j:Nat,IsPeriodicPt f i x→IsPeriodicPt f j x→IsPeriodicPt f (Nat.gcd i j) x := by
    refine propagate (fun k=>∀ i≤k,∀ j:Nat,IsPeriodicPt f i x→IsPeriodicPt f j x→IsPeriodicPt f (Nat.gcd i j) x) ?_ ?_
    · intro i hi j _ hj
      have eq:=Nat.le_antisymm hi (Nat.zero_le i)
      rw [eq,gcdZero]
      exact hj
    · intro k ih i hi j hf hg
      cases Nat.lt_or_ge i (k+1) with
      | inl lt=>exact ih i (Nat.le_of_lt_succ lt) j hf hg
      | inr ge=>
        have eq:=Nat.le_antisymm hi ge
        subst i
        rw [gcdStep _ _ (Nat.succ_pos k)]
        exact ih _ (Nat.le_of_lt_succ (Nat.mod_lt j (Nat.succ_pos k))) (k+1) (periodMod hg hf) hf
  exact e m m (Nat.le_refl m) n hm hn
private theorem prodIter (f:A→A) (h:B→B) (n:Nat) (x:A×B) :
    (Prod.map f h)^[n] x = (f^[n] x.1,h^[n] x.2) := by
  refine propagate (fun k=>∀ z:A×B,(Prod.map f h)^[k] z = (f^[k] z.1,h^[k] z.2)) ?_ ?_ n x
  · intro z;cases z;rfl
  · intro k ih z
    exact ih (Prod.map f h z)
theorem productIff (x:A×B) :
    IsPeriodicPt (Prod.map f h) n x ↔ IsPeriodicPt f n x.1 ∧ IsPeriodicPt h n x.2 := by
  change (Prod.map f h)^[n] x = x ↔ f^[n] x.1=x.1 ∧ h^[n] x.2=x.2
  rw [prodIter]
  constructor
  · intro e;exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩
  · intro ⟨hf,hh⟩;exact Prod.ext hf hh
theorem productPeriod (ha:IsPeriodicPt f n a) (hb:IsPeriodicPt h n b) :
    IsPeriodicPt (Prod.map f h) n (a,b) := (productIff _).mpr ⟨ha,hb⟩
end Peanlib.CloudPeriodCombined
#print axioms Peanlib.CloudPeriodCombined.compLcm
#print axioms Peanlib.CloudPeriodCombined.gcdPeriod
#print axioms Peanlib.CloudPeriodCombined.productIff
#print axioms Peanlib.CloudPeriodCombined.productPeriod
