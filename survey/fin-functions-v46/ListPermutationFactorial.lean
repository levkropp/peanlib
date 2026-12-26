import ListPermutationOrigin
namespace Peanlib.ListPermutationFactorial
open Peanlib.FinTableBase
open Peanlib.ListPermRecClean
open Peanlib.ListPermutationOrigin
abbrev FactorGraph (n y:Nat) := NEx fun a=>NEx fun b=>NPair (Cell a b 0 1)
  (NPair (∀ i x,NLt i n→Cell a b i x→Cell a b (i+1) ((i+1)*x)) (Cell a b n y))
abbrev FactStepLaw := ∀ n x y,FactorGraph n x→FactorGraph (n+1) y→y=(n+1)*x
abbrev Cert := NPair Peanlib.FinSumClean.Cert FactStepLaw
theorem sumCert (cert:Cert) : Peanlib.FinSumClean.Cert := fun no=>cert (fun law _=>law no)
theorem stepLaw (cert:Cert) : FactStepLaw := fun n x y hx hy=>Decidable.byContradiction fun no=>cert (fun _ law=>no (law n x y hx hy))
theorem nativeGraph (app:AppendLaw) (n:Nat) : FactorGraph n (Nat.factorial n) := by
  intro no
  apply tableExists app Nat.factorial (n+1)
  intro a ha
  apply ha
  intro b t
  apply no a
  intro nb
  apply nb b
  intro both
  apply both (t 0 ((nLtIff _ _).mpr (Nat.succ_pos _)))
  intro sc
  apply sc
  · intro i x hi hx
    have h := (nLtIff _ _).mp hi
    have ex := cellUnique hx (t i ((nLtIff _ _).mpr (Nat.lt_trans h (Nat.lt_succ_self _))))
    rw [ex]
    exact t (i+1) ((nLtIff _ _).mpr (Nat.succ_lt_succ h))
  · exact t n ((nLtIff _ _).mpr (Nat.lt_succ_self _))
theorem factStep (cert:Cert) (n:Nat) : Nat.factorial (n+1)=(n+1)*Nat.factorial n :=
  stepLaw cert n _ _ (nativeGraph (Peanlib.FinSumClean.sumAppend (sumCert cert)) n)
    (nativeGraph (Peanlib.FinSumClean.sumAppend (sumCert cert)) (n+1))
theorem auxFactorial (cert:Cert) {α:Type u} (ts is:List α) :
    (permAuxCF ts is).length+Nat.factorial is.length=Nat.factorial (ts.length+is.length) := by
  apply recCF (C:=fun ts is=>(permAuxCF ts is).length+Nat.factorial is.length=Nat.factorial (ts.length+is.length))
  · intro is
    rw [auxNil]
    change 0+Nat.factorial is.length=Nat.factorial (0+is.length)
    rw [Nat.zero_add,Nat.zero_add]
  · intro t ts is ih1 ih2
    rw [auxCons,Peanlib.ListPermutationLength.foldLength (sumCert cert) t ts _ _ is.length (fun l h=>permMemberLength is l h)]
    have ei : (permCF is).length=Nat.factorial is.length := ih2
    rw [ei]
    let n := is.length
    let F := Nat.factorial n
    let A := (permAuxCF ts (t::is)).length
    change n*F+A+F=Nat.factorial ((ts.length+1)+n)
    calc
      n*F+A+F = A+(n*F+F) := (congrArg (fun z=>z+F) (Nat.add_comm _ _)).trans (Nat.add_assoc _ _ _)
      _ = A+(n+1)*F := congrArg (Nat.add A) (Nat.succ_mul n F).symm
      _ = A+Nat.factorial (n+1) := congrArg (Nat.add A) (factStep cert n).symm
      _ = Nat.factorial (ts.length+(n+1)) := ih1
      _ = Nat.factorial ((ts.length+1)+n) := congrArg Nat.factorial (Nat.succ_add ts.length n).symm
theorem permFactorial (cert:Cert) {α:Type u} (l:List α) : (permCF l).length=Nat.factorial l.length := auxFactorial cert l []
end Peanlib.ListPermutationFactorial
#print axioms Peanlib.ListPermutationFactorial.sumCert
#print axioms Peanlib.ListPermutationFactorial.stepLaw
#print axioms Peanlib.ListPermutationFactorial.nativeGraph
#print axioms Peanlib.ListPermutationFactorial.factStep
#print axioms Peanlib.ListPermutationFactorial.auxFactorial
#print axioms Peanlib.ListPermutationFactorial.permFactorial

