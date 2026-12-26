import JacobiSuppFormal
import JacobiSignedNative
namespace Peanlib.JacobiSuppNative
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QRNative Peanlib.LegendreGateway Peanlib.JacobiNative Peanlib.LegendreSignedNative Peanlib.JacobiSignedNative
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
set_option linter.style.haveILetI false
abbrev Fav (n r s:Nat) := (nRem n 8 r→False)→nRem n 8 s
abbrev CharGraph (n r s z:Nat) := NPair (Fav n r s→z=1) ((Fav n r s→False)→z=2)
abbrev RowLaw (a A r s:Nat) := ∀ p z:Nat, PrimePA p→p≠2→SignedRow p a A z→CharGraph p r s z
abbrev FoldLaw (a A r s:Nat) := ∀ c d n v z w:Nat, GoodGraph c d n→FGraph c d n v→JGraphSigned a A c d n z→
  CharGraph v r s w→CongPA 3 z w
abbrev NegOneRow := RowLaw 0 1 1 5
abbrev TwoRow := RowLaw 2 0 1 7
abbrev NegTwoRow := RowLaw 0 2 1 3
abbrev NegOneFold := FoldLaw 0 1 1 5
abbrev TwoFold := FoldLaw 2 0 1 7
abbrev NegTwoFold := FoldLaw 0 2 1 3
theorem checked : NPair AppendLaw (NPair NegOneRow (NPair TwoRow (NPair NegTwoRow (NPair NegOneFold (NPair TwoFold NegTwoFold))))) :=
  Peanlib.JacobiSuppLinks.exportedNegative

def chiCode (n r s:Nat) : Nat := if n%8=r then 1 else if n%8=s then 1 else 2

theorem chiGraph (n r s:Nat) : CharGraph n r s (chiCode n r s) := by
  unfold chiCode
  by_cases hr:n%8=r
  · rw [if_pos hr]
    intro deny
    apply deny (fun _=>rfl)
    intro bad
    apply False.elim
    exact bad (fun h=>False.elim (h ((nmodIff _ _ _).mpr hr.symm)))
  · rw [if_neg hr]
    by_cases hs:n%8=s
    · rw [if_pos hs]
      intro deny
      apply deny (fun _=>rfl)
      intro bad
      exact False.elim (bad (fun _=>(nmodIff _ _ _).mpr hs.symm))
    · rw [if_neg hs]
      intro deny
      apply deny
      · intro fav
        exact False.elim (hs ((nmodIff _ _ _).mp (fav (fun h=>hr ((nmodIff _ _ _).mp h).symm))).symm)
      · intro _
        rfl

theorem chiUnique (n r s x y:Nat) (hx:CharGraph n r s x) (hy:CharGraph n r s y) : x=y := by
  apply Decidable.byContradiction
  intro bad
  apply hx
  intro yesx nox
  apply hy
  intro yesy noy
  by_cases hr:n%8=r
  · have fav:Fav n r s := fun h=>False.elim (h ((nmodIff _ _ _).mpr hr.symm))
    exact bad ((yesx fav).trans (yesy fav).symm)
  · by_cases hs:n%8=s
    · have fav:Fav n r s := fun _=>(nmodIff _ _ _).mpr hs.symm
      exact bad ((yesx fav).trans (yesy fav).symm)
    · have nf:Fav n r s→False := fun fav=>hs ((nmodIff _ _ _).mp (fav (fun h=>hr ((nmodIff _ _ _).mp h).symm))).symm
      exact bad ((nox nf).trans (noy nf).symm)

theorem negOnePrime (p:Nat) [hp:Fact (factorPrime p)] (h2:p≠2) :
  cleanLegendre p hp.out (-1)=decode3 (chiCode p 1 5) := by
  have eqCode:code p (-1)=chiCode p 1 5 := by
    apply Decidable.byContradiction
    intro bad
    apply checked
    intro _ rest
    apply rest
    intro law _
    exact bad (chiUnique p 1 5 _ _ (law p _ (primePAFromValue p hp.out) h2 (signedRow p hp.out (-1))) (chiGraph p 1 5))
  exact (codeDecode p hp.out (-1)).symm.trans (congrArg decode3 eqCode)

theorem twoPrime (p:Nat) [hp:Fact (factorPrime p)] (h2:p≠2) :
  cleanLegendre p hp.out 2=decode3 (chiCode p 1 7) := by
  have eqCode:code p 2=chiCode p 1 7 := by
    apply Decidable.byContradiction
    intro bad
    apply checked
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact bad (chiUnique p 1 7 _ _ (law p _ (primePAFromValue p hp.out) h2 (signedRow p hp.out 2)) (chiGraph p 1 7))
  exact (codeDecode p hp.out 2).symm.trans (congrArg decode3 eqCode)

theorem negTwoPrime (p:Nat) [hp:Fact (factorPrime p)] (h2:p≠2) :
  cleanLegendre p hp.out (-2)=decode3 (chiCode p 1 3) := by
  have eqCode:code p (-2)=chiCode p 1 3 := by
    apply Decidable.byContradiction
    intro bad
    apply checked
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro _ rest
    apply rest
    intro law _
    exact bad (chiUnique p 1 3 _ _ (law p _ (primePAFromValue p hp.out) h2 (signedRow p hp.out (-2))) (chiGraph p 1 3))
  exact (codeDecode p hp.out (-2)).symm.trans (congrArg decode3 eqCode)

def negOnePrimeTarget : Prop := ∀ (p:Nat) [hp:Fact (factorPrime p)], p≠2 →
  cleanLegendre p hp.out (-1)=decode3 (chiCode p 1 5)
def twoPrimeTarget : Prop := ∀ (p:Nat) [hp:Fact (factorPrime p)], p≠2 →
  cleanLegendre p hp.out 2=decode3 (chiCode p 1 7)
def negTwoPrimeTarget : Prop := ∀ (p:Nat) [hp:Fact (factorPrime p)], p≠2 →
  cleanLegendre p hp.out (-2)=decode3 (chiCode p 1 3)
theorem negOnePrimeProof : negOnePrimeTarget := @negOnePrime
theorem twoPrimeProof : twoPrimeTarget := @twoPrime
theorem negTwoPrimeProof : negTwoPrimeTarget := @negTwoPrime

theorem negOneJacobi (n:Nat) (hn:OddN n) : decode3 (signedJacobiCode (-1) n)=decode3 (chiCode n 1 5) := by
  apply Decidable.byContradiction
  intro bad
  let l:=cleanPrimeFactorsList n
  apply tableExists appendLaw (readNat l) l.length
  intro c hc;apply hc
  intro d tbl
  have prod:FGraph c d l.length n := factorProduct (oddNonzero hn) ▸ listProductFromTable l c d tbl
  apply checked
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro law _
  exact bad (residueDecode (law c d l.length n (signedJacobiCode (-1) n) (chiCode n 1 5)
    (goodFromTable n c d hn tbl) prod (signedJacobiFromTable (-1) n c d tbl) (chiGraph n 1 5)))

def negOneJacobiTarget : Prop := ∀ (n:Nat), OddN n→decode3 (signedJacobiCode (-1) n)=decode3 (chiCode n 1 5)
theorem negOneJacobiProof : negOneJacobiTarget := negOneJacobi

theorem twoJacobi (n:Nat) (hn:OddN n) : decode3 (signedJacobiCode 2 n)=decode3 (chiCode n 1 7) := by
  apply Decidable.byContradiction
  intro bad
  let l:=cleanPrimeFactorsList n
  apply tableExists appendLaw (readNat l) l.length
  intro c hc;apply hc
  intro d tbl
  have prod:FGraph c d l.length n := factorProduct (oddNonzero hn) ▸ listProductFromTable l c d tbl
  apply checked
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro law _
  exact bad (residueDecode (law c d l.length n (signedJacobiCode 2 n) (chiCode n 1 7)
    (goodFromTable n c d hn tbl) prod (signedJacobiFromTable 2 n c d tbl) (chiGraph n 1 7)))

def twoJacobiTarget : Prop := ∀ (n:Nat), OddN n→decode3 (signedJacobiCode 2 n)=decode3 (chiCode n 1 7)
theorem twoJacobiProof : twoJacobiTarget := twoJacobi

theorem negTwoJacobi (n:Nat) (hn:OddN n) : decode3 (signedJacobiCode (-2) n)=decode3 (chiCode n 1 3) := by
  apply Decidable.byContradiction
  intro bad
  let l:=cleanPrimeFactorsList n
  apply tableExists appendLaw (readNat l) l.length
  intro c hc;apply hc
  intro d tbl
  have prod:FGraph c d l.length n := factorProduct (oddNonzero hn) ▸ listProductFromTable l c d tbl
  apply checked
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ rest
  apply rest
  intro _ law
  exact bad (residueDecode (law c d l.length n (signedJacobiCode (-2) n) (chiCode n 1 3)
    (goodFromTable n c d hn tbl) prod (signedJacobiFromTable (-2) n c d tbl) (chiGraph n 1 3)))

def negTwoJacobiTarget : Prop := ∀ (n:Nat), OddN n→decode3 (signedJacobiCode (-2) n)=decode3 (chiCode n 1 3)
theorem negTwoJacobiProof : negTwoJacobiTarget := negTwoJacobi
end Peanlib.JacobiSuppNative
#print axioms Peanlib.JacobiSuppNative.checked
#print axioms Peanlib.JacobiSuppNative.chiGraph
#print axioms Peanlib.JacobiSuppNative.chiUnique
#print axioms Peanlib.JacobiSuppNative.negOnePrime
#print axioms Peanlib.JacobiSuppNative.twoPrime
#print axioms Peanlib.JacobiSuppNative.negTwoPrime
#print axioms Peanlib.JacobiSuppNative.negOnePrimeProof
#print axioms Peanlib.JacobiSuppNative.twoPrimeProof
#print axioms Peanlib.JacobiSuppNative.negTwoPrimeProof
#print axioms Peanlib.JacobiSuppNative.negOneJacobi
#print axioms Peanlib.JacobiSuppNative.twoJacobi
#print axioms Peanlib.JacobiSuppNative.negTwoJacobi
#print axioms Peanlib.JacobiSuppNative.negOneJacobiProof
#print axioms Peanlib.JacobiSuppNative.twoJacobiProof
#print axioms Peanlib.JacobiSuppNative.negTwoJacobiProof
