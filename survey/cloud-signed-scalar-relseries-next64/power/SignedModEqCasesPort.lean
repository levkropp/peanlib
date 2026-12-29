import SignedModEqScalePort
namespace Peanlib.CloudSignedModEqCases
open Peanlib.CloudModEqTransport Peanlib.CloudModEqSigned
open Peanlib.CloudGroupPower Peanlib.CloudGroupPowerAdditiveDual Peanlib.CloudIntCastArithmetic
open Peanlib.Compare
universe u
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
variable {G:Type u} [g:AddCommGroup G]
local instance cleanZero : Zero G := g.toAddGroup.toAddMonoid.toZero
local instance cleanNeg : Neg G := g.toDivisionAddCommMonoid.toSubtractionMonoid.toSubNegMonoid.toNeg
variable {p a b:G}

private theorem scalarSplit (p:G) (n k:Nat) (hn:0<n) :
    k • p=(k/n) • (n • p)+(k%n) • p := by
  have e := congrArg (fun t:Nat=>t • p) (splitNat hn k)
  rw [addScalar,Nat.mul_comm n (k/n),scalarMul] at e
  exact e.symm

private theorem complementLT (n r:Nat) (hr:0<r) (h:r<n) : n-r<n := by
  have e := natSubAddCF (Nat.le_of_lt h)
  have h1 : (n-r)+1≤(n-r)+r := Nat.add_le_add_left hr (n-r)
  rw [e] at h1
  exact h1

theorem naturalModulusCases (n:Nat) (hn:n≠0) :
    Rel p a b ↔ ∃ i<n, Rel (n • p) a (b+i • p) := by
  have pN : 0<n := by
    cases n with
    | zero => exact False.elim (hn rfl)
    | succ n => exact Nat.succ_pos n
  constructor
  · intro h
    obtain ⟨z,hz⟩ := signedAddIff.mp h
    cases z with
    | ofNat k =>
      change b=a+(k:Int) • p at hz
      rw [natCastScalar,scalarSplit p n k pN] at hz
      cases er:k%n with
      | zero =>
        rw [er,zero_nsmul,add_zero] at hz
        refine ⟨0,pN,signedAddIff.mpr ⟨(k/n:Nat),?_⟩⟩
        rw [natCastScalar,zero_nsmul,add_zero]
        exact hz
      | succ r =>
        have hr := Nat.mod_lt k pN
        rw [er] at hr
        let i:=n-r.succ
        have hi:i<n := complementLT n r.succ (Nat.succ_pos r) hr
        refine ⟨i,hi,signedAddIff.mpr ⟨((k/n).succ:Nat),?_⟩⟩
        rw [natCastScalar]
        have he : r.succ+i=n := (Nat.add_comm r.succ i).trans (natSubAddCF (Nat.le_of_lt hr))
        calc
          b+i • p = (a+((k/n) • (n • p)+r.succ • p))+i • p := by rw [hz,er]
          _ = a+((k/n) • (n • p)+(r.succ • p+i • p)) := by
            rw [add_assoc a,add_assoc ((k/n) • (n • p))]
          _ = a+((k/n) • (n • p)+n • p) := by rw [←addScalar,he]
          _ = a+(k/n).succ • (n • p) := by rw [succ_nsmul]
    | negSucc k =>
      rw [negSuccScalar,scalarSplit p n k.succ pN] at hz
      refine ⟨k.succ%n,Nat.mod_lt _ pN,signedAddIff.mpr ⟨-((k.succ/n:Nat):Int),?_⟩⟩
      rw [negZScalar,natCastScalar]
      calc
        b+(k.succ%n) • p =
          (a+ -((k.succ/n) • (n • p)+(k.succ%n) • p))+(k.succ%n) • p := by rw [hz]
        _ = a+ -((k.succ/n) • (n • p)) := by
          rw [neg_add_rev,add_comm (-((k.succ%n) • p)) (-((k.succ/n) • (n • p))),
            ← add_assoc a (-((k.succ/n) • (n • p))) (-((k.succ%n) • p)),
            add_assoc (a+ -((k.succ/n) • (n • p))),neg_add_cancel,add_zero]
  · intro ⟨i,_,h⟩
    exact transRel (ofScalar h) (shiftSelfRight i)

theorem naturalModulusCasesForward (n:Nat) (hn:n≠0) :
    Rel p a b → ∃ i<n,Rel (n • p) a (b+i • p) := (naturalModulusCases n hn).mp
end Peanlib.CloudSignedModEqCases
