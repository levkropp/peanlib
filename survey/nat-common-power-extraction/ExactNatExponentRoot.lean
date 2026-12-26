import NatExponentRoot
import GcdScaleRootReplay
import Mathlib.Data.Nat.Factorization.Basic
namespace RootExtract.NatExponent
open RootExtract.ScopeListSum RootExtract.Compare
theorem gcdScaleCert (a b k:Nat) : Nat.gcd (k*a) (k*b)=k*Nat.gcd a b :=
  ((nGcdIff (k*a) (k*b) (k*Nat.gcd a b)).mp (GcdScaleRootReplay.exportedNegative a b (Nat.gcd a b) k ((nGcdIff a b (Nat.gcd a b)).mpr rfl))).symm
theorem gcdPos (m n:Nat) (h:m≠0∨n≠0) : 0<Nat.gcd m n := by
  apply nPosNe
  intro e
  have hm:0∣m := e ▸ (gcdGreatest m n).1
  have hn:0∣n := e ▸ (gcdGreatest m n).2.1
  obtain ⟨x,hx⟩:=hm
  obtain ⟨y,hy⟩:=hn
  exact h.elim (fun h=>h (hx.trans (Nat.zero_mul _))) (fun h=>h (hy.trans (Nat.zero_mul _)))
theorem divExactRoot (n g:Nat) (hg:0<g) (h:g∣n) : g*(n/g)=n := by
  have eq:=RootExtract.Compare.splitNat hg n
  rw [(dvdMod g n).mp h,Nat.add_zero] at eq
  exact eq
theorem coprimeExponentExact : ∀ {a b m n:Nat}, Nat.gcd m n=1 → Nat.pow a m=Nat.pow b n → ∃ r, a=Nat.pow r n ∧ b=Nat.pow r m := by
  intro a b m n h e
  exact powRootCoprime a b m n h e
theorem arbitraryExponentExact : ∀ {a b m n:Nat}, (m≠0∨n≠0) → Nat.pow a m=Nat.pow b n → let g:=Nat.gcd m n; ∃ r, a=Nat.pow r (n/g) ∧ b=Nat.pow r (m/g) := by
  intro a b m n hmn h
  let g:=Nat.gcd m n
  have gp : 0<g:=gcdPos m n hmn
  have hm : g*(m/g)=m:=divExactRoot m g gp (gcdGreatest m n).1
  have hn : g*(n/g)=n:=divExactRoot n g gp (gcdGreatest m n).2.1
  have gcdEq : g*Nat.gcd (m/g) (n/g)=g := (gcdScaleCert (m/g) (n/g) g).symm.trans (congrArg₂ Nat.gcd hm hn)
  have gcdOne : Nat.gcd (m/g) (n/g)=1 := RootExtract.Compare.mulCancel gp (gcdEq.trans (Nat.mul_one g).symm)
  have mm : (m/g)*g=m := (Nat.mul_comm _ _).trans hm
  have nn : (n/g)*g=n := (Nat.mul_comm _ _).trans hn
  have e : Nat.pow (Nat.pow a (m/g)) g=Nat.pow (Nat.pow b (n/g)) g := by
    calc
      _ = Nat.pow a ((m/g)*g) := nPowMulExp _ _ _
      _ = Nat.pow a m := congrArg (Nat.pow a) mm
      _ = Nat.pow b n := h
      _ = Nat.pow b ((n/g)*g) := congrArg (Nat.pow b) nn.symm
      _ = Nat.pow (Nat.pow b (n/g)) g := (nPowMulExp _ _ _).symm
  exact powRootCoprime a b (m/g) (n/g) gcdOne (powInjectiveCF (Nat.pow a (m/g)) (Nat.pow b (n/g)) g gp e)
end RootExtract.NatExponent
#print axioms RootExtract.NatExponent.gcdScaleCert
#print axioms RootExtract.NatExponent.coprimeExponentExact
#print axioms RootExtract.NatExponent.arbitraryExponentExact
