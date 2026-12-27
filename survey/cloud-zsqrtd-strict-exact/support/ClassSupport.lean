import ZsqrtdMulSupport
import ScalarClassReplay
namespace Peanlib.QuadScalarClasses
open Peanlib.Compare Peanlib.SignedEncoding Peanlib.ZsqrtdMulSupport
abbrev Nontriv := (0:Nat)=1→False
abbrev Inject := ∀ m n:Nat,m+0=0+n→m=n
abbrev Pos := ∀ c d a b:Nat,NG c d (pc a) (pc b)
abbrev Cert := nPair Nontriv (nPair Inject Pos)
theorem checked:Cert := ScalarClassReplay.exportedNegative
theorem lft {P Q:Prop}[Stable P](h:nPair P Q):P:=Stable.take (fun no=>h (fun p _=>no p))
theorem rgt {P Q:Prop}[Stable Q](h:nPair P Q):Q:=Stable.take (fun no=>h (fun _ q=>no q))
theorem not01 : Nontriv := lft checked
theorem injectCF : Inject := lft (rgt checked)
theorem posCF : Pos := rgt (rgt checked)
def qNat {d:Int}(n:Nat):Zsqrtd d := ⟨Int.ofNat n,0⟩
def qSub {d:Int}(a b:Zsqrtd d):Zsqrtd d:=⟨a.re-b.re,a.im-b.im⟩
def qLe {d:Nat}(a b:Zsqrtd (Int.ofNat d)):Prop:=Zsqrtd.Nonneg (qSub b a)
theorem exactNontriv {d:Int}:Nontrivial (Zsqrtd d) := by
 refine ⟨⟨qNat 0,qNat 1,?_⟩⟩
 intro h
 exact not01 (Int.ofNat.inj (congrArg Zsqrtd.re h))
theorem exactPositiveOne {d:Nat}:qLe (qNat (d:=Int.ofNat d) 0) (qNat 1) := by
 change Zsqrtd.Nonnegg d 1 (1:Int) 0
 exact (graphIff d 1 1 0).mp (posCF d 1 1 0)
end Peanlib.QuadScalarClasses
#print axioms Peanlib.QuadScalarClasses.checked
#print axioms Peanlib.QuadScalarClasses.exactNontriv
#print axioms Peanlib.QuadScalarClasses.exactPositiveOne
