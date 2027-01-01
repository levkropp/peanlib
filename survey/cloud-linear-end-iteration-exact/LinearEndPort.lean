import CastMapPrimePort
import Mathlib.Algebra.Module.LinearMap.End
namespace Peanlib.CloudLinearEnd
open Peanlib.CloudNatCastMapPrime
universe u v
variable {R:Type u} {M:Type v} [Semiring R] [AddCommMonoid M] [Module R M]
private def app (f:Module.End R M) (x:M):M:=f.toAddHom.toFun x
private def cleanComp (f g:Module.End R M):Module.End R M where
  toFun := fun x=>app f (app g x)
  map_add' := fun x y=>by
    have hg:=g.toAddHom.map_add' x y
    change app g (x+y)=app g x+app g y at hg
    rw [hg]
    exact f.toAddHom.map_add' _ _
  map_smul' := fun r x=>by
    change app f (app g (r•x))=r•app f (app g x)
    have hg:=g.toMulActionHom.map_smul' r x
    change app g (r•x)=r•app g x at hg
    rw [hg]
    exact f.toMulActionHom.map_smul' _ _
@[instance_reducible] private def cleanOne : One (Module.End R M) := ⟨LinearMap.id⟩
@[instance_reducible] private def cleanMul : Mul (Module.End R M) := ⟨cleanComp⟩
private def powCF (f:Module.End R M) (n:Nat):Module.End R M := @npowRec (Module.End R M) cleanOne cleanMul n f
private theorem zeroCF (f:Module.End R M):app f 0=0 := by
  have h:=f.toMulActionHom.map_smul' (0:R) (0:M)
  change app f ((0:R)•(0:M))=(0:R)•app f 0 at h
  rw [zero_smul,zero_smul] at h
  exact h
theorem powApply (f:Module.End R M) (n:Nat) (m:M):app (powCF f n) m=(app f)^[n] m := by
  refine propagate (fun n=>∀ m:M,app (powCF f n) m=(app f)^[n] m) ?_ ?_ n m
  · intro m;rfl
  · intro k ih m
    change app (powCF f k) (app f m)=(app f)^[k+1] m
    exact ih _
theorem iterInj {f':Module.End R M} (h:Function.Injective (app f')):∀ n:Nat,Function.Injective (app (powCF f' n)) := by
  intro n
  refine propagate (fun n=>Function.Injective (app (powCF f' n))) ?_ ?_ n
  · intro x y e;exact e
  · intro k ih x y e;exact h (ih e)
theorem iterSurj {f':Module.End R M} (h:Function.Surjective (app f')):∀ n:Nat,Function.Surjective (app (powCF f' n)) := by
  intro n
  refine propagate (fun n=>Function.Surjective (app (powCF f' n))) ?_ ?_ n
  · intro y;exact ⟨y,rfl⟩
  · intro k ih y
    obtain ⟨a,ha⟩:=ih y
    obtain ⟨b,hb⟩:=h a
    exact ⟨b,by change app (powCF f' k) (app f' b)=y;rw [hb];exact ha⟩
theorem iterBij {f':Module.End R M} (h:Function.Bijective (app f')):∀ n:Nat,Function.Bijective (app (powCF f' n)) :=
  fun n=>⟨iterInj h.1 n,iterSurj h.2 n⟩
private theorem powZeroCF (f:Module.End R M) (n:Nat):app (powCF f n) 0=0 := by
  refine propagate (fun n=>app (powCF f n) 0=0) ?_ ?_ n
  · rfl
  · intro k ih
    change app (powCF f k) (app f 0)=0
    rw [zeroCF,ih]
private theorem appComm (f:Module.End R M) (n:Nat) (x:M):
    app (powCF f n) (app f x)=app f (app (powCF f n) x) := by
  refine propagate (fun n=>∀ x:M,app (powCF f n) (app f x)=app f (app (powCF f n) x)) ?_ ?_ n x
  · intro x;rfl
  · intro k ih x
    change app (powCF f k) (app f (app f x))=app f (app (powCF f k) (app f x))
    exact ih (app f x)
theorem zeroBeyond {f:Module.End R M} {m:M} {k l:Nat} (hk:k≤l) (hm:app (powCF f k) m=0) :
    app (powCF f l) m=0 := by
  obtain ⟨d,e⟩:=Nat.le.dest hk
  have h:=propagate (fun d=>app (powCF f (k+d)) m=0) hm ?_ d
  · exact e▸h
  · intro d ih
    change app (powCF f (k+d)) (app f m)=0
    rw [appComm,ih,zeroCF]
theorem injectiveReverse {f':Module.End R M} {n:Nat} (hn:n≠0) (h:Function.Injective (app (powCF f' n))) : Function.Injective (app f') := by
  have hh:Function.Injective ((app f')^[n]) := fun x y e=>h ((powApply f' n x).trans (e.trans (powApply f' n y).symm))
  intro x y e
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ k=>
    apply hh
    change (app f')^[k] (app f' x)=(app f')^[k] (app f' y)
    rw [e]
theorem surjectiveReverse {f':Module.End R M} {n:Nat} (hn:n≠0) (h:Function.Surjective (app (powCF f' n))) : Function.Surjective (app f') := by
  intro y
  obtain ⟨x,e⟩:=h y
  cases n with
  | zero=>exact False.elim (hn rfl)
  | succ k=>
    refine ⟨app (powCF f' k) x,?_⟩
    exact (appComm f' k x).symm.trans e
theorem idPow (n:Nat):powCF (LinearMap.id:Module.End R M) n=LinearMap.id := by
  refine propagate (fun n=>powCF (LinearMap.id:Module.End R M) n=LinearMap.id) ?_ ?_ n
  · rfl
  · intro k ih
    change cleanComp (powCF LinearMap.id k) LinearMap.id=LinearMap.id
    rw [ih]
    rfl
theorem coePow (f:Module.End R M) (n:Nat):app (powCF f n)=(app f)^[n] := by
  refine propagate (fun n=>app (powCF f n)=(app f)^[n]) ?_ ?_ n
  · rfl
  · intro k ih
    change (fun x=>app (powCF f k) (app f x))=(app f)^[k+1]
    rw [ih]
    rfl
theorem iterateSuccLeft {f':Module.End R M} (n:Nat):
    powCF f' (n+1)=cleanComp f' (powCF f' n) := by
  refine propagate (fun n=>powCF f' (n+1)=cleanComp f' (powCF f' n)) ?_ ?_ n
  · rfl
  · intro k ih
    change cleanComp (powCF f' (k+1)) f'=cleanComp f' (cleanComp (powCF f' k) f')
    rw [ih]
    rfl
section Semilinear
universe a b
variable {R₂:Type a} {M₂:Type b} [Semiring R₂] [AddCommMonoid M₂] [Module R₂ M₂] {σ₁₂:R→+*R₂}
private def semApp (f:M→ₛₗ[σ₁₂] M₂) (x:M):M₂:=f.toAddHom.toFun x
private def leftComp (g:Module.End R₂ M₂) (f:M→ₛₗ[σ₁₂] M₂):M→ₛₗ[σ₁₂] M₂ where
  toFun x:=app g (semApp f x)
  map_add' :=fun x y=>by
    have hf:=f.toAddHom.map_add' x y
    change semApp f (x+y)=semApp f x+semApp f y at hf
    rw [hf]
    exact g.toAddHom.map_add' _ _
  map_smul' :=fun r x=>by
    have hf:=f.toMulActionHom.map_smul' r x
    change semApp f (r•x)=σ₁₂ r•semApp f x at hf
    rw [hf]
    exact g.toMulActionHom.map_smul' _ _
private def rightComp (f:M→ₛₗ[σ₁₂] M₂) (g:Module.End R M):M→ₛₗ[σ₁₂] M₂ where
  toFun x:=semApp f (app g x)
  map_add' :=fun x y=>by
    have hg:=g.toAddHom.map_add' x y
    change app g (x+y)=app g x+app g y at hg
    rw [hg]
    exact f.toAddHom.map_add' _ _
  map_smul' :=fun r x=>by
    have hg:=g.toMulActionHom.map_smul' r x
    change app g (r•x)=r•app g x at hg
    rw [hg]
    exact f.toMulActionHom.map_smul' _ _
private theorem commuteIterateCore {f:M→ₛₗ[σ₁₂] M₂} {g:Module.End R M} {g₂:Module.End R₂ M₂}
    (h:leftComp g₂ f=rightComp f g) (k:Nat):
    leftComp (powCF g₂ k) f=rightComp f (powCF g k) := by
  refine propagate (fun n=>leftComp (powCF g₂ n) f=rightComp f (powCF g n)) ?_ ?_ k
  · rfl
  · intro n ih
    calc
      leftComp (powCF g₂ (n+1)) f=leftComp (powCF g₂ n) (leftComp g₂ f):=rfl
      _=leftComp (powCF g₂ n) (rightComp f g):=congrArg (leftComp (powCF g₂ n)) h
      _=rightComp (leftComp (powCF g₂ n) f) g:=rfl
      _=rightComp (rightComp f (powCF g n)) g:=congrArg (fun t=>rightComp t g) ih
      _=rightComp f (powCF g (n+1)):=rfl
end Semilinear
universe uR uS uM uN
theorem commuteIterate {R':Type uR} {S':Type uS} {M':Type uM} {N':Type uN}
    [Semiring R'] [AddCommMonoid M'] [Module R' M']
    [Semiring S'] [AddCommMonoid N'] [Module S' N'] {σ:R'→+*S'}
    {f:M'→ₛₗ[σ] N'} {g:Module.End R' M'} {g₂:Module.End S' N'}
    (h:leftComp g₂ f=rightComp f g) (k:Nat):
    leftComp (powCF g₂ k) f=rightComp f (powCF g k) :=
  commuteIterateCore h k

end Peanlib.CloudLinearEnd
#print axioms Peanlib.CloudLinearEnd.powApply
#print axioms Peanlib.CloudLinearEnd.iterInj
#print axioms Peanlib.CloudLinearEnd.iterSurj
#print axioms Peanlib.CloudLinearEnd.iterBij
#print axioms Peanlib.CloudLinearEnd.zeroBeyond

#print axioms Peanlib.CloudLinearEnd.injectiveReverse
#print axioms Peanlib.CloudLinearEnd.surjectiveReverse
#print axioms Peanlib.CloudLinearEnd.idPow

#print axioms Peanlib.CloudLinearEnd.coePow
#print axioms Peanlib.CloudLinearEnd.iterateSuccLeft
#print axioms Peanlib.CloudLinearEnd.commuteIterate
