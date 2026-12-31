import GroupPowerPort
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
namespace Peanlib.CloudSubstructurePow
open Peanlib.CloudNatCastMapPrime
universe u v
theorem genericPow {M:Type u} {A:Type v} [Monoid M] [SetLike A M] [SubmonoidClass A M] {S:A} {x:M}
    (hx:x∈S) : ∀ n:Nat, x^n∈S := by
  intro n
  refine propagate (fun k=>x^k∈S) ?_ ?_ n
  · rw [pow_zero]; exact OneMemClass.one_mem S
  · intro k ih;rw [pow_succ];exact MulMemClass.mul_mem ih hx
theorem genericSMul {M:Type u} {A:Type v} [AddMonoid M] [SetLike A M] [AddSubmonoidClass A M] {S:A} {x:M}
    (hx:x∈S) : ∀ n:Nat, n•x∈S := by
  intro n
  refine propagate (fun k=>k•x∈S) ?_ ?_ n
  · rw [zero_nsmul];exact ZeroMemClass.zero_mem S
  · intro k ih;rw [succ_nsmul];exact AddMemClass.add_mem ih hx
private theorem zNat {G:Type u} [DivInvMonoid G] (x:G) (n:Nat) : x^(n:Int)=x^n := by
  refine propagate (fun k=>x^(k:Int)=x^k) ?_ ?_ n
  · exact (DivInvMonoid.zpow_zero' x).trans (pow_zero x).symm
  · intro k h;exact (DivInvMonoid.zpow_succ' k x).trans ((congrArg (fun t=>t*x) h).trans (pow_succ x k).symm)
private theorem zNeg {G:Type u} [DivInvMonoid G] (x:G) (n:Nat) : x^(Int.negSucc n)=(x^(n+1))⁻¹ :=
  (DivInvMonoid.zpow_neg' n x).trans (congrArg Inv.inv (zNat x n.succ))
private theorem zNatAdd {G:Type u} [SubNegMonoid G] (x:G) (n:Nat) : (n:Int)•x=n•x := by
  refine propagate (fun k=>(k:Int)•x=k•x) ?_ ?_ n
  · exact (SubNegMonoid.zsmul_zero' x).trans (zero_nsmul x).symm
  · intro k h;exact (SubNegMonoid.zsmul_succ' k x).trans ((congrArg (fun t=>t+x) h).trans (succ_nsmul x k).symm)
private theorem zNegAdd {G:Type u} [SubNegMonoid G] (x:G) (n:Nat) : (Int.negSucc n)•x= -((n+1)•x) :=
  (SubNegMonoid.zsmul_neg' n x).trans (congrArg Neg.neg (zNatAdd x n.succ))
theorem genericZPow {M:Type u} {S:Type v} [DivInvMonoid M] [SetLike S M] [SubgroupClass S M] {K:S} {x:M}
    (hx:x∈K) : ∀ n:Int, x^n∈K := by
  intro n;cases n with
  | ofNat k=>change x^(k:Int)∈K;rw [zNat];exact genericPow hx k
  | negSucc k=>rw [zNeg];exact InvMemClass.inv_mem (genericPow hx k.succ)
theorem genericZSMul {M:Type u} {S:Type v} [SubNegMonoid M] [SetLike S M] [AddSubgroupClass S M] {K:S} {x:M}
    (hx:x∈K) : ∀ n:Int, n•x∈K := by
  intro n;cases n with
  | ofNat k=>change (k:Int)•x∈K;rw [zNatAdd];exact genericSMul hx k
  | negSucc k=>rw [zNegAdd];exact NegMemClass.neg_mem (genericSMul hx k.succ)
private def subtypePow {M:Type u} [Monoid M] {A:Type v} [SetLike A M] [SubmonoidClass A M] {S:A} (x:Subtype (fun a:M=>a∈S)) (n:Nat) :
    Subtype (fun a:M=>a∈S) := ⟨x.val^n,genericPow x.property n⟩
private def subtypeSMul {M:Type u} [AddMonoid M] {A:Type v} [SetLike A M] [AddSubmonoidClass A M] {S:A} (x:Subtype (fun a:M=>a∈S)) (n:Nat) :
    Subtype (fun a:M=>a∈S) := ⟨n•x.val,genericSMul x.property n⟩
theorem coeSubPow {M:Type v} [Monoid M] {A:Type u} [SetLike A M] [SubmonoidClass A M] {S:A}
    (x:Subtype (fun a:M=>a∈S)) (n:Nat) : (subtypePow x n).val=x.val^n := rfl
theorem mkSubPow {M:Type v} [Monoid M] {A:Type u} [SetLike A M] [SubmonoidClass A M] {S:A}
    (x:M) (hx:x∈S) (n:Nat) : subtypePow ⟨x,hx⟩ n=⟨x^n,genericPow hx n⟩ := rfl
theorem coeSubSMul {M:Type v} [AddMonoid M] {A:Type u} [SetLike A M] [AddSubmonoidClass A M] {S:A}
    (x:Subtype (fun a:M=>a∈S)) (n:Nat) : (subtypeSMul x n).val=n•x.val := rfl
theorem mkSubSMul {M:Type v} [AddMonoid M] {A:Type u} [SetLike A M] [AddSubmonoidClass A M] {S:A}
    (x:M) (hx:x∈S) (n:Nat) : subtypeSMul ⟨x,hx⟩ n=⟨n•x,genericSMul hx n⟩ := rfl
private def subtypeZPow {M:Type u} [DivInvMonoid M] {S:Type v} [SetLike S M] [SubgroupClass S M] {K:S} (x:Subtype (fun a:M=>a∈K)) (n:Int) :
    Subtype (fun a:M=>a∈K) := ⟨x.val^n,genericZPow x.property n⟩
private def subtypeZSMul {M:Type u} [SubNegMonoid M] {S:Type v} [SetLike S M] [AddSubgroupClass S M] {K:S} (x:Subtype (fun a:M=>a∈K)) (n:Int) :
    Subtype (fun a:M=>a∈K) := ⟨n•x.val,genericZSMul x.property n⟩
theorem coeGroupPow {G:Type u} [Group G] {S:Type v} {H:S} [SetLike S G] [SubgroupClass S G]
    (x:Subtype (fun a:G=>a∈H)) (n:Nat) : (subtypePow x n).val=x.val^n := rfl
theorem coeGroupZPow {G:Type u} [Group G] {S:Type v} {H:S} [SetLike S G] [SubgroupClass S G]
    (x:Subtype (fun a:G=>a∈H)) (n:Int) : (subtypeZPow x n).val=x.val^n := rfl
theorem coeGroupSMul {G:Type u} [AddGroup G] {S:Type v} {H:S} [SetLike S G] [AddSubgroupClass S G]
    (x:Subtype (fun a:G=>a∈H)) (n:Nat) : (subtypeSMul x n).val=n•x.val := rfl
theorem coeGroupZSMul {G:Type u} [AddGroup G] {S:Type v} {H:S} [SetLike S G] [AddSubgroupClass S G]
    (x:Subtype (fun a:G=>a∈H)) (n:Int) : (subtypeZSMul x n).val=n•x.val := rfl
theorem nominalMonoPow {M:Type u} [Monoid M] (S:Submonoid M) {x:M} (hx:S.carrier x) : ∀ n:Nat, S.carrier (x^n) := by
  intro n;refine propagate (fun k=>S.carrier (x^k)) ?_ ?_ n
  · rw [pow_zero];exact S.one_mem'
  · intro k ih;rw [pow_succ];exact S.mul_mem' ih hx
theorem nominalMonoSMul {M:Type u} [AddMonoid M] (S:AddSubmonoid M) {x:M} (hx:S.carrier x) : ∀ n:Nat, S.carrier (n•x) := by
  intro n;refine propagate (fun k=>S.carrier (k•x)) ?_ ?_ n
  · rw [zero_nsmul];exact S.zero_mem'
  · intro k ih;rw [succ_nsmul];exact S.add_mem' ih hx
theorem nominalGroupPow {G:Type u} [Group G] (K:Subgroup G) {x:G} (hx:K.carrier x) :
    ∀ n:Nat, K.carrier (x^n) := nominalMonoPow K.toSubmonoid hx
private def nominalPow {G:Type u} [Group G] (H:Subgroup G) (x:Subtype H.carrier) (n:Nat) :
    Subtype H.carrier := ⟨x.val^n,nominalGroupPow H x.property n⟩
theorem nominalCoePow {G:Type u} [Group G] (H:Subgroup G) (x:Subtype H.carrier) (n:Nat) :
    (nominalPow H x n).val=x.val^n := rfl
open Peanlib.CloudGroupPower
private def powersClean {M:Type u} [Monoid M] (a:M) : Submonoid M where
  carrier := fun x=>∃ n:Nat,a^n=x
  one_mem' := ⟨0,pow_zero a⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨m,rfl⟩:=hx
    obtain ⟨n,rfl⟩:=hy
    exact ⟨m+n,addPower a m n⟩
theorem powersMem {M:Type u} [Monoid M] (a:M) : (powersClean a).carrier a := ⟨1,pow_one a⟩
theorem powersIff {M:Type u} [Monoid M] (x a:M) :
    (powersClean a).carrier x ↔ ∃ n:Nat,a^n=x := Iff.rfl
theorem powersLe {M:Type u} [Monoid M] {n:M} {P:Submonoid M} :
    (∀ x:M,(powersClean n).carrier x→P.carrier x)↔P.carrier n := by
  constructor
  · intro h;exact h n (powersMem n)
  · intro h x hx
    obtain ⟨k,rfl⟩:=hx
    exact nominalMonoPow P h k
private def expToPowers {M:Type u} [Monoid M] (a:M) (n:Nat) : Subtype (powersClean a).carrier :=
  ⟨a^n,⟨n,rfl⟩⟩
theorem powersApply {M:Type u} [Monoid M] (a:M) (n:Nat) :
    expToPowers a n=⟨a^n,⟨n,rfl⟩⟩ := rfl
theorem powersInj {M:Type u} [Monoid M] {a:M} :
    Function.Injective (fun n:Nat=>a^n) ↔ Function.Injective (expToPowers a) := by
  constructor
  · intro h x y e;exact h (congrArg Subtype.val e)
  · intro h x y e;exact h (Subtype.ext e)
theorem powersCarrier {M:Type u} [Monoid M] (a:M) :
    (powersClean a).carrier = (fun x=>∃ n:Nat,a^n=x) := rfl
theorem signedPowersMem {G:Type u} [Group G] (a:G) : ∃ k:Int,a^k=a :=
  ⟨(1:Nat), (zNat a 1).trans (pow_one a)⟩
theorem signedOfNatPowersMem {G:Type u} [Group G] (a:G) (n:Nat) :
    ∃ k:Int,a^k=a^n := ⟨n,zNat a n⟩
end Peanlib.CloudSubstructurePow
