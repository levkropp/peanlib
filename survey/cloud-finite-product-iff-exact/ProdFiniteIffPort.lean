import FiniteSumPort
import Mathlib.Data.Finite.Prod
namespace Peanlib.CloudProdFiniteIff
open Peanlib.CloudFiniteSum
universe u v
private theorem transport {A:Type u} {B:Type v} (h:Finite A) (e:B≃A) : Finite B := by
  cases h with
  | @intro n f =>
    exact ⟨⟨fun x=>f.toFun (e.toFun x),fun i=>e.invFun (f.invFun i),
      fun x=>(congrArg e.invFun (f.left_inv (e.toFun x))).trans (e.left_inv x),
      fun i=>(congrArg f.toFun (e.right_inv (f.invFun i))).trans (f.right_inv i)⟩⟩
def splitPair {B:Type v} {n:Nat} (p:Fin (n+1)×B) : B⊕(Fin n×B) :=
  finCasesCF (motive:=fun _=>B⊕(Fin n×B)) (.inl p.2) (fun j=>.inr (j,p.2)) p.1
def joinPair {B:Type v} {n:Nat} : B⊕(Fin n×B)→Fin (n+1)×B
  | .inl b => (fzero n,b)
  | .inr p => (p.1.succ,p.2)
theorem pairLeft {B:Type v} {n:Nat} (p:Fin (n+1)×B) : joinPair (splitPair p)=p := by
  cases p with
  | mk i b =>
    exact finCasesCF (motive:=fun i=>joinPair (splitPair (i,b))=(i,b)) rfl (fun _=>rfl) i
theorem pairRight {B:Type v} {n:Nat} (p:B⊕(Fin n×B)) : splitPair (joinPair p)=p := by
  cases p <;> rfl
def finSuccPairEquiv (n:Nat) (B:Type v) : Fin (n+1)×B ≃ B⊕(Fin n×B) :=
  ⟨splitPair,joinPair,pairLeft,pairRight⟩
theorem finiteFinProd (B:Type v) (hb:Finite B) : ∀ n,Finite (Fin n×B)
  | 0 => ⟨⟨fun x=>x.1,fun x=>Fin.elim0 x,fun x=>Fin.elim0 x.1,fun x=>Fin.elim0 x⟩⟩
  | n+1 => transport (@finiteSum B (Fin n×B) hb (finiteFinProd B hb n)) (finSuccPairEquiv n B)
theorem finiteForward {A:Type u} {B:Type v} (ha:Finite A) (hb:Finite B) : Finite (A×B) := by
  cases ha with
  | @intro m e =>
    exact transport (finiteFinProd B hb m) ⟨fun p=>(e.toFun p.1,p.2),fun p=>(e.invFun p.1,p.2),
      fun x=>Prod.ext (e.left_inv x.1) rfl,fun x=>Prod.ext (e.right_inv x.1) rfl⟩
theorem exact {A:Type u} {B:Type v} [na:Nonempty A] [nb:Nonempty B] : Finite (A×B) ↔ Finite A ∧ Finite B :=
  ⟨fun h=>⟨@finiteProdLeft A B h nb,@finiteProdRight B A h na⟩,
    fun h=>finiteForward h.1 h.2⟩
#print axioms exact
end Peanlib.CloudProdFiniteIff
