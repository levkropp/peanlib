import GroupedPort
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finite.Prod
namespace Peanlib.CloudFiniteSum
open Peanlib.ScopeListSum
universe u v
def sumMap {A:Type u} {B:Type v} {m n:Nat} (e:A≃Fin m) (f:B≃Fin n) : A⊕B→Fin m⊕Fin n
  | .inl a => .inl (e.toFun a)
  | .inr b => .inr (f.toFun b)
def sumInv {A:Type u} {B:Type v} {m n:Nat} (e:A≃Fin m) (f:B≃Fin n) : Fin m⊕Fin n→A⊕B
  | .inl a => .inl (e.invFun a)
  | .inr b => .inr (f.invFun b)
theorem sumLeft {A:Type u} {B:Type v} {m n:Nat} (e:A≃Fin m) (f:B≃Fin n) (x:A⊕B) : sumInv e f (sumMap e f x)=x := by
  cases x with
  | inl a => exact congrArg Sum.inl (e.left_inv a)
  | inr b => exact congrArg Sum.inr (f.left_inv b)
theorem sumRight {A:Type u} {B:Type v} {m n:Nat} (e:A≃Fin m) (f:B≃Fin n) (x:Fin m⊕Fin n) : sumMap e f (sumInv e f x)=x := by
  cases x with
  | inl a => exact congrArg Sum.inl (e.right_inv a)
  | inr b => exact congrArg Sum.inr (f.right_inv b)
def sumEquiv {A:Type u} {B:Type v} {m n:Nat} (e:A≃Fin m) (f:B≃Fin n) : A⊕B≃Fin (m+n) :=
  let r := finSumEquivCF Replay.exportedNegative m n
  ⟨fun p=>r.toFun (sumMap e f p),fun i=>sumInv e f (r.invFun i),
    fun x=>(congrArg (sumInv e f) (r.left_inv (sumMap e f x))).trans (sumLeft e f x),
    fun x=>(congrArg r.toFun (sumRight e f (r.invFun x))).trans (r.right_inv x)⟩
theorem finiteSum {A:Type u} {B:Type v} [a:Finite A] [b:Finite B] : Finite (A⊕B) := by
  cases a with
  | @intro m e =>
    cases b with
    | @intro n f => exact ⟨sumEquiv e f⟩
def psumMap {A:Sort u} {B:Sort v} {m n:Nat} (e:A≃Fin m) (f:B≃Fin n) : PSum A B→Fin m⊕Fin n
  | .inl a => .inl (e.toFun a)
  | .inr b => .inr (f.toFun b)
def psumInv {A:Sort u} {B:Sort v} {m n:Nat} (e:A≃Fin m) (f:B≃Fin n) : Fin m⊕Fin n→PSum A B
  | .inl a => .inl (e.invFun a)
  | .inr b => .inr (f.invFun b)
theorem psumLeft {A:Sort u} {B:Sort v} {m n:Nat} (e:A≃Fin m) (f:B≃Fin n) (x:PSum A B) : psumInv e f (psumMap e f x)=x := by
  cases x with
  | inl a => exact congrArg PSum.inl (e.left_inv a)
  | inr b => exact congrArg PSum.inr (f.left_inv b)
theorem psumRight {A:Sort u} {B:Sort v} {m n:Nat} (e:A≃Fin m) (f:B≃Fin n) (x:Fin m⊕Fin n) : psumMap e f (psumInv e f x)=x := by
  cases x with
  | inl a => exact congrArg Sum.inl (e.right_inv a)
  | inr b => exact congrArg Sum.inr (f.right_inv b)
def psumEquiv {A:Sort u} {B:Sort v} {m n:Nat} (e:A≃Fin m) (f:B≃Fin n) : PSum A B≃Fin (m+n) :=
  let r := finSumEquivCF Replay.exportedNegative m n
  ⟨fun p=>r.toFun (psumMap e f p),fun i=>psumInv e f (r.invFun i),
    fun x=>(congrArg (psumInv e f) (r.left_inv (psumMap e f x))).trans (psumLeft e f x),
    fun x=>(congrArg r.toFun (psumRight e f (r.invFun x))).trans (r.right_inv x)⟩
theorem finitePSum {A:Sort u} {B:Sort v} [a:Finite A] [b:Finite B] : Finite (PSum A B) := by
  cases a with
  | @intro m e =>
    cases b with
    | @intro n f => exact ⟨psumEquiv e f⟩
private theorem finiteTransport {A:Sort u} {B:Sort v} (h:Finite A) (e:B≃A) : Finite B := by
  cases h with
  | @intro n f =>
    exact ⟨⟨fun x=>f.toFun (e.toFun x),fun i=>e.invFun (f.invFun i),
      fun x=>(congrArg e.invFun (f.left_inv (e.toFun x))).trans (e.left_inv x),
      fun i=>(congrArg f.toFun (e.right_inv (f.invFun i))).trans (f.right_inv i)⟩⟩
private theorem unitFinite : Finite Unit :=
  ⟨⟨fun _=>(⟨0,Nat.zero_lt_succ 0⟩ : Fin 1),fun _=>(),
    fun x=>by cases x;rfl,fun x=>Fin.eq_of_val_eq (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ x.isLt)).symm⟩⟩
def fzero (n:Nat) : Fin (n+1) := ⟨0,Nat.zero_lt_succ n⟩
def finCasesCF {n:Nat} {motive:Fin (n+1)→Sort u} (z:motive (fzero n)) (s:∀ i:Fin n,motive i.succ) (i:Fin (n+1)) : motive i :=
  Fin.rec (motive:=motive) (fun k h =>
    Nat.rec (motive:=fun k=>∀ h:k<n+1,motive ⟨k,h⟩) (fun _=>z)
      (fun j _ hj=>s ⟨j,Nat.lt_of_succ_lt_succ hj⟩) k h) i
abbrev Tail {n:Nat} (p:Fin (n+1)→Prop) := {i:Fin n // p i.succ}
def splitYes {n:Nat} (p:Fin (n+1)→Prop) (h:p (fzero n)) : {i // p i}≃Unit⊕Tail p where
  toFun x := finCasesCF (motive:=fun i => p i → Unit⊕Tail p) (fun _=>.inl ()) (fun i hi=>.inr ⟨i,hi⟩) x.val x.property
  invFun
    | .inl _ => ⟨fzero n,h⟩
    | .inr x => ⟨x.val.succ,x.property⟩
  left_inv := by
    intro x
    obtain ⟨i,hx⟩:=x
    revert hx
    refine finCasesCF (motive:=fun i=>∀ hx:p i, ((fun y:Unit⊕Tail p=>match y with | .inl _=>⟨fzero n,h⟩ | .inr z=>⟨z.val.succ,z.property⟩) (finCasesCF (motive:=fun i => p i → Unit⊕Tail p) (fun _=>.inl ()) (fun j hj=>.inr ⟨j,hj⟩) i hx):{i//p i})=⟨i,hx⟩) ?_ ?_ i
    · intro hx;rfl
    · intro j hj;rfl
  right_inv := by
    intro x;cases x with
    | inl u=>cases u;rfl
    | inr x=>rfl
def splitNo {n:Nat} (p:Fin (n+1)→Prop) (h:¬p (fzero n)) : {i // p i}≃Tail p where
  toFun x := finCasesCF (motive:=fun i=>p i→Tail p) (fun hx=>False.elim (h hx)) (fun i hi=>⟨i,hi⟩) x.val x.property
  invFun x := ⟨x.val.succ,x.property⟩
  left_inv := by
    intro x
    obtain ⟨i,hx⟩:=x
    revert hx
    refine finCasesCF (motive:=fun i=>∀ hx:p i, ((fun y:Tail p=>⟨y.val.succ,y.property⟩) (finCasesCF (motive:=fun i=>p i→Tail p) (fun h0=>False.elim (h h0)) (fun j hj=>⟨j,hj⟩) i hx):{i//p i})=⟨i,hx⟩) ?_ ?_ i
    · intro hx;exact False.elim (h hx)
    · intro j hj;rfl
  right_inv := by intro x;rfl
theorem finiteSlice : ∀ n (p:Fin n→Prop), (∀ i,Decidable (p i)) → Finite {i // p i}
  | 0,p,_=>⟨⟨fun x=>x.val,fun x=>Fin.elim0 x,fun x=>Fin.elim0 x.val,fun x=>Fin.elim0 x⟩⟩
  | n+1,p,d=>by
    have ht := finiteSlice n (fun i=>p i.succ) (fun i=>d i.succ)
    cases d (fzero n) with
    | isTrue h=>exact finiteTransport (@finiteSum Unit (Tail p) unitFinite ht) (splitYes p h)
    | isFalse h=>exact finiteTransport ht (splitNo p h)
def leftTag {A:Sort u} {B:Sort v} : PSum A B→Prop
  | .inl _=>True
  | .inr _=>False
def rightTag {A:Sort u} {B:Sort v} : PSum A B→Prop
  | .inl _=>False
  | .inr _=>True
def leftDec {A:Sort u} {B:Sort v} : (p:PSum A B)→Decidable (leftTag p)
  | .inl _=>isTrue True.intro
  | .inr _=>isFalse (fun h=>h)
def rightDec {A:Sort u} {B:Sort v} : (p:PSum A B)→Decidable (rightTag p)
  | .inl _=>isFalse (fun h=>h)
  | .inr _=>isTrue True.intro
def leftGet {A:Sort u} {B:Sort v} : (p:PSum A B)→leftTag p→A
  | .inl a,_=>a
  | .inr _,h=>False.elim h
def rightGet {A:Sort u} {B:Sort v} : (p:PSum A B) → rightTag p → B
  | .inl _,h=>False.elim h
  | .inr b,_=>b
theorem leftRead {A:Sort u} {B:Sort v} (p:PSum A B) (h:leftTag p) : PSum.inl (leftGet p h)=p := by
  cases p with
  | inl a=>rfl
  | inr b=>exact False.elim h
theorem rightRead {A:Sort u} {B:Sort v} (p:PSum A B) (h:rightTag p) : PSum.inr (rightGet p h)=p := by
  cases p with
  | inl a=>exact False.elim h
  | inr b=>rfl
theorem finitePSumLeft {A:Sort u} {B:Sort v} [h:Finite (PSum A B)] : Finite A := by
  cases h with
  | @intro n e =>
    let p : Fin n→Prop := fun i=>leftTag (e.invFun i)
    have hs:=finiteSlice n p (fun i=>leftDec (e.invFun i))
    let enc : A→{i // p i} := fun a=>⟨e.toFun (.inl a), (congrArg leftTag (e.left_inv (.inl a))).mpr True.intro⟩
    let dec : {i // p i}→A := fun i=>leftGet (e.invFun i.val) i.property
    have hL : ∀ a, dec (enc a)=a := by
      intro a
      have he : (⟨e.invFun (enc a).val,(enc a).property⟩ : {x:PSum A B // leftTag x})=⟨.inl a,True.intro⟩ :=
        Subtype.ext (e.left_inv (.inl a))
      exact congrArg (fun x=>leftGet x.val x.property) he
    have hR : ∀ i,enc (dec i)=i := by
      intro i
      exact Subtype.ext ((congrArg e.toFun (leftRead (e.invFun i.val) i.property)).trans (e.right_inv i.val))
    exact finiteTransport hs ⟨enc,dec,hL,hR⟩
theorem finitePSumRight {A:Sort u} {B:Sort v} [h:Finite (PSum A B)] : Finite B := by
  cases h with
  | @intro n e =>
    let p : Fin n→Prop := fun i=>rightTag (e.invFun i)
    have hs:=finiteSlice n p (fun i=>rightDec (e.invFun i))
    let enc : B→{i // p i} := fun b=>⟨e.toFun (.inr b), (congrArg rightTag (e.left_inv (.inr b))).mpr True.intro⟩
    let dec : {i // p i}→B := fun i=>rightGet (e.invFun i.val) i.property
    have hL : ∀ b, dec (enc b)=b := by
      intro b
      have he : (⟨e.invFun (enc b).val,(enc b).property⟩ : {x:PSum A B // rightTag x})=⟨.inr b,True.intro⟩ :=
        Subtype.ext (e.left_inv (.inr b))
      exact congrArg (fun x=>rightGet x.val x.property) he
    have hR : ∀ i,enc (dec i)=i := by
      intro i
      exact Subtype.ext ((congrArg e.toFun (rightRead (e.invFun i.val) i.property)).trans (e.right_inv i.val))
    exact finiteTransport hs ⟨enc,dec,hL,hR⟩
def toSum {A:Type u} {B:Type v} : PSum A B→Sum A B
  | .inl a=>.inl a
  | .inr b=>.inr b
def toPSum {A:Type u} {B:Type v} : Sum A B→PSum A B
  | .inl a=>.inl a
  | .inr b=>.inr b
def sumPEquiv (A:Type u) (B:Type v) : PSum A B≃Sum A B :=
  ⟨toSum,toPSum,fun x=>by cases x <;> rfl,fun x=>by cases x <;> rfl⟩
theorem finiteSumLeft {A:Type u} (B:Type v) [h:Finite (A⊕B)] : Finite A :=
  @finitePSumLeft A B (finiteTransport h (sumPEquiv A B))
theorem finiteSumRight {B:Type u} (A:Type v) [h:Finite (A⊕B)] : Finite B :=
  @finitePSumRight A B (finiteTransport h (sumPEquiv A B))
theorem finiteProdLeft {A:Type u} (B:Type v) [h:Finite (A×B)] [nb:Nonempty B] : Finite A := by
  obtain ⟨b⟩:=nb
  cases h with
  | @intro n e =>
    let p : Fin n→Prop := fun i=>e.toFun ((e.invFun i).1,b)=i
    let d : ∀ i,Decidable (p i) := fun i=>inferInstanceAs (Decidable (e.toFun ((e.invFun i).1,b)=i))
    have hs:=finiteSlice n p d
    let enc : A→{i//p i} := fun a=>⟨e.toFun (a,b),
      congrArg (fun x:A×B=>e.toFun (x.1,b)) (e.left_inv (a,b))⟩
    let dec : {i//p i}→A := fun i=>(e.invFun i.val).1
    exact finiteTransport hs ⟨enc,dec,fun a=>congrArg Prod.fst (e.left_inv (a,b)),fun i=>Subtype.ext i.property⟩
theorem finiteProdRight {B:Type u} (A:Type v) [h:Finite (A×B)] [na:Nonempty A] : Finite B := by
  obtain ⟨a⟩:=na
  cases h with
  | @intro n e =>
    let p : Fin n→Prop := fun i=>e.toFun (a,(e.invFun i).2)=i
    let d : ∀ i,Decidable (p i) := fun i=>inferInstanceAs (Decidable (e.toFun (a,(e.invFun i).2)=i))
    have hs:=finiteSlice n p d
    let enc : B→{i//p i} := fun b=>⟨e.toFun (a,b),
      congrArg (fun x:A×B=>e.toFun (a,x.2)) (e.left_inv (a,b))⟩
    let dec : {i//p i}→B := fun i=>(e.invFun i.val).2
    exact finiteTransport hs ⟨enc,dec,fun b=>congrArg Prod.snd (e.left_inv (a,b)),fun i=>Subtype.ext i.property⟩
def subtypePair {A:Type u} {B:Type v} (s:Set A) (t:Set B) : s × t ≃ (s ×ˢ t : Set (A×B)) :=
  ⟨fun x=>⟨(x.1.val,x.2.val),⟨x.1.property,x.2.property⟩⟩,
    fun x=>(⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩),
    fun x=>by cases x;rfl,fun x=>by cases x;rfl⟩
theorem setProdLeft {A:Type u} {B:Type v} {s:Set A} {t:Set B} (h:(s ×ˢ t).Finite) (ht:t.Nonempty) : s.Finite := by
  obtain ⟨b,hb⟩:=ht
  exact @finiteProdLeft s t (finiteTransport h (subtypePair s t)) ⟨⟨b,hb⟩⟩
theorem setProdRight {A:Type u} {B:Type v} {s:Set A} {t:Set B} (h:(s ×ˢ t).Finite) (hs:s.Nonempty) : t.Finite := by
  obtain ⟨a,ha⟩:=hs
  exact @finiteProdRight t s (finiteTransport h (subtypePair s t)) ⟨⟨a,ha⟩⟩
theorem setInfiniteProdLeft {A:Type u} {B:Type v} {s:Set A} {t:Set B} (hs:s.Infinite) (ht:t.Nonempty) : (s ×ˢ t).Infinite :=
  fun h=>hs (setProdLeft h ht)
theorem setInfiniteProdRight {A:Type u} {B:Type v} {s:Set A} {t:Set B} (ht:t.Infinite) (hs:s.Nonempty) : (s ×ˢ t).Infinite :=
  fun h=>ht (setProdRight h hs)
end Peanlib.CloudFiniteSum
#print axioms Peanlib.CloudFiniteSum.finiteSum
#print axioms Peanlib.CloudFiniteSum.finitePSum

#print axioms Peanlib.CloudFiniteSum.finiteSlice

#print axioms Peanlib.CloudFiniteSum.finitePSumLeft
#print axioms Peanlib.CloudFiniteSum.finitePSumRight
#print axioms Peanlib.CloudFiniteSum.finiteSumLeft
#print axioms Peanlib.CloudFiniteSum.finiteSumRight

#print axioms Peanlib.CloudFiniteSum.finiteProdLeft
#print axioms Peanlib.CloudFiniteSum.finiteProdRight
#print axioms Peanlib.CloudFiniteSum.setProdLeft
#print axioms Peanlib.CloudFiniteSum.setProdRight
#print axioms Peanlib.CloudFiniteSum.setInfiniteProdLeft
#print axioms Peanlib.CloudFiniteSum.setInfiniteProdRight
