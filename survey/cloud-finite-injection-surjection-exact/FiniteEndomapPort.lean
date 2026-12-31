import GroupedPort
import Mathlib.Data.Fintype.Card
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.DedekindFinite
import Mathlib.GroupTheory.FixedPointFree
namespace Peanlib.CloudFiniteEndomap
open Peanlib.FinTable Function
universe u v
set_option maxHeartbeats 0

private def consFin {A:Type u} {n:Nat} (x:A) (g:Fin n→A) : Fin n.succ→A
  | ⟨0,_⟩=>x
  | ⟨k+1,h⟩=>g ⟨k,Nat.lt_of_succ_lt_succ h⟩
private theorem finiteChoice {A:Type u} (n:Nat) (p:Fin n→A→Prop) (h:∀ i,∃ x,p i x) :
    ∃ g:Fin n→A,∀ i,p i (g i) := by
  induction n with
  | zero => exact ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨x,hx⟩:=h ⟨0,Nat.succ_pos n⟩
    obtain ⟨g,hg⟩:=ih (fun i=>p i.succ) (fun i=>h i.succ)
    refine ⟨consFin x g,?_⟩
    intro i
    cases i with
    | mk v hv=>
      cases v with
      | zero=>exact hx
      | succ v=>exact hg ⟨v,Nat.lt_of_succ_lt_succ hv⟩

private theorem finExOrNot (n:Nat) (p:Fin n→Prop) (d:∀ i,p i∨¬p i) : (∃ i,p i)∨¬(∃ i,p i) := by
  induction n with
  | zero => exact .inr (fun ⟨i,_⟩=>Fin.elim0 i)
  | succ n ih =>
    obtain h0|h0:=d ⟨0,Nat.succ_pos n⟩
    · exact .inl ⟨⟨0,Nat.succ_pos n⟩,h0⟩
    · obtain h|h:=ih (fun i=>p i.succ) (fun i=>d i.succ)
      · obtain ⟨i,hi⟩:=h;exact .inl ⟨i.succ,hi⟩
      · refine .inr ?_
        intro ⟨i,hi⟩
        cases i with
        | mk v hv=>
          cases v with
          | zero=>exact h0 hi
          | succ v=>exact h ⟨⟨v,Nat.lt_of_succ_lt_succ hv⟩,hi⟩

private theorem surjFin {n:Nat} {f:Fin n→Fin n} (h:Injective f) : Surjective f := by
  intro y
  have d : ∀ i,f i=y∨¬f i=y := fun i=>match (inferInstance:Decidable (f i=y)) with
    | isTrue h=>Or.inl h | isFalse h=>Or.inr h
  obtain e|e:=finExOrNot n (fun i=>f i=y) d
  · exact e
  · exact False.elim (Nat.lt_irrefl n (ltOfInjectiveMissing Replay.exportedNegative f h y e))

private theorem injFin {n:Nat} {f:Fin n→Fin n} (h:Surjective f) : Injective f := by
  obtain ⟨g,hg⟩:=finiteChoice n (fun i j:Fin n=>f j=i) h
  have gi : Injective g := fun {a b} e=>(hg a).symm.trans ((congrArg f e).trans (hg b))
  have gs:=surjFin gi
  intro a b e
  obtain ⟨i,hi⟩:=gs a
  obtain ⟨j,hj⟩:=gs b
  have q : i=j := (hg i).symm.trans ((congrArg f hi).trans (e.trans ((congrArg f hj).symm.trans (hg j))))
  exact hi.symm.trans ((congrArg g q).trans hj)

theorem finiteSurjOfInj {A:Type u} [h:Finite A] {f:A→A} (hi:Injective f) : Surjective f := by
  obtain ⟨e⟩:=h
  let g:=fun i=>e.toFun (f (e.invFun i))
  have gi : Injective g := by
    intro i j q
    have k : f (e.invFun i)=f (e.invFun j) := (e.left_inv _).symm.trans ((congrArg e.invFun q).trans (e.left_inv _))
    exact (e.right_inv i).symm.trans ((congrArg e.toFun (hi k)).trans (e.right_inv j))
  intro a
  obtain ⟨i,he⟩:=surjFin gi (e.toFun a)
  exact ⟨e.invFun i,(e.left_inv _).symm.trans ((congrArg e.invFun he).trans (e.left_inv a))⟩

private theorem finiteInjOfSurj {A:Type u} [h:Finite A] {f:A→A} (hs:Surjective f) : Injective f := by
  obtain ⟨e⟩:=h
  let g:=fun i=>e.toFun (f (e.invFun i))
  have gs : Surjective g := by
    intro i
    obtain ⟨a,ha⟩:=hs (e.invFun i)
    refine ⟨e.toFun a,?_⟩
    change e.toFun (f (e.invFun (e.toFun a)))=i
    rw [e.left_inv,ha,e.right_inv]
  have gi:=injFin gs
  intro a b he
  have q : g (e.toFun a)=g (e.toFun b) := by
    change e.toFun (f (e.invFun (e.toFun a)))=e.toFun (f (e.invFun (e.toFun b)))
    rw [e.left_inv,e.left_inv,he]
  exact (e.left_inv a).symm.trans ((congrArg e.invFun (gi q)).trans (e.left_inv b))

theorem finiteInjIffSurj {A:Type u} [Finite A] {f:A→A} : Injective f↔Surjective f :=
  ⟨finiteSurjOfInj,finiteInjOfSurj⟩
theorem finiteInjIffBij {A:Type u} [Finite A] {f:A→A} : Injective f↔Bijective f :=
  ⟨fun h=>⟨h,finiteSurjOfInj h⟩,And.left⟩
theorem finiteSurjIffBij {A:Type u} [Finite A] {f:A→A} : Surjective f↔Bijective f :=
  ⟨fun h=>⟨finiteInjOfSurj h,h⟩,And.right⟩
theorem finiteEquivInjIffSurj {A:Type u} {B:Type v} [Finite A] {f:A→B} (e:A≃B) : Injective f↔Surjective f := by
  let g:=fun a:A=>e.invFun (f a)
  constructor
  · intro hi
    have gi : Injective g := by
      intro a b q
      exact hi ((e.right_inv _).symm.trans ((congrArg e.toFun q).trans (e.right_inv _)))
    intro b
    obtain ⟨a,ha⟩:=finiteSurjOfInj gi (e.invFun b)
    exact ⟨a,(e.right_inv _).symm.trans ((congrArg e.toFun ha).trans (e.right_inv b))⟩
  · intro hs
    have gs : Surjective g := by
      intro a;obtain ⟨b,hb⟩:=hs (e.toFun a)
      exact ⟨b,(congrArg e.invFun hb).trans (e.left_inv a)⟩
    intro a b q
    exact finiteInjOfSurj gs (congrArg e.invFun q)

private theorem finCollision {m n:Nat} (f:Fin m→Fin n) (h:n<m) : ∃ i j, i≠j ∧ f i=f j := by
  let p := fun i:Fin m=>∃ j:Fin m,i≠j ∧ f i=f j
  have d : ∀ i,p i∨¬p i := by
    intro i
    exact finExOrNot m (fun j=>i≠j∧f i=f j) (fun j=>match (inferInstance:Decidable (i≠j∧f i=f j)) with
      | isTrue h=>Or.inl h | isFalse h=>Or.inr h)
  obtain hh|hh:=finExOrNot m p d
  · exact hh
  · have hf : Injective f := by
      intro i j he
      exact Decidable.byContradiction (fun no=>hh ⟨i,j,no,he⟩)
    exact False.elim (Nat.not_le_of_gt h (leOfInjective Replay.exportedNegative f hf))
private theorem seqCollision {A:Type u} (e:A≃Fin n) (f:Nat→A) : ∃ i j:Nat, i<j∧f i=f j := by
  obtain ⟨i,j,hne,he⟩:=finCollision (fun i:Fin n.succ=>e.toFun (f i.val)) (Nat.lt_succ_self n)
  have q : f i.val=f j.val := (e.left_inv _).symm.trans ((congrArg e.invFun he).trans (e.left_inv _))
  have neq : i.val≠j.val := fun h=>hne (Fin.ext h)
  obtain h|h:=Nat.lt_or_gt_of_ne neq
  · exact ⟨i.val,j.val,h,q⟩
  · exact ⟨j.val,i.val,h,q.symm⟩
private theorem iterAdd {A:Type u} (f:A→A) (i d:Nat) (x:A) :
    f^[Nat.add i d] x = f^[i] (f^[d] x) := by
  induction d generalizing x with
  | zero=>rfl
  | succ d ih=>
    change f^[Nat.add i d] (f x)=f^[i] (f^[d] (f x))
    exact ih (f x)
private theorem iterInj {A:Type u} {f:A→A} (h:Injective f) (n:Nat) : Injective f^[n] := by
  induction n with
  | zero=>exact fun _ _ q=>q
  | succ n ih=>exact fun {x y} q=>h (ih q)
theorem finitePeriodic {A:Type u} {f:A→A} [h:Finite A] (hf:Injective f) (x:A) : x∈periodicPts f := by
  obtain ⟨e⟩:=h
  obtain ⟨i,j,hij,he⟩:=seqCollision e (fun k=>f^[k] x)
  obtain ⟨d,hd⟩:=Nat.le.dest hij
  have hgap : Nat.add i d.succ=j := (Nat.add_succ i d).trans ((Nat.succ_add i d).symm.trans hd)
  have hg : f^[i] (f^[d.succ] x)=f^[i] x := (iterAdd f i d.succ x).symm.trans ((congrArg (fun n=>f^[n] x) hgap).trans he.symm)
  exact ⟨d.succ,Nat.succ_pos d,iterInj hf i hg⟩


section Dedekind
theorem finiteDedekind (M:Type u) [Monoid M] [Finite M] : IsDedekindFiniteMonoid M := by
  constructor
  intro a b hab
  have hi:Injective (fun x:M=>b*x) := by
    intro x y h
    have q:=congrArg (fun z:M=>a*z) h
    rw [←mul_assoc,hab,one_mul,←mul_assoc,hab,one_mul] at q
    exact q
  obtain ⟨c,hc⟩:=finiteSurjOfInj hi 1
  change b*c=1 at hc
  have e : c=a := by
    calc
      c = (a*b)*c := by rw [hab,one_mul]
      _ = a*(b*c) := mul_assoc _ _ _
      _ = a := by rw [hc,mul_one]
  exact e ▸ hc
end Dedekind
section FixedPoint
variable {F:Type u} {G:Type v} [g:Group G] [FunLike F G G] [MonoidHomClass F G G] {f:F}
local instance (priority:=4000) cleanD : DivInvMonoid G := g.toDivInvMonoid
local instance (priority:=4000) cleanM : Monoid G := cleanD.toMonoid
local instance (priority:=4000) cleanMul : Mul G := cleanM.toMulOneClass.toMul
local instance (priority:=4000) cleanOne : One G := cleanM.toMulOneClass.toOne
local instance (priority:=4000) cleanInv : Inv G := cleanD.toInv
local instance (priority:=4000) cleanDiv : Div G := cleanD.toDiv
def commCF (f:F) (x:G) : G := x/f x
def fixedCF (f:F) : Prop := ∀ x:G,f x=x→x=1
private theorem mapInvCF (x:G) : f x⁻¹=(f x)⁻¹ := by
  have e:=congrArg (fun z:G=>f z) (g.inv_mul_cancel x)
  rw [map_mul,map_one] at e
  have q:=congrArg (fun z:G=>z*(f x)⁻¹) e
  rw [mul_assoc,mul_inv_cancel,mul_one,one_mul] at q
  exact q
private theorem mapDivCF (x y:G) : f (x/y)=f x/f y := by
  rw [cleanD.div_eq_mul_inv,cleanD.div_eq_mul_inv,map_mul,mapInvCF]
private theorem invDivCF (x y:G) : (x/y)⁻¹=y/x := by
  rw [cleanD.div_eq_mul_inv,cleanD.div_eq_mul_inv,mul_inv_rev,inv_inv]
private theorem commInj (hf:fixedCF f) : Injective (commCF f) := by
  intro x y h
  have q:=congrArg (fun z:G=>(x⁻¹*z)*f y) h
  have L : (x⁻¹*commCF f x)*f y=(f x)⁻¹*f y := by
    rw [commCF,cleanD.div_eq_mul_inv,←mul_assoc,g.inv_mul_cancel,one_mul]
  have R : (x⁻¹*commCF f y)*f y=x⁻¹*y := by
    rw [commCF,cleanD.div_eq_mul_inv,←mul_assoc,mul_assoc (x⁻¹*y),g.inv_mul_cancel,mul_one]
  have e : (f x)⁻¹*f y=x⁻¹*y := L.symm.trans (q.trans R)
  have fixed : f (x⁻¹*y)=x⁻¹*y := by
    rw [map_mul,mapInvCF];exact e
  have k:=hf _ fixed
  have j:=congrArg (fun z:G=>x*z) k
  rw [←mul_assoc,mul_inv_cancel,one_mul,mul_one] at j
  exact j.symm
variable [Finite G]
theorem commSurj (hf:fixedCF f) : Surjective (commCF f) := finiteSurjOfInj (commInj hf)
private theorem involutiveInv (hf:fixedCF f) (h2:Involutive f) (x:G) : f x=x⁻¹ := by
  obtain ⟨y,hy⟩:=commSurj hf x
  have e : f (commCF f y)=(commCF f y)⁻¹ := by
    unfold commCF
    rw [mapDivCF,h2 y,invDivCF]
  rw [hy] at e
  exact e
theorem commuteInvolutive (hf:fixedCF f) (h2:Involutive f) (x y:G) : Commute x y := by
  have e:=map_mul f x y
  rw [involutiveInv hf h2 (x*y),involutiveInv hf h2 x,involutiveInv hf h2 y,mul_inv_rev] at e
  have q:=congrArg Inv.inv e
  rw [mul_inv_rev,mul_inv_rev,inv_inv,inv_inv] at q
  exact q

omit [Finite G] in
private theorem iterDivCF (x y:G) (k:Nat) : (⇑f)^[k] (x/y) = ((⇑f)^[k] x)/((⇑f)^[k] y) := by
  induction k generalizing x y with
  | zero=>rfl
  | succ k ih=>
    change (⇑f)^[k] (f (x/y))=((⇑f)^[k] (f x))/((⇑f)^[k] (f y))
    rw [mapDivCF,ih]
omit [Finite G] in
private theorem divChain (a b c:G) : (a/b)*(b/c)=a/c := by
  rw [cleanD.div_eq_mul_inv a b,cleanD.div_eq_mul_inv b c,cleanD.div_eq_mul_inv a c]
  rw [mul_assoc a b⁻¹ (b*c⁻¹),←mul_assoc b⁻¹ b c⁻¹,g.inv_mul_cancel,one_mul]
omit [Finite G] in
private theorem divSelfCF (a:G) : a/a=1 := by rw [cleanD.div_eq_mul_inv,mul_inv_cancel]
omit [Finite G] in
private theorem prodAppend (l r:List G) : (l++r).prod=l.prod*r.prod := by
  induction l with
  | nil=>change r.prod=1*r.prod;rw [one_mul]
  | cons a l ih=>change a*(l++r).prod=(a*l.prod)*r.prod
                 rw [ih,mul_assoc]

private theorem rangeLoopAppend (n:Nat) (a b:List Nat) : List.range.loop n (a++b)=List.range.loop n a++b := by
  induction n generalizing a with
  | zero=>rfl
  | succ k ih=>exact ih (k::a)
private theorem rangeSuccCF (n:Nat) : List.range n.succ=List.range n++[n] :=
  rangeLoopAppend n [] [n]
private theorem mapAppendCF {A:Type u} {B:Type v} (f:A→B) (l r:List A) : (l++r).map f=l.map f++r.map f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons (f a)) ih

omit [Finite G] in
private theorem telescope (x:G) (n:Nat) : ((List.range n).map (fun k=>(⇑f)^[k] (commCF f x))).prod = x/((⇑f)^[n] x) := by
  induction n with
  | zero=>change 1=x/x;exact (divSelfCF x).symm
  | succ k ih=>
    rw [rangeSuccCF,mapAppendCF,prodAppend,ih]
    change (x/((⇑f)^[k] x))*(((⇑f)^[k] (x/f x))*1) = x/((⇑f)^[k] (f x))
    rw [mul_one,iterDivCF,divChain]
theorem finiteFixedProduct (hf:fixedCF f) {n:Nat} (hn:(⇑f)^[n]=id) (x:G) :
    ((List.range n).map (fun k=>(⇑f)^[k] x)).prod=1 := by
  obtain ⟨y,hy⟩:=commSurj hf x
  rw [←hy,telescope]
  have e:=congrFun hn y
  change (⇑f)^[n] y=y at e
  rw [e,divSelfCF]

end FixedPoint

end Peanlib.CloudFiniteEndomap
#print axioms Peanlib.CloudFiniteEndomap.finiteSurjOfInj
#print axioms Peanlib.CloudFiniteEndomap.finiteInjIffSurj
#print axioms Peanlib.CloudFiniteEndomap.finiteInjIffBij
#print axioms Peanlib.CloudFiniteEndomap.finiteSurjIffBij
#print axioms Peanlib.CloudFiniteEndomap.finiteEquivInjIffSurj

#print axioms Peanlib.CloudFiniteEndomap.finitePeriodic

#print axioms Peanlib.CloudFiniteEndomap.finiteDedekind
#print axioms Peanlib.CloudFiniteEndomap.commSurj
#print axioms Peanlib.CloudFiniteEndomap.commuteInvolutive
#print axioms Peanlib.CloudFiniteEndomap.finiteFixedProduct
