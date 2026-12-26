import ChainTransitiveExact
import Mathlib.Logic.Relation
namespace Peanlib.ChainPropagationExact
set_option linter.unusedVariables false
open Peanlib.NatRangeExact Peanlib.ChainSliceExact Peanlib.ChainTransportExact Peanlib.ChainTransitiveExact Peanlib.LastBoundaryExact
theorem forward (c:RangeCert) {α:Type u} (R:α→α→Prop) (p:α→Prop)
    (l:List α) (h:l.IsChain R) (carry:∀ {x y},R x y→p x→p y)
    (ini:∀ hn:l≠[],p (l.head hn)) : ∀ x∈l,p x := by
  induction l with
  | nil=>intro x hx;nomatch hx
  | cons a l ih=>
    have pa:=ini (fun e=>nomatch e)
    intro x hx
    cases hx with
    | head=>exact pa
    | tail _ hx=>
      apply ih (chainTail c R _ h) _ x hx
      intro hn
      cases l with
      | nil=>exact False.elim (hn rfl)
      | cons b r=>exact carry (headRel c R a b r h) pa
theorem backward (c:RangeCert) {α:Type u} (R:α→α→Prop) (p:α→Prop)
    (l:List α) (h:l.IsChain R) (carry:∀ {x y},R x y→p y→p x)
    (fin:∀ hn:l≠[],p (l.getLast hn)) : ∀ x∈l,p x := by
  induction l with
  | nil=>intro x hx;nomatch hx
  | cons a l ih=>
    cases l with
    | nil=>
      intro x hx
      cases hx with | head=>exact fin (fun e=>nomatch e) | tail _ hx=>nomatch hx
    | cons b l=>
      have pb:=ih (chainTail c R _ h) (fun hn=>fin (fun e=>nomatch e))
      intro x hx
      cases hx with
      | head=>exact carry (headRel c R a b l h) (pb b (.head _))
      | tail _ hx=>exact pb x hx
theorem forwardCons (c:RangeCert) {α:Type u} (R:α→α→Prop) (p:α→Prop) (a:α)
    (l:List α) (h:(a::l).IsChain R) (carry:∀ {x y},R x y→p x→p y) (ini:p a) :
    ∀ x∈l,p x := fun x hx=>forward c R p (a::l) h carry (fun _=>ini) x (.tail _ hx)
theorem forwardAppend (c:RangeCert) {α:Type u} (R:α→α→Prop) (p:α→Prop) (a b:α)
    (l:List α) (h:(l++[b]).IsChain R) (he:(l++[b]).head (appendNonempty l [b] (fun e=>nomatch e))=a)
    (carry:∀ {x y},R x y→p x→p y) (ini:p a) : ∀ x∈l++[b],p x :=
  forward c R p (l++[b]) h carry (fun _=>Eq.mp (congrArg p he.symm) ini)
theorem memAppLeft {α:Type u} {x:α} {l:List α} (r:List α) (h:x∈l) : x∈l++r := by
  induction h with | head=>exact .head _ | tail b h ih=>exact .tail b ih
theorem backwardAppend (c:RangeCert) {α:Type u} (R:α→α→Prop) (p:α→Prop) (b:α)
    (l:List α) (h:(l++[b]).IsChain R)
    (carry:∀ {x y},R x y→p y→p x) (final:p b) : ∀ x∈l,p x :=
  fun x hx=>backward c R p (l++[b]) h carry (fun _=>Eq.mp (congrArg p (appendSingleton c l b).symm) final) x (memAppLeft [b] hx)
theorem backwardCons (c:RangeCert) {α:Type u} (R:α→α→Prop) (p:α→Prop) (a b:α)
    (l:List α) (h:(a::l).IsChain R) (he:(a::l).getLast (fun e=>nomatch e)=b)
    (carry:∀ {x y},R x y→p y→p x) (final:p b) : ∀ x∈a::l,p x :=
  backward c R p (a::l) h carry (fun _=>Eq.mp (congrArg p he.symm) final)
theorem attachIff (c:RangeCert) {α:Type u} (p:α→Prop) (l:List α)
    (hl:∀ x∈l,p x) (R:{a//p a}→{a//p a}→Prop) :
      (l.attachWith p hl).IsChain R↔l.IsChain (fun a b=>∃ ha hb,R ⟨a,ha⟩ ⟨b,hb⟩) :=
  pmapIff c R (@Subtype.mk α p) l hl
theorem consHeadRule (c:RangeCert) {α:Type u} (R:α→α→Prop) (a:α) (l:List α)
    (h:l.IsChain R) (H:∀ hn:l≠[],R a (l.head hn)) : (a::l).IsChain R :=
  consQ c R a l h (fun b hb=>by cases l with | nil=>exact False.elim (nomatch hb) | cons x r=>cases hb;exact H (fun e=>nomatch e))
theorem chainRep (c:RangeCert) {α:Type u} (R:α→α→Prop) (a:α) (n:Nat)
    (h:R a a) : (List.replicate n a).IsChain R := by
  induction n with
  | zero=>exact .nil
  | succ n ih=>
    apply consHeadRule c R a (List.replicate n a) ih
    intro hn
    cases n with | zero=>exact False.elim (hn rfl) | succ n=>exact h
theorem eqChainCons (c:RangeCert) {α:Type u} (a:α) (l:List α) :
    (a::l).IsChain (fun a b=>a=b)↔l=List.replicate l.length a := by
  constructor
  · intro h
    exact Peanlib.ReplicateExact.allReplicate a l
      (forwardCons c (fun a b:α=>a=b) (fun x=>x=a) a l h (fun he hx=>he.symm.trans hx) rfl)
  · intro e
    rw [e]
    exact chainRep c (fun a b:α=>a=b) a (l.length+1) rfl
theorem eqChain (c:RangeCert) {α:Type u} (l:List α) :
    l.IsChain (fun a b=>a=b)↔∀ a∈l.head?,l=List.replicate l.length a := by
  cases l with
  | nil=>exact ⟨fun _ a h=>False.elim (nomatch h),fun _=>.nil⟩
  | cons a l=>
    constructor
    · intro h b hb
      cases hb
      exact congrArg (List.cons _) ((eqChainCons c _ l).mp h)
    · intro h
      exact (eqChainCons c a l).mpr (List.cons.inj (h a rfl)).2
theorem lastMember {α:Type u} (l:List α) (hn:l≠[]) : l.getLast hn∈l := by
  induction l with
  | nil=>exact False.elim (hn rfl)
  | cons a l ih=>cases l with | nil=>exact .head _ | cons b l=>exact .tail a (ih (fun e=>nomatch e))
theorem relationClosure (c:RangeCert) {α:Type u} (R:α→α→Prop)
    (l:List α) (h:l.IsChain R) (hn:l≠[]) :
    Relation.ReflTransGen R (l.head hn) (l.getLast hn) :=
  forward c R (Relation.ReflTransGen R (l.head hn)) l h
     (fun hr hq=>.tail hq hr) (fun _=>.refl) _ (lastMember l hn)
theorem reverseRelationClosure (c:RangeCert) {α:Type u} (R:α→α→Prop) (a b:α)
    (l:List α) (h:(a::l).IsChain R) (he:(a::l).getLast (fun e=>nomatch e)=b) :
    Relation.ReflTransGen R a b :=
  backwardCons c R (fun a=>Relation.ReflTransGen R a b) a b l h he
    (fun hr hq=>Relation.ReflTransGen.head hr hq) .refl a (.head _)
theorem chainClosure (c:RangeCert) {α:Type u} (R:α→α→Prop) (a b:α)
    (h:Relation.ReflTransGen R a b) :
    ∃ l:List α,(a::l).IsChain R∧(a::l).getLast (fun e=>nomatch e)=b := by
  induction h with
  | refl=>exact ⟨[],.singleton _,rfl⟩
  | @tail y z h hyz ih=>
    obtain ⟨l,hl,he⟩:=ih
    refine ⟨l++[z],?_,?_⟩
    · apply appendComplete c R (a::l) [z] hl (.singleton _)
      intro x hx w hw
      obtain ⟨hn,ex⟩:=lastQMem (a::l) x hx
      have ex: x=y:=ex.trans he
      have ew:w=z:=by cases hw;rfl
      exact Eq.mp (congrArg (fun t=>R t w) ex.symm) (Eq.mp (congrArg (fun t=>R y t) ew.symm) hyz)
    · exact appendSingleton c (a::l) z
theorem closureNonempty (c:RangeCert) {α:Type u} (R:α→α→Prop) (a b:α)
    (h:Relation.ReflTransGen R a b) :
    ∃ l:List α,∃ hn:l≠[],l.IsChain R∧l.head hn=a∧l.getLast hn=b := by
  obtain ⟨l,hl,he⟩:=chainClosure c R a b h
  exact ⟨a::l,⟨(fun e=>nomatch e),hl,rfl,he⟩⟩

theorem relLastTwo (c:RangeCert) {α:Type u} (R:α→α→Prop) (l:List α)
    (h:l.IsChain R) (hn:l.dropLast≠[]) :
    R (l.dropLast.getLast hn) (l.getLast (fun e=>hn (congrArg List.dropLast e))) := by
  induction l with
  | nil=>exact False.elim (hn rfl)
  | cons a l ih=>
    cases l with
    | nil=>exact False.elim (hn rfl)
    | cons b l=>
      cases l with
      | nil=>exact headRel c R a b [] h
      | cons d l=>exact ih (chainTail c R _ h) (fun e=>nomatch e)

end Peanlib.ChainPropagationExact
#print axioms Peanlib.ChainPropagationExact.forward
#print axioms Peanlib.ChainPropagationExact.backward
#print axioms Peanlib.ChainPropagationExact.forwardCons
#print axioms Peanlib.ChainPropagationExact.forwardAppend
#print axioms Peanlib.ChainPropagationExact.backwardAppend
#print axioms Peanlib.ChainPropagationExact.backwardCons
#print axioms Peanlib.ChainPropagationExact.attachIff
#print axioms Peanlib.ChainPropagationExact.consHeadRule
#print axioms Peanlib.ChainPropagationExact.chainRep
#print axioms Peanlib.ChainPropagationExact.eqChainCons

#print axioms Peanlib.ChainPropagationExact.eqChain
#print axioms Peanlib.ChainPropagationExact.relationClosure
#print axioms Peanlib.ChainPropagationExact.reverseRelationClosure
#print axioms Peanlib.ChainPropagationExact.chainClosure
#print axioms Peanlib.ChainPropagationExact.closureNonempty

#print axioms Peanlib.ChainPropagationExact.relLastTwo
