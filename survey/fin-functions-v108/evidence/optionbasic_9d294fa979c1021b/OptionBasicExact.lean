import FinTableBase
import Mathlib.Data.Option.Basic
namespace Peanlib.OptionBasicExact
open Peanlib.FinTableBase Option Function
set_option linter.unusedVariables false
set_option linter.deprecated false
abbrev ChoiceGraph (a b z:Nat):=NPair (a=0 → z=b) (a=1 → z=1)
abbrev BitLaw:=∀ a:Nat,NLt a 2 → (¬a=0) → a=1
abbrev DistinctLaw:=¬(0:Nat)=1
abbrev LeftLaw:=∀ a b z:Nat,NLt a 2 → ChoiceGraph a b z → z=0 → a=0
abbrev RightLaw:=∀ a b z:Nat,NLt a 2 → ChoiceGraph a b z → z=0 → b=0
abbrev ZeroLaw:=∀ a b z:Nat,ChoiceGraph a b z → a=0 → b=0 → z=0
abbrev Cert:=NPair BitLaw (NPair DistinctLaw (NPair LeftLaw (NPair RightLaw ZeroLaw)))
theorem withLaws (c:Cert) (h:BitLaw → DistinctLaw → LeftLaw → RightLaw → ZeroLaw → False):False := c (fun bit q=>q (fun dist q=>q (fun l q=>q (fun r z=>h bit dist l r z))))
theorem bitOne (c:Cert) {a:Nat} (h:a<2) (ne:a≠0):a=1 := Decidable.byContradiction (fun no=>withLaws c (fun bit _ _ _ _=>no (bit a ((nLtIff _ _).mpr h) ne)))
theorem distinct (c:Cert):(0:Nat)≠1 := fun h=>withLaws c (fun _ d _ _ _=>d h)
theorem choiceLeft (c:Cert) {a b z:Nat} (h:a<2) (g:ChoiceGraph a b z) (e:z=0):a=0 := Decidable.byContradiction (fun no=>withLaws c (fun _ _ l _ _=>no (l a b z ((nLtIff _ _).mpr h) g e)))
theorem choiceRight (c:Cert) {a b z:Nat} (h:a<2) (g:ChoiceGraph a b z) (e:z=0):b=0 := Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ r _=>no (r a b z ((nLtIff _ _).mpr h) g e)))
theorem choiceZero (c:Cert) {a b z:Nat} (g:ChoiceGraph a b z) (ha:a=0) (hb:b=0):z=0 := Decidable.byContradiction (fun no=>withLaws c (fun _ _ _ _ zL=>no (zL a b z g ha hb)))

def tag {α:Type u}: Option α → Nat | none=>0 | some _=>1
theorem tagBound {α:Type u} (o:Option α):tag o<2 := by cases o;exact (by decide:0<2);exact (by decide:1<2)
theorem tagNone (c:Cert) {α:Type u} (o:Option α) (h:tag o=0):o=none := by
 cases o with
 | none=>rfl
 | some _=>exact False.elim (distinct c h.symm)
theorem tagSome (c:Cert) {α:Type u} (o:Option α) (h:tag o=1):∃ a,o=some a := by
 cases o with
 | none=>exact False.elim (distinct c h)
 | some a=>exact ⟨a,rfl⟩
theorem caseTag (c:Cert) {α:Type u} (o:Option α):o=none∨∃ a,o=some a := by
 by_cases h:tag o=0
 · exact Or.inl (tagNone c o h)
 · exact Or.inr (tagSome c o (bitOne c (tagBound o) h))
theorem tagMap {α:Type u} {β:Type v} (f:α → β) (o:Option α):tag (o.map f)=tag o := by cases o <;> rfl
theorem tagChoice {α:Type u} (o o':Option α):ChoiceGraph (tag o) (tag o') (tag (o<|>o')) := by
 intro h;apply h
 · intro e;cases o with
   | none=>rfl
   | some a=>exact False.elim (Nat.noConfusion e)
 · intro e;cases o with
   | none=>exact False.elim (Nat.noConfusion e)
   | some a=>rfl

theorem mapMem (c:Cert) {α:Type u} {β:Type v} (f:α → β) (o:Option α) (y:β) : y∈o.map f ↔ ∃ x,x∈o∧f x=y := by
 constructor
 · intro h
   have ht:tag o=1:=(tagMap f o).symm.trans (congrArg tag h)
   obtain ⟨x,hx⟩:=tagSome c o ht
   subst o;exact ⟨x,rfl,Option.some.inj h⟩
 · intro h;obtain ⟨x,hx,he⟩:=h
   change o=some x at hx
   subst o
   exact congrArg some he

theorem mapMemInj (c:Cert) {α:Type u} {β:Type v} (f:α → β) (H:Function.Injective f) (a:α) (o:Option α) : f a∈o.map f ↔ a∈o := by
 constructor
 · intro h;obtain ⟨x,hx,e⟩:=(mapMem c f o (f a)).mp h
   exact H e ▸ hx
 · intro h;exact (mapMem c f o (f a)).mpr ⟨a,h,rfl⟩

theorem forallMemMap (c:Cert) {α:Type u} {β:Type v} (f:α → β) (o:Option α) (P:β → Prop) : (∀ y∈o.map f,P y)↔∀ x∈o,P (f x) := by
 constructor
 · intro h x hx;exact h _ ((mapMem c f o _).mpr ⟨x,hx,rfl⟩)
 · intro h y hy;obtain ⟨x,hx,e⟩:=(mapMem c f o y).mp hy;exact e ▸ h x hx

theorem existsMemMap (c:Cert) {α:Type u} {β:Type v} (f:α → β) (o:Option α) (P:β → Prop) : (∃ y∈o.map f,P y)↔∃ x∈o,P (f x) := by
 constructor
 · intro h;obtain ⟨y,hy,hp⟩:=h;obtain ⟨x,hx,e⟩:=(mapMem c f o y).mp hy;exact ⟨x,hx,e.symm ▸ hp⟩
 · intro h;obtain ⟨x,hx,hp⟩:=h;exact ⟨f x,(mapMem c f o _).mpr ⟨x,hx,rfl⟩,hp⟩

theorem coeGet (c:Cert) {α:Type u} (o:Option α) (h:o.isSome) : some (o.get h)=o := by
 rcases caseTag c o with ho|⟨a,ho⟩
 · subst o;exact False.elim (Bool.noConfusion h)
 · subst o;rfl

theorem bindCongr (c:Cert) {α:Type u} {β:Type v} (f g:α → Option β) (x y:Option α) (hx:x=y) (hf:∀ a∈y,f a=g a) : x.bind f=y.bind g := by
 subst x
 rcases caseTag c y with h|⟨a,h⟩
 · subst y;rfl
 · subst y;exact hf a rfl

theorem bindEq (c:Cert) {α β:Type u} (f:α → Option β) (x:Option α) : (x >>= f)=x.bind f := by
 rcases caseTag c x with h|⟨a,h⟩ <;> subst x <;> rfl

theorem memPmap (c:Cert) {α:Type u} {β:Type v} {p:α → Prop} (f:∀ a,p a → β) (x:Option α) (a:α) (h:∀ a∈x,p a) (ha:a∈x) : f a (h a ha)∈Option.pmap f x h := by
 rcases caseTag c x with hx|⟨b,hx⟩
 · have e:(none:Option α)=some a:=hx.symm.trans ha
   exact nomatch e
 · cases ha;rfl

theorem pmapBind (c:Cert) {α β γ:Type u} (x:Option α) (g:α → Option β) {p:β → Prop} (f:∀ b,p b → γ)
 (H:∀ a,x >>= g=some a → p a) (H':∀ (a:α) b,b∈g a → b∈x >>= g) :
 Option.pmap f (x >>= g) H = x >>= fun a=>Option.pmap f (g a) (fun b h=>H b (H' a b h)) := by
 rcases caseTag c x with hx|⟨a,hx⟩
 · subst x;rfl
 · subst x;rfl

theorem bindPmap (c:Cert) {α:Type u} {β γ:Type v} {p:α → Prop} (f:∀ a,p a → β) (x:Option α) (g:β → Option γ)
 (H:∀ a,x=some a → p a) : Option.pmap f x H >>= g = x.pbind (fun a h=>g (f a (H a h))) := by
 rcases caseTag c x with hx|⟨a,hx⟩
 · subst x;rfl
 · subst x;rfl

theorem pbindNone (c:Cert) {α:Type u} {β:Type v} (x:Option α) (f:∀ a,a∈x → Option β)
 (hf:∀ a (h:a∈x),f a h=none → x=none) : x.pbind f=none ↔ x=none := by
 constructor
 · intro h
   rcases caseTag c x with hx|⟨a,hx⟩
   · exact hx
   · subst x;exact hf a rfl h
 · intro h;subst x;rfl

theorem joinOriginCF {α:Type u} (x:Option (Option α)) (a:α) (h:x.join=some a):x=some (some a) := by
 cases x with
 | none=>
   change (none:Option α)=some a at h
   exact nomatch h
 | some y=>change y=some a at h;exact congrArg some h

theorem joinPmap (c:Cert) {α:Type u} {β:Type v} {p:α → Prop} (f:∀ a,p a → β) (x:Option (Option α))
 (H:∀ (a:Option α),x=some a → ∀ a',a=some a' → p a') : (Option.pmap (Option.pmap f) x H).join=Option.pmap f x.join (fun a h=>H (some a) (joinOriginCF x a h) a rfl) := by
 rcases caseTag c x with hx|⟨o,hx⟩
 · subst x;rfl
 · subst x
   rcases caseTag c o with ho|⟨a,ho⟩ <;> subst o <;> rfl

theorem pmapBindId (c:Cert) {α:Type u} {β:Type v} {p:α → Prop} (f:∀ a,p a → β) (x:Option (Option α))
 (H:∀ (a:Option α),x=some a → ∀ a',a=some a' → p a') : ((Option.pmap (Option.pmap f) x H).bind fun a=>a)=Option.pmap f x.join (fun a h=>H (some a) (joinOriginCF x a h) a rfl) := by
 rcases caseTag c x with hx|⟨o,hx⟩
 · subst x;rfl
 · subst x
   rcases caseTag c o with ho|⟨a,ho⟩ <;> subst o <;> rfl

theorem igetMem (c:Cert) {α:Type u} [Inhabited α] (o:Option α) (h:o.isSome) : o.iget∈o := by
 rcases caseTag c o with ho|⟨a,ho⟩
 · subst o;exact False.elim (Bool.noConfusion h)
 · subst o;rfl

theorem igetOfMem (c:Cert) {α:Type u} [Inhabited α] (a:α) (o:Option α) (h:a∈o) : o.iget=a := by
 rcases caseTag c o with ho|⟨b,ho⟩
 · have e:(none:Option α)=some a:=ho.symm.trans h
   exact nomatch e
 · exact (congrArg Option.iget ho).trans (Option.some.inj (ho.symm.trans h))

theorem getDIget (c:Cert) {α:Type u} [Inhabited α] (o:Option α) : o.getD default=o.iget := by
 rcases caseTag c o with ho|⟨a,ho⟩ <;> subst o <;> rfl

theorem casesNoneCoe (c:Cert) {α:Type u} {β:Type v} (f:Option α → β) (o:Option α) : o.casesOn' (f none) (f∘fun a=>some a)=f o := by
 rcases caseTag c o with h|⟨a,h⟩ <;> subst o <;> rfl

theorem casesEqElim (c:Cert) {α:Type u} {β:Type v} (b:β) (f:α → β) (a:Option α) : a.casesOn' b f=a.elim b f := by
 rcases caseTag c a with h|⟨a',h⟩ <;> subst a <;> rfl

theorem orElseSome (c:Cert) {α:Type u} (o o':Option α) (x:α) : (o<|>o')=some x ↔ o=some x∨o=none∧o'=some x := by
 constructor
 · intro h
   rcases caseTag c o with ho|⟨a,ho⟩
   · subst o;exact Or.inr ⟨rfl,h⟩
   · subst o;exact Or.inl h
 · intro h;cases h with
   | inl ho=>subst o;rfl
   | inr ho=>obtain ⟨h1,h2⟩:=ho;subst o;subst o';rfl

theorem orElseNone (c:Cert) {α:Type u} (o o':Option α) : (o<|>o')=none ↔ o=none∧o'=none := by
 constructor
 · intro h
   have e:tag (o<|>o')=0:=congrArg tag h
   have g:=tagChoice o o'
   exact ⟨tagNone c o (choiceLeft c (tagBound o) g e),tagNone c o' (choiceRight c (tagBound o) g e)⟩
 · intro h
   have ha:tag o=0:=congrArg tag h.1
   have hb:tag o'=0:=congrArg tag h.2
   exact tagNone c (o<|>o') (choiceZero c (tagChoice o o') ha hb)

theorem elimNoneSome (c:Cert) {α:Type u} {β:Type v} (f:Option α → β) (i:Option α) : i.elim (f none) (f∘some)=f i := by
 rcases caseTag c i with h|⟨a,h⟩ <;> subst i <;> rfl

theorem elimComp (c:Cert) {α β γ:Type*} (h:α → β) (f:γ → α) (x:α) (i:Option γ) : i.elim (h x) (fun j=>h (f j))=h (i.elim x f) := by
 rcases caseTag c i with hi|⟨a,hi⟩ <;> subst i <;> rfl

theorem elimComp2 (c:Cert) {α β γ:Type*} (h:α → β → γ) (f:γ → α) (x:α) (g:γ → β) (y:β) (i:Option γ) : i.elim (h x y) (fun j=>h (f j) (g j))=h (i.elim x f) (i.elim y g) := by
 rcases caseTag c i with hi|⟨a,hi⟩ <;> subst i <;> rfl

theorem elimApply (c:Cert) {α β γ:Type*} (f:γ → α → β) (x:α → β) (i:Option γ) (y:α) : i.elim x f y=i.elim (x y) (fun j=>f j y) := by
 rcases caseTag c i with hi|⟨a,hi⟩ <;> subst i <;> rfl

theorem elimPrimeEq (c:Cert) {α:Type u} {β:Type v} (b:β) (f:α → β) (a:Option α) : Option.elim' b f a=a.elim b f := by
 rcases caseTag c a with h|⟨a',h⟩ <;> subst a <;> rfl

theorem noneEqMap (c:Cert) {α:Type u} {β:Type v} (x:Option α) (f:α → β) : none=x.map f ↔ x=none := by
 constructor
 · intro h;exact tagNone c x ((tagMap f x).symm.trans (congrArg tag h.symm))
 · intro h;subst x;rfl

theorem someEqMap (c:Cert) {α:Type u} {β:Type v} (b:β) (x:Option α) (f:α → β) : some b=x.map f ↔ ∃ a,x=some a∧f a=b := by
 constructor
 · intro h;exact (mapMem c f x b).mp h.symm
 · intro h;exact ((mapMem c f x b).mpr h).symm
end Peanlib.OptionBasicExact
#print axioms Peanlib.OptionBasicExact.withLaws
#print axioms Peanlib.OptionBasicExact.bitOne
#print axioms Peanlib.OptionBasicExact.distinct
#print axioms Peanlib.OptionBasicExact.choiceLeft
#print axioms Peanlib.OptionBasicExact.choiceRight
#print axioms Peanlib.OptionBasicExact.choiceZero
#print axioms Peanlib.OptionBasicExact.tag
#print axioms Peanlib.OptionBasicExact.tagBound
#print axioms Peanlib.OptionBasicExact.tagNone
#print axioms Peanlib.OptionBasicExact.tagSome
#print axioms Peanlib.OptionBasicExact.caseTag
#print axioms Peanlib.OptionBasicExact.tagMap
#print axioms Peanlib.OptionBasicExact.tagChoice
#print axioms Peanlib.OptionBasicExact.mapMem
#print axioms Peanlib.OptionBasicExact.mapMemInj
#print axioms Peanlib.OptionBasicExact.forallMemMap
#print axioms Peanlib.OptionBasicExact.existsMemMap
#print axioms Peanlib.OptionBasicExact.coeGet
#print axioms Peanlib.OptionBasicExact.bindCongr
#print axioms Peanlib.OptionBasicExact.bindEq
#print axioms Peanlib.OptionBasicExact.memPmap
#print axioms Peanlib.OptionBasicExact.pmapBind
#print axioms Peanlib.OptionBasicExact.bindPmap
#print axioms Peanlib.OptionBasicExact.pbindNone
#print axioms Peanlib.OptionBasicExact.joinOriginCF
#print axioms Peanlib.OptionBasicExact.joinPmap
#print axioms Peanlib.OptionBasicExact.pmapBindId
#print axioms Peanlib.OptionBasicExact.igetMem
#print axioms Peanlib.OptionBasicExact.igetOfMem
#print axioms Peanlib.OptionBasicExact.getDIget
#print axioms Peanlib.OptionBasicExact.casesNoneCoe
#print axioms Peanlib.OptionBasicExact.casesEqElim
#print axioms Peanlib.OptionBasicExact.orElseSome
#print axioms Peanlib.OptionBasicExact.orElseNone
#print axioms Peanlib.OptionBasicExact.elimNoneSome
#print axioms Peanlib.OptionBasicExact.elimComp
#print axioms Peanlib.OptionBasicExact.elimComp2
#print axioms Peanlib.OptionBasicExact.elimApply
#print axioms Peanlib.OptionBasicExact.elimPrimeEq
#print axioms Peanlib.OptionBasicExact.noneEqMap
#print axioms Peanlib.OptionBasicExact.someEqMap
