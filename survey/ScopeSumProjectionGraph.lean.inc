
namespace Peanlib.ScopeSumProjection
open Peanlib.SumBasicExact
universe u v w
def assocCF {α:Type u} {β:Type v} {γ:Type w} : (α⊕β)⊕γ→α⊕(β⊕γ)
  | .inl (.inl a)=>.inl a
  | .inl (.inr b)=>.inr (.inl b)
  | .inr d=>.inr (.inr d)
def assocInvCF {α:Type u} {β:Type v} {γ:Type w} : α⊕(β⊕γ)→(α⊕β)⊕γ
  | .inl a=>.inl (.inl a)
  | .inr (.inl b)=>.inl (.inr b)
  | .inr (.inr d)=>.inr d
inductive AssocGraph (α:Type u) (β:Type v) (γ:Type w) : ((α⊕β)⊕γ)→(α⊕(β⊕γ))→Prop
  | left (a:α) : AssocGraph α β γ (.inl (.inl a)) (.inl a)
  | middle (b:β) : AssocGraph α β γ (.inl (.inr b)) (.inr (.inl b))
  | right (d:γ) : AssocGraph α β γ (.inr d) (.inr (.inr d))
theorem assocGraphPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} (x:(α⊕β)⊕γ) :
    AssocGraph α β γ x (assocCF x) := by
  rcases caseTag cert x with ⟨p,e⟩|⟨d,e⟩ <;> subst x
  · rcases caseTag cert p with ⟨a,e⟩|⟨b,e⟩ <;> subst p
    · exact .left _
    · exact .middle _
  · exact .right _
theorem assocInvGraphPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} (y:α⊕(β⊕γ)) :
    AssocGraph α β γ (assocInvCF y) y := by
  rcases caseTag cert y with ⟨a,e⟩|⟨p,e⟩ <;> subst y
  · exact .left _
  · rcases caseTag cert p with ⟨b,e⟩|⟨d,e⟩ <;> subst p
    · exact .middle _
    · exact .right _
theorem assocGraphUnique {α:Type u} {β:Type v} {γ:Type w} {x:(α⊕β)⊕γ} {y z:α⊕(β⊕γ)}
    (h:AssocGraph α β γ x y) (g:AssocGraph α β γ x z) : y=z := by cases h <;> cases g <;> rfl
theorem assocInvGraphUnique {α:Type u} {β:Type v} {γ:Type w} {x z:(α⊕β)⊕γ} {y:α⊕(β⊕γ)}
    (h:AssocGraph α β γ x y) (g:AssocGraph α β γ z y) : x=z := by cases h <;> cases g <;> rfl
theorem assocApplyPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {x:(α⊕β)⊕γ} {y:α⊕(β⊕γ)}
    (h:AssocGraph α β γ x y) : assocCF x=y := assocGraphUnique (assocGraphPA cert x) h
theorem assocInvApplyPA (cert:Cert) {α:Type u} {β:Type v} {γ:Type w} {x:(α⊕β)⊕γ} {y:α⊕(β⊕γ)}
    (h:AssocGraph α β γ x y) : assocInvCF y=x := assocInvGraphUnique (assocInvGraphPA cert y) h

def sumIdCF {α:Type u} {β:Type v} : α⊕β→α⊕β | .inl a=>.inl a | .inr b=>.inr b
theorem sumIdGraphPA (cert:Cert) {α:Type u} {β:Type v} (x:α⊕β) : Sum.LiftRel Eq Eq x (sumIdCF x) := by
  rcases caseTag cert x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · exact .inl rfl
  · exact .inr rfl
theorem sumIdApplyPA (cert:Cert) {α:Type u} {β:Type v} (x:α⊕β) : sumIdCF x=x := by
  have h:=sumIdGraphPA cert x
  cases h with
  | inl e=>exact congrArg Sum.inl e.symm
  | inr e=>exact congrArg Sum.inr e.symm
inductive SwapGraph (α:Type u) (β:Type v) : (α⊕β)→(β⊕α)→Prop
  | left (a:α) : SwapGraph α β (.inl a) (.inr a)
  | right (b:β) : SwapGraph α β (.inr b) (.inl b)
def sumSwapCF {α:Type u} {β:Type v} : α⊕β→β⊕α | .inl a=>.inr a | .inr b=>.inl b
theorem sumSwapGraphPA (cert:Cert) {α:Type u} {β:Type v} (x:α⊕β) : SwapGraph α β x (sumSwapCF x) := by
  rcases caseTag cert x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · exact .left _
  · exact .right _
theorem sumSwapUnique {α:Type u} {β:Type v} {x:α⊕β} {y z:β⊕α} (h:SwapGraph α β x y) (g:SwapGraph α β x z) : y=z := by cases h <;> cases g <;> rfl
theorem sumSwapApplyPA (cert:Cert) {α:Type u} {β:Type v} {x:α⊕β} {y:β⊕α} (h:SwapGraph α β x y) : sumSwapCF x=y :=
  sumSwapUnique (sumSwapGraphPA cert x) h
def sumEmptyCF {α:Type u} {β:Type v} [IsEmpty β] : α⊕β→α | .inl a=>a | .inr b=>False.elim (IsEmpty.false b)
def emptySumCF {α:Type u} {β:Type v} [IsEmpty β] : β⊕α→α | .inr a=>a | .inl b=>False.elim (IsEmpty.false b)
theorem sumEmptyGraphPA (cert:Cert) {α:Type u} {β:Type v} [IsEmpty β] (x:α⊕β) : Sum.inl (sumEmptyCF x)=x := by
  rcases caseTag cert x with ⟨a,e⟩|⟨b,e⟩ <;> subst x
  · rfl
  · exact False.elim (IsEmpty.false b)
theorem emptySumGraphPA (cert:Cert) {α:Type u} {β:Type v} [IsEmpty β] (x:β⊕α) : Sum.inr (emptySumCF x)=x := by
  rcases caseTag cert x with ⟨b,e⟩|⟨a,e⟩ <;> subst x
  · exact False.elim (IsEmpty.false b)
  · rfl

def botCF {α:Type u} : Option α→PUnit.{v+1}⊕α | none=>.inl PUnit.unit | some a=>.inr a
def botInvCF {α:Type u} : PUnit.{v+1}⊕α→Option α | .inl _=>none | .inr a=>some a
inductive BotGraph (α:Type u) : Option α→(PUnit.{v+1}⊕α)→Prop
  | bot (x:PUnit.{v+1}) : BotGraph α none (.inl x)
  | val (a:α) : BotGraph α (some a) (.inr a)
theorem botGraphPA (cert:Cert) {α:Type u} (x:Option α) : BotGraph.{u,v} α x (botCF x) := by
  rcases caseTag cert (botCF.{u,v} x) with ⟨p,e⟩|⟨a,e⟩
  · cases x with
    | none=>exact .bot _
    | some b=>exact False.elim (neqRL cert p b e)
  · cases x with
    | none=>exact False.elim (neqLR cert PUnit.unit a e)
    | some b=>exact .val _
theorem botInvGraphPA (cert:Cert) {α:Type u} (x:PUnit.{v+1}⊕α) : BotGraph α (botInvCF x) x := by
  rcases caseTag cert x with ⟨p,e⟩|⟨a,e⟩ <;> subst x
  · exact .bot _
  · exact .val _
theorem botUnique {α:Type u} {x:Option α} {y z:PUnit.{v+1}⊕α} (h:BotGraph α x y) (g:BotGraph α x z) : y=z := by
  cases h with
  | bot p=>cases g with | bot q=>cases p;cases q;rfl
  | val a=>cases g;rfl
theorem botInvUnique {α:Type u} {x z:Option α} {y:PUnit.{v+1}⊕α} (h:BotGraph α x y) (g:BotGraph α z y) : x=z := by cases h <;> cases g <;> rfl
theorem botApplyPA (cert:Cert) {α:Type u} {x:Option α} {y:PUnit.{v+1}⊕α} (h:BotGraph α x y) : botCF x=y := botUnique (botGraphPA cert x) h
theorem botInvApplyPA (cert:Cert) {α:Type u} {x:Option α} {y:PUnit.{v+1}⊕α} (h:BotGraph α x y) : botInvCF y=x := botInvUnique (botInvGraphPA cert y) h
def topCF {α:Type u} : Option α→α⊕PUnit.{v+1} | none=>.inr PUnit.unit | some a=>.inl a
def topInvCF {α:Type u} : α⊕PUnit.{v+1}→Option α | .inr _=>none | .inl a=>some a
inductive TopGraph (α:Type u) : Option α→(α⊕PUnit.{v+1})→Prop
  | top (x:PUnit.{v+1}) : TopGraph α none (.inr x)
  | val (a:α) : TopGraph α (some a) (.inl a)
theorem topGraphPA (cert:Cert) {α:Type u} (x:Option α) : TopGraph.{u,v} α x (topCF x) := by
  rcases caseTag cert (topCF.{u,v} x) with ⟨a,e⟩|⟨p,e⟩
  · cases x with
    | none=>exact False.elim (neqRL cert a PUnit.unit e)
    | some b=>exact .val _
  · cases x with
    | none=>exact .top _
    | some b=>exact False.elim (neqLR cert b p e)
theorem topInvGraphPA (cert:Cert) {α:Type u} (x:α⊕PUnit.{v+1}) : TopGraph α (topInvCF x) x := by
  rcases caseTag cert x with ⟨a,e⟩|⟨p,e⟩ <;> subst x
  · exact .val _
  · exact .top _
theorem topUnique {α:Type u} {x:Option α} {y z:α⊕PUnit.{v+1}} (h:TopGraph α x y) (g:TopGraph α x z) : y=z := by
  cases h with
  | top p=>cases g with | top q=>cases p;cases q;rfl
  | val a=>cases g;rfl
theorem topInvUnique {α:Type u} {x z:Option α} {y:α⊕PUnit.{v+1}} (h:TopGraph α x y) (g:TopGraph α z y) : x=z := by cases h <;> cases g <;> rfl
theorem topApplyPA (cert:Cert) {α:Type u} {x:Option α} {y:α⊕PUnit.{v+1}} (h:TopGraph α x y) : topCF x=y := topUnique (topGraphPA cert x) h
theorem topInvApplyPA (cert:Cert) {α:Type u} {x:Option α} {y:α⊕PUnit.{v+1}} (h:TopGraph α x y) : topInvCF y=x := topInvUnique (topInvGraphPA cert y) h
end Peanlib.ScopeSumProjection
