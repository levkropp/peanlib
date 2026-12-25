import DeclLink
namespace FixedBaselineRules
open BinderAlpha Lean

structure RuleFields where
  name : Name
  universes : List Level
  carrier : Raw
  lhs : Raw
  rhs : Raw
  witness : Raw

def ruleType (r : RuleFields) : Raw :=
  .app (.app (.app (.const (Name.str .anonymous "Eq") r.universes) r.carrier) r.lhs) r.rhs

def ruleValue (r : RuleFields) : Raw :=
  .app (.app (.const (Name.str .anonymous "rfl") r.universes) r.carrier) r.witness

def ReflexiveShape (r : RuleFields) : Prop := r.witness=r.lhs ∨ r.witness=r.rhs

/-- Actual fixed declaration has exact Eq family, exact proof rfl witness, and
the saved witness is one equation endpoint. An arbitrary theorem proving Eq
does not satisfy this rule protocol. -/
structure Authorized (allow : List Name) (stockChecked : Name→Raw→Raw→Prop)
    (r : RuleFields) : Prop where
  allowed : r.name∈allow
  stock : stockChecked r.name (ruleType r) (ruleValue r)
  reflexive : ReflexiveShape r

theorem type_identity {a b : RuleFields} (h : Alpha (ruleType a) (ruleType b)) :
    a.universes=b.universes ∧ Alpha a.carrier b.carrier ∧ Alpha a.lhs b.lhs ∧ Alpha a.rhs b.rhs := by
  have e := alpha_implies_same h
  simp [ruleType,erase] at e
  obtain ⟨⟨⟨u,c⟩,l⟩,r⟩ := e
  exact ⟨u,same_implies_alpha c,same_implies_alpha l,same_implies_alpha r⟩

theorem value_identity {a b : RuleFields} (h : Alpha (ruleValue a) (ruleValue b)) :
    a.universes=b.universes ∧ Alpha a.carrier b.carrier ∧ Alpha a.witness b.witness := by
  have e := alpha_implies_same h
  simp [ruleValue,erase] at e
  obtain ⟨⟨u,c⟩,w⟩ := e
  exact ⟨u,same_implies_alpha c,same_implies_alpha w⟩

theorem witness_alpha {a b : RuleFields}
    (ht : Alpha (ruleType a) (ruleType b))
    (hv : Alpha (ruleValue a) (ruleValue b))
    (hr : ReflexiveShape a) : Alpha b.witness b.lhs ∨ Alpha b.witness b.rhs := by
  obtain ⟨_,_,hl,hh⟩ := type_identity ht
  obtain ⟨_,_,hw⟩ := value_identity hv
  rcases hr with he|he
  · left
    apply same_implies_alpha
    rw [← alpha_implies_same hw,he,alpha_implies_same hl]
  · right
    apply same_implies_alpha
    rw [← alpha_implies_same hw,he,alpha_implies_same hh]

/-- The independent stock kernel's exact reflexivity semantics is the external
boundary: checking an Eq type with the exact trusted rfl alias at one endpoint
entails definitional equality of the two endpoints. The packet does not assume
this for an arbitrary Eq proof, or assert a proof of the entire stock kernel. -/
def ReflexivitySemanticBoundary
    (stockChecked : Name→Raw→Raw→Prop)
    (defeq : List Level→Raw→Raw→Raw→Prop) : Prop :=
  ∀ r, stockChecked r.name (ruleType r) (ruleValue r) →
    ReflexiveShape r → defeq r.universes r.carrier r.lhs r.rhs

theorem authorized_reflexive_eq {allow stockChecked defeq r}
    (boundary : ReflexivitySemanticBoundary stockChecked defeq)
    (h : Authorized allow stockChecked r) :
    r.name∈allow ∧ defeq r.universes r.carrier r.lhs r.rhs :=
  ⟨h.allowed,boundary _ h.stock h.reflexive⟩

/-- Exact canonical ID binding for both fixed typed roots preserves the actual
carrier, universe parameters, lhs/rhs and reflexive witness modulo ONLY alpha. -/
theorem bound_rule_payload {g i j k l} {a b : RuleFields} (u : UniqueDesc g)
    (hta : Denotes g i (tree (ruleType a))) (htb : Denotes g j (tree (ruleType b)))
    (hva : Denotes g k (tree (ruleValue a))) (hvb : Denotes g l (tree (ruleValue b)))
    (ht : i=j) (hv : k=l) (ha : ReflexiveShape a) :
    a.universes=b.universes ∧ Alpha a.carrier b.carrier ∧ Alpha a.lhs b.lhs ∧
      Alpha a.rhs b.rhs ∧ (Alpha b.witness b.lhs ∨ Alpha b.witness b.rhs) := by
  have e := (canonical_id_iff_alpha u hta htb).1 ht
  have v := (canonical_id_iff_alpha u hva hvb).1 hv
  obtain ⟨us,c,x,y⟩ := type_identity e
  exact ⟨us,c,x,y,witness_alpha e v ha⟩

#print axioms bound_rule_payload
#print axioms authorized_reflexive_eq
end FixedBaselineRules

