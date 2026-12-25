import Global
import DeclLink
namespace FixedBaseline
open BinderAlpha

/-- Compose the decision gate with M8b exact paired canonical declaration semantics.
The source-linked key assignment is an exact entire typed descriptor, not a hash.
The baseline stock predicate is external official stock validation; this theorem
never turns mere bytes or the Rust hash function into stock trust. -/
theorem matched_decl_semantics {fixed : List Block} {stockAuth : Block→Prop}
    (auth : ∀ o∈fixed, stockAuth o)
    {target priorStock b} (matchProof : Chosen (entries fixed) target priorStock b .matched)
    (n : NameId) (hn : n∈b.names)
    (g : List BinderAlpha.Desc)
    (keys : Key→BinderAlpha.DeclKey)
    (baselineSem : Block→BinderAlpha.Decl)
    (candidateSem : BinderAlpha.Decl)
    (source : ∀ o∈fixed, BinderAlpha.DeclDenotes g (keys o.key) (baselineSem o))
    (cand : BinderAlpha.DeclDenotes g (keys b.key) candidateSem) :
    ∃ o∈fixed, stockAuth o ∧ n∈o.names ∧
      (baselineSem o).header=candidateSem.header ∧
      RootAlpha (baselineSem o).roots candidateSem.roots ∧
      (baselineSem o).roots.map dependencies=candidateSem.roots.map dependencies ∧
      (baselineSem o).roots.map looseRange=candidateSem.roots.map looseRange ∧
      (baselineSem o).roots.map levels=candidateSem.roots.map levels := by
  obtain ⟨found,_,_⟩ := plan_matched_auth auth matchProof
  obtain ⟨o,ho,ha,hname,hkey⟩ := found n hn
  have hs := source o ho
  rw [hkey] at hs
  obtain ⟨header,alpha⟩ := decl_same hs cand
  obtain ⟨_,deps,scope,levelRefs⟩ := decl_dependency_identity hs cand
  exact ⟨o,ho,ha,hname,header,alpha,deps,scope,levelRefs⟩

#print axioms matched_decl_semantics
end FixedBaseline

