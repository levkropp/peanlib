import Projection
namespace M12Binding
open PAData Lean

def tagNames : Array Name := #[
  n ["Peanis","Term","var"],n ["Peanis","Term","zero"],n ["Peanis","Term","succ"],n ["Peanis","Term","add"],n ["Peanis","Term","mul"],
  n ["Peanis","Form","bot"],n ["Peanis","Form","eq"],n ["Peanis","Form","mem"],n ["Peanis","Form","imp"],n ["Peanis","Form","allN"],n ["Peanis","Form","allS"],
  n ["Peanis","Law","refl"],n ["Peanis","Law","injective"],n ["Peanis","Law","nonzero"],n ["Peanis","Law","addZero"],n ["Peanis","Law","addSucc"],n ["Peanis","Law","mulZero"],n ["Peanis","Law","mulSucc"],
  n ["Peanis","Proof","hole"],n ["Peanis","Proof","hyp"],n ["Peanis","Proof","law"],n ["Peanis","Proof","intro"],n ["Peanis","Proof","app"],n ["Peanis","Proof","dne"],n ["Peanis","Proof","genN"],n ["Peanis","Proof","genS"],
  n ["Peanis","Proof","specN"],n ["Peanis","Proof","specS"],n ["Peanis","Proof","subst"],n ["Peanis","Proof","ind"],n ["Peanis","Proof","comp"]]

/-- Exact 31 structured names and tag indices shared by the actual Rust
projector and independent PAData table. -/
theorem tag_table_agrees :
    ∀ i : Fin 31, (tagNames[i.val]?.bind tagOf)=tags[i.val]? := by decide

/-- End-to-end source-model semantic composition. The actual Rust statements,
definition values and Frozen view are tied by the separate source guard and
M6/M11 exact readback; transport pipe must carry those precise emitted rows. -/
theorem no_root_substitution {ds selected new src stock s parsed result g p}
    (roots : bindRoots ds selected new=some (g,p))
    (steps : Steps src stock initial s)
    (rows : parsed.nodes=s.rows)
    (tg : (g,parsed.targetId)∈s.map)
    (pc : (p,parsed.certId)∈s.map)
    (ok : checkBound parsed=some result) :
    selected=verifiedName ∧
    (∃ vd∈ds, vd.name=verifiedName ∧ vd.ty=expectedStatement ∧
      ∃ gd∈ds, gd.name=targetName ∧ gd.ty=const0 formName ∧ gd.valueRoot=g ∧
      ∃ pd∈ds, pd.name=certificateName ∧ pd.ty=const0 proofName ∧ pd.valueRoot=p) ∧
    FrozenTree src stock g (quoteForm result.selected.roots.target) ∧
    FrozenTree src stock p (quoteProof result.selected.roots.certificate) ∧
    Peanis.accept .pa result.selected.roots.target result.selected.roots.certificate=true ∧
    Peanis.Derives .pa [] result.selected.roots.target := by
  obtain ⟨name,decls⟩ := bound_roots_exact roots
  exact ⟨name,decls,actual_roots_accept steps rows tg pc ok⟩

#print axioms tag_table_agrees
#print axioms no_root_substitution
end M12Binding

