import ListsEq
namespace RustNorm
open KernelLevels RustCheck RustConst RustTypedReadback RustScope RustLevelFlags SleanMetadata Lean4Lean
set_option maxHeartbeats 8000000

theorem compare_list_reach (sorter : Sorter) (db : Db) (m next : EqMemo) (as bs : List Nat) (r : Bool)
    (reach : EqReach sorter db m) (h : compareList sorter db m as bs=some (next,r)) :
    EqReach sorter db next := by
  induction as generalizing m next bs r with
  | nil =>
    cases bs <;> simp [compareList] at h
    all_goals obtain ⟨he,_⟩ := h; subst next;exact reach
  | cons a as ih =>
    cases bs with
    | nil =>
      simp [compareList] at h
      obtain ⟨he,_⟩ := h; subst next;exact reach
    | cons b bs =>
      change ((levelCompare sorter db m a b).bind fun pr=>
        if pr.2 then compareList sorter db pr.1 as bs else some (pr.1,false))=some (next,r) at h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨⟨mid,flag⟩,hm,hh⟩ := h
      have rm : EqReach sorter db mid := .next reach hm
      split at hh
      · exact ih mid next bs r rm hh
      · cases hh;exact rm

theorem list_compare_reach (sorter : Sorter) (db : Db) (m next : EqMemo) (a b : Nat)
    (as bs : List Nat) (r : Bool) (reach : EqReach sorter db m)
    (h : listCompare sorter db m a b as bs=some (next,r)) :
    EqReach sorter db next := by
  change ((args db a as).bind fun x=>(args db b bs).bind fun y=>
    if a=b then some (m,true) else if x.trees.length=y.trees.length then
    compareList sorter db m as bs else some (m,false))=some (next,r) at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨x,hx,y,hy,hh⟩ := h
  split at hh
  · cases hh;exact reach
  · split at hh
    · exact compare_list_reach _ _ _ _ _ _ _ reach hh
    · cases hh;exact reach

/-- Direct Const-vs-Const source branch under a verified theorem-only
signature environment: no unvalidated signature authority in this instantiation.
The output cache remains reachable after all ordinary levels_equiv comparisons. -/
theorem actual_const_eq_verified (sorter : Sorter) (db : Db) (m next : EqMemo) (a b : Nat)
    (as bs : List Nat) (xs ys : LevelListRow) (ps : List Nat) (us vs : List VLevel)
    (name : Lean.Name) (ci : VConstant) (env : VEnv) (g : List VExpr) (rows : List RustByteGate.WRow)
    (reach : EqReach sorter db m) (ha : TableLookup db.lists a=some xs) (hb : TableLookup db.lists b=some ys)
    (hu : xs.trees.mapM (translate ps)=some us) (hv : ys.trees.mapM (translate ps)=some vs)
    (verified : Verified rows env)
    (hc : env.constants name=some ci) (arity : us.length=ci.uvars)
    (h : listCompare sorter db m a b as bs=some (next,true)) :
    env.IsDefEq ps.length g (.const name us) (.const name vs) (ci.type.instL us) ∧
    EqReach sorter db next ∧
    (∃ earlier n t proof params names path out, Verified rows earlier ∧
      CanonicalJson.Row.thm n t proof params [n]∈rows ∧
      RustByteGate.nameTable (rows.length+1) rows=some names ∧ TableLookup names n=some path ∧ decodeName path=some name ∧
      readTarget rows ⟨n,t,proof,params,[n]⟩=some out ∧ ci=⟨params.length,out.type⟩ ∧
      earlier.HasType params.length [] out.type (.sort .zero) ∧ earlier.HasType params.length [] out.value out.type) :=
  ⟨actual_const_eq_typed sorter db m next a b as bs xs ys ps us vs name ci env g reach ha hb hu hv hc arity h,
    list_compare_reach _ _ _ _ _ _ _ _ _ reach h,verified_const_origin _ _ _ _ verified hc⟩

#print axioms compare_list_reach
#print axioms list_compare_reach
#print axioms actual_const_eq_verified
end RustNorm
