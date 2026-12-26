import Use
namespace RustConst
open RustScope KernelLevels RustLevelFlags SleanMetadata
set_option maxHeartbeats 8000000

theorem scoped_readback (db : Db) (psId i : Nat) (ps : List Nat) (ls : LevelListRow)
    (row : LevelRow) (hl : TableLookup db.lists psId=some ls) (hp : paramNames ls.trees=some ps)
    (hr : TableLookup db.levels i=some row) (h : Scoped db (psId,i)) :
    ∀ n∈params row.tree,n∈ps := by
  obtain ⟨p,r,hk,hs⟩ := h
  have exactRead : readKey db (psId,i)=some (ps,row) := by
    simp [readKey,hl,hp,hr]
  have he := Option.some.inj (hk.symm.trans exactRead)
  cases he
  exact hs

/-- Scope of an entire actual semantic universe argument vector. The begin
step identifies the current declaration's ordered parameter names, independently
of constant use; the argument list's checked publication identifies all real
levels, not only their IDs. -/
theorem use_values_agree (env : Environment) (s next : Session) (m : Safety) (block : List Nat)
    (psId c ls : Nat) (ps : List Nat) (ids : List Nat) (reachable : Reach s)
    (hb : beginDecl s.db.lists psId ps=some psId)
    (h : use env s.db s.memo m block psId c ls ids false=some next.memo) :
    ∃ d values, env c=some d ∧ TableLookup s.db.lists ls=some values ∧
      d.params.length=values.trees.length ∧
      (d.kind.unsafeFlag=true→m=.unsafeMode) ∧ (d.kind.partialFlag=true→m≠.safeMode) ∧
      (∀ l∈values.trees,∀ n∈params l,n∈ps) := by
  have hv := reach_valid reachable
  obtain ⟨d,values,hd,hvls,ha,hlen,hu,hp,hm,hi⟩ := use_sound env s.db s.memo next.memo m block psId c ls ids hv.1 hv.2 h
  refine ⟨d,values,hd,hvls,ha,hu,hp,?_⟩
  have hargs : args s.db ls ids=some values := by
    simp only [use,source_use,source_restricted,source_unsafe] at h
    change ((env c).bind fun d => (args s.db ls ids).bind fun vals =>
      if d.params.length≠vals.trees.length then none else
      if acceptSafety m block d.kind then perform s.db s.memo (ids.map fun i=>(psId,i)) else none)=some next.memo at h
    rw [hd] at h
    change ((args s.db ls ids).bind fun vals =>
      if d.params.length≠vals.trees.length then none else
      if acceptSafety m block d.kind then perform s.db s.memo (ids.map fun i=>(psId,i)) else none)=some next.memo at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨vals,ha',_⟩ := h
    have he := (args_exact _ _ _ _ ha').1
    have eq := Option.some.inj (he.symm.trans hvls)
    subst vals
    exact ha'
  obtain ⟨_,rs,hrs,he⟩ := args_exact _ _ _ _ hargs
  intro l hl
  rw [he] at hl
  obtain ⟨r,hr,h⟩ := List.mem_map.mp hl
  subst l
  obtain ⟨i,him,hrow⟩ := resolve_member _ _ _ hrs _ hr
  obtain ⟨plist,hplist,hps⟩ := begin_exact _ _ _ hb
  exact scoped_readback _ _ _ _ _ _ hplist hps hrow (hi _ him)

#print axioms scoped_readback
#print axioms use_values_agree
end RustConst
