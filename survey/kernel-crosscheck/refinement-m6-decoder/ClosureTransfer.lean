import BindingProof
import PolicyProof
namespace DecoderBinding

def policyRead (actual : Nat → Option Row) (i : Nat) : Option StrictExport.Node :=
  (actual i).map (fun r => ⟨true,r.declRefs,r.children⟩)

theorem projection_reach {actual : Nat → Option Row} {root i : Nat}
    (reach : Reach actual root i) :
    StrictExport.Reach (policyRead actual) [root] i := by
  induction reach with
  | root => exact .root (by simp)
  | @child a row b _ hr hc ih =>
    exact StrictExport.Reach.child ih
      (show policyRead actual a = some ⟨true,row.declRefs,row.children⟩ by simp [policyRead,hr]) hc

/-- The actual accepted worklist closure transports back to the exact serialized
expression graph. Injectivity is needed only on allocated name identifiers,
not on hypothetical out-of-range values. -/
theorem source_decl_dependency_allowed
    {m : Ids} {src actual : Nat → Option Row}
    (bound : ∀ i r, src i = some r → actual (m.expr i) = some (r.transport m))
    (known : Nat → Prop)
    (inj : ∀ a b, known a → known b → m.name a = m.name b → a = b)
    {sourceDecls : List Nat} {actualDecls : List StrictExport.Decl}
    (declaredMap : StrictExport.names actualDecls = sourceDecls.map m.name)
    (declaredKnown : ∀ n ∈ sourceDecls, known n)
    (allowed : StrictExport.allowedDecls actualDecls = true)
    {root i n : Nat} {row : Row} {out : List Nat}
    (htrace : StrictExport.Visit (StrictExport.names actualDecls) (policyRead actual) [] [m.expr root] out)
    (reach : Reach src root i)
    (hr : src i = some row)
    (href : n ∈ row.declRefs)
    (refKnown : known n) :
    n ∈ sourceDecls ∧
      ∃ d ∈ actualDecls, d.name = m.name n ∧ StrictExport.allowed d.kind = true := by
  have hreach := projection_reach (reach_transport bound reach)
  have hrow : policyRead actual (m.expr i) =
      some ⟨true,row.declRefs.map m.name,row.children.map m.expr⟩ := by
    simp [policyRead,bound _ _ hr,Row.transport]
  have hm : m.name n ∈ row.declRefs.map m.name :=
    List.mem_map.mpr ⟨n,href,rfl⟩
  obtain ⟨d,hd,deq,hallowed⟩ :=
    StrictExport.reachable_reference_allowed allowed htrace hreach hrow hm
  have hdecl : m.name n ∈ StrictExport.names actualDecls := by
    unfold StrictExport.names
    exact List.mem_map.mpr ⟨d,hd,deq⟩
  rw [declaredMap] at hdecl
  obtain ⟨a,ha,e⟩ := List.mem_map.mp hdecl
  have ae := inj a n (declaredKnown a ha) refKnown e
  subst a
  exact ⟨ha,d,hd,deq,hallowed⟩

#print axioms projection_reach
#print axioms source_decl_dependency_allowed
end DecoderBinding

