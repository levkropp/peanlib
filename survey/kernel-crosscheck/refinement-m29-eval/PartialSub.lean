import LevelBridge
open Lean4Lean RestrictedDependent
namespace PartialSub

/-- Canonical global parameter indexing extends a native named partial
substitution to a total positional vector by preserving every unmentioned name.
The native source finds the first matching parameter, not the last. -/
def atParam (ps:List Nat) (ls:List VLevel) (i:Nat) : VLevel :=
  match ps.findIdx? (· == i) with
  | none=>.param i
  | some j=>ls[j]?.getD (.param i)

def vector (U:Nat) (ps:List Nat) (ls:List VLevel) : List VLevel :=
  (List.range U).map (atParam ps ls)

theorem vector_length (U:Nat) (ps:List Nat) (ls:List VLevel) : (vector U ps ls).length=U := by
  simp [vector]
theorem vector_read (U:Nat) (ps:List Nat) (ls:List VLevel) (i:Nat) (h:i<U) :
    (vector U ps ls)[i]?=some (atParam ps ls i) := by
  simp [vector,h]

theorem param_eval (ps:List Nat) (ls:List VLevel) (ns:List Nat) (i:Nat) :
    ((vals ns).withParams ps (ls.map lower)).param i = (atParam ps ls i).eval ns := by
  simp only [KernelLevels.Values.withParams,atParam,List.getElem?_map]
  cases h:ps.findIdx? (· == i) with
  | none=>rfl
  | some j=>
    cases hj:ls[j]? with
    | none=>simp [hj,vals,VLevel.eval]
    | some l=>simp [hj,eval_lower]

/-- Pinned upstream source-model substitution normalizes max/imax, and may
leave unmentioned names alone. This extends the ordered-full vector theorem
to arbitrary named partial and first-match substitutions. -/
theorem partial_source_semantics (l:VLevel) (U:Nat) (h:l.WF U)
    (ps:List Nat) (ls:List VLevel) (ns:List Nat) :
    (KernelLevels.instantiateLevel ps (ls.map lower) false (lower l)).eval (vals ns) =
      (l.inst (vector U ps ls)).eval ns := by
  rw [KernelLevels.instantiateLevel_right,VLevel.eval_inst]
  apply eval_lower_wf h
  intro i hi
  rw [param_eval]
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,vector_read U ps ls i hi]
  rfl

theorem id_partial_semantics (l:VLevel) (U:Nat) (h:l.WF U) (ns:List Nat) :
    (KernelLevels.instantiateLevel [] [] false (lower l)).eval (vals ns)=l.eval ns := by
  have hp:=partial_source_semantics l U h [] [] ns
  have hv:vector U [] []=VLevel.params U := by simp [vector,atParam,VLevel.params]
  rw [hv,VLevel.inst_id h] at hp
  exact hp

#print axioms vector_read
#print axioms param_eval
#print axioms partial_source_semantics
#print axioms id_partial_semantics
end PartialSub