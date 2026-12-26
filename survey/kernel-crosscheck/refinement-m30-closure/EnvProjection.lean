import RawEnv
open Lean4Lean CompactDependent OpenSlots ClosureTrim RawEnv
namespace EnvProjection

/-- Partial raw environment representation. Unsupported value views in unused
slots remain None; any read of such a view is independently refused. This
avoids inventing semantics of irrelevant closures or out-of-scope variables. -/
def project (readVal:Nat→Option RExpr) (raw:RawSlots) : Slots :=
  raw.map fun p=>p.bind readVal

theorem project_read (readVal:Nat→Option RExpr) (raw:RawSlots) (i:Nat) :
    read (project readVal raw) i=(readRaw raw i).bind readVal := by
  simp only [project,OpenSlots.read,readRaw,List.getElem?_map]
  cases h:raw[i]? with
  | none=>rfl
  | some a=>cases a <;> rfl

theorem project_push (readVal:Nat→Option RExpr) (raw:RawSlots) (v:Nat) (x:RExpr)
    (h:readVal v=some x) : project readVal (some v::raw)=some x::project readVal raw := by
  simp [project,h]

theorem project_read_required (readVal:Nat→Option RExpr) (raw:RawSlots) (i v:Nat) (e:RExpr)
    (hr:readRaw raw i=some v) (hv:readVal v=some e) :
    read (project readVal raw) i=some e := by simp [project_read,hr,hv]

/-- Both raw same-ID check and required semantic readback can be enforced.
A successful check requires a real readback for each independently computed
free-variable slot, even where native metadata claims a variable is unread. -/
def required (readVal:Nat→Option RExpr) (raw:RawSlots) (e:RExpr) : Bool :=
  (need e).all fun i=>((readRaw raw i).bind readVal).isSome

theorem project_agree (readVal:Nat→Option RExpr) (orig kept:RawSlots) (e:RExpr)
    (hr:rawAgree orig kept e=true) (ha:required readVal orig e=true) :
    readAgree (project readVal orig) (project readVal kept) e=true := by
  apply List.all_eq_true.mpr
  intro i hi
  obtain ⟨v,ho,hk⟩:=raw_slot_exact orig kept i (List.all_eq_true.mp hr i hi)
  have hv:=List.all_eq_true.mp ha i hi
  rw [ho] at hv
  change (readVal v).isSome=true at hv
  cases h:readVal v with
  | none=>simp [h] at hv
  | some x=>simp [checkSlot,project_read_required readVal orig i v x ho h,project_read_required readVal kept i v x hk h]

#print axioms project_read
#print axioms project_push
#print axioms project_read_required
#print axioms project_agree
end EnvProjection