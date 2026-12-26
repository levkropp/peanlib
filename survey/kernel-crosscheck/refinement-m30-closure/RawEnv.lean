import ClosureTrim
open Lean4Lean CompactDependent OpenSlots ClosureTrim
namespace RawEnv

abbrev RawSlots := List (Option Nat)

def readRaw (xs:RawSlots) (i:Nat) : Option Nat := xs[i]?.join

/-- Logical actual env_get results in raw value IDs, one per source slot.
None is exactly the unread sentinel, not a fabricated value. -/
def resolve (readVal:Nat→Option RExpr) : RawSlots→Option Slots
  | []=>some []
  | none::xs=>do return none::(←resolve readVal xs)
  | (some i)::xs=>do return some (←readVal i)::(←resolve readVal xs)

theorem resolve_read (readVal:Nat→Option RExpr) (raw:RawSlots) (es:Slots)
    (h:resolve readVal raw=some es) (i v:Nat) (hv:readRaw raw i=some v) :
    ∃ e,readVal v=some e ∧ read es i=some e := by
  induction raw generalizing es i with
  | nil=>simp [readRaw] at hv
  | cons a xs ih=>
    cases a with
    | none=>
      cases hr:resolve readVal xs with
      | none=>simp [resolve,hr] at h
      | some rs=>
        simp [resolve,hr] at h
        subst es
        cases i with
        | zero=>simp [readRaw] at hv
        | succ i=>exact ih rs hr i hv
    | some w=>
      cases hw:readVal w with
      | none=>simp [resolve,hw] at h
      | some a=>
        cases hr:resolve readVal xs with
        | none=>simp [resolve,hw,hr] at h
        | some rs=>
          simp [resolve,hw,hr] at h
          subst es
          cases i with
          | zero=>
            simp [readRaw] at hv
            subst v
            exact ⟨a,hw,rfl⟩
          | succ i=>exact ih rs hr i hv

def checkRawSlot (orig kept:RawSlots) (i:Nat) : Bool :=
  match readRaw orig i,readRaw kept i with
  | some a,some b=>decide (a=b)
  | _,_=>false

def rawAgree (orig kept:RawSlots) (e:RExpr) : Bool := (need e).all (checkRawSlot orig kept)

theorem raw_slot_exact (orig kept:RawSlots) (i:Nat) (h:checkRawSlot orig kept i=true) :
    ∃ v,readRaw orig i=some v ∧ readRaw kept i=some v := by
  unfold checkRawSlot at h
  cases ho:readRaw orig i with
  | none=>simp [ho] at h
  | some a=>
    cases hk:readRaw kept i with
    | none=>simp [ho,hk] at h
    | some b=>
      simp [ho,hk] at h
      subst b
      exact ⟨a,rfl,rfl⟩

/-- Raw closure trim is independently tested on the complete unbounded set
of actually read outer de Bruijn indices. Same raw ID in the same context
implies the same value observation. Unread placeholders are rejected on
needed slots, not silently assigned a term. -/
theorem raw_agree_semantic (readVal:Nat→Option RExpr) (orig kept:RawSlots)
    (a b:Slots) (e:RExpr) (ho:resolve readVal orig=some a)
    (hk:resolve readVal kept=some b) (h:rawAgree orig kept e=true) :
    readAgree a b e=true := by
  apply List.all_eq_true.mpr
  intro i hi
  have hraw:=List.all_eq_true.mp h i hi
  obtain ⟨raw,hor,hkr⟩:=raw_slot_exact orig kept i hraw
  obtain ⟨x,hx,ha⟩:=resolve_read readVal orig a ho i raw hor
  obtain ⟨y,hy,hb⟩:=resolve_read readVal kept b hk i raw hkr
  rw [hx] at hy
  injection hy with he
  subst y
  simp [checkSlot,ha,hb]

theorem resolve_push (readVal:Nat→Option RExpr) (raw:RawSlots) (a:Slots)
    (v:Nat) (x:RExpr) (ha:resolve readVal raw=some a) (hx:readVal v=some x) :
    resolve readVal (some v::raw)=some (some x::a) := by
  simp [resolve,ha,hx]

/-- Source Locals.opened stores innermost last; reflect it into independent
de Bruijn context innermost first. Refuse a closed/recycled/non-open ID. -/
def fvarRead (opened:List Nat) (id:Nat) : Option RExpr :=
  (opened.reverse.findIdx? (· == id)).map RExpr.bvar

theorem fvar_read_exact (opened:List Nat) (id:Nat) (e:RExpr) (h:fvarRead opened id=some e) :
    ∃ i,opened.reverse[i]?=some id ∧ e=.bvar i := by
  unfold fvarRead at h
  cases hi:opened.reverse.findIdx? (· == id) with
  | none=>simp [hi] at h
  | some i=>
    simp [hi] at h
    subst e
    have hh:opened.reverse[i]?=some id := by
      have ht: i<opened.reverse.length := (List.findIdx?_eq_some_iff_getElem.mp hi).choose
      have hp:opened.reverse[i]=id := by
        have h' := (List.findIdx?_eq_some_iff_getElem.mp hi).choose_spec.1
        simpa using h'
      exact List.getElem?_eq_some_iff.mpr ⟨ht,hp⟩
    exact ⟨i,hh,rfl⟩

#print axioms resolve_read
#print axioms raw_slot_exact
#print axioms raw_agree_semantic
#print axioms resolve_push
#print axioms fvar_read_exact
end RawEnv