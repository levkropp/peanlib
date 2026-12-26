import OpenSlots
import ClosureSupport
open Lean4Lean CompactDependent OpenSlots SleanIota
namespace ClosureTrim

/-- Free indices needed by a compact expression. Removing a binder drops
index zero and decreases every other body's free index. This is an exact
set test using a list, not a bounded native mask or loose-range assumption. -/
def drop : List Nat→List Nat
  | []=>[]
  | 0::xs=>drop xs
  | (i+1)::xs=>i::drop xs

theorem mem_drop (xs:List Nat) (i:Nat) : i∈drop xs ↔ i+1∈xs := by
  induction xs with
  | nil=>simp [drop]
  | cons x xs ih=>
    cases x <;> simp [drop,ih]

def need : RExpr→List Nat
  | .bvar i=>[i]
  | .app f a=>need f++need a
  | .lam A b | .pi A b=>need A++drop (need b)
  | _=>[]

theorem nat_no_read (n i:Nat) : ¬ Reads (natSem n) i := by
  induction n with
  | zero=>intro h; cases h
  | succ n ih=>
    intro h
    cases h with
    | appL hh=>cases hh
    | appR hh=>exact ih hh

theorem need_exact (e:RExpr) (i:Nat) : i∈need e ↔ Reads (erase e) i := by
  induction e generalizing i with
  | bvar n =>
    simp [need,erase]
    exact ⟨fun h=>h ▸ Reads.bvar,fun h=>by cases h; rfl⟩
  | sort l=>simp [need,erase]; intro h; cases h
  | const c ls=>simp [need,erase]; intro h; cases h
  | nat n=>simp [need,erase,nat_no_read]
  | app f a ihf iha=>
    simp only [need,List.mem_append,ihf,iha,erase]
    exact ⟨fun h=>h.elim Reads.appL Reads.appR,fun h=>by cases h with
      | appL h=>exact Or.inl h
      | appR h=>exact Or.inr h⟩
  | lam A b ihA ihb=>
    simp only [need,List.mem_append,mem_drop,ihA,ihb,erase]
    exact ⟨fun h=>h.elim Reads.lamDom Reads.lamBody,fun h=>by cases h with
      | lamDom h=>exact Or.inl h
      | lamBody h=>exact Or.inr h⟩
  | pi A b ihA ihb=>
    simp only [need,List.mem_append,mem_drop,ihA,ihb,erase]
    exact ⟨fun h=>h.elim Reads.piDom Reads.piBody,fun h=>by cases h with
      | piDom h=>exact Or.inl h
      | piBody h=>exact Or.inr h⟩

theorem need_instL (e:RExpr) (ls:List VLevel) : need (instL ls e)=need e := by
  induction e <;> simp [need,instL, *]

def checkSlot (orig kept:Slots) (i:Nat) : Bool :=
  match read orig i,read kept i with
  | some a,some b=>decide (a=b)
  | _,_=>false

def readAgree (orig kept:Slots) (e:RExpr) : Bool := (need e).all (checkSlot orig kept)

theorem slot_exact (orig kept:Slots) (i:Nat) (h:checkSlot orig kept i=true) :
    ∃ v,read orig i=some v ∧ read kept i=some v := by
  unfold checkSlot at h
  cases ho:read orig i with
  | none=>simp [ho] at h
  | some a=>
    cases hk:read kept i with
    | none=>simp [ho,hk] at h
    | some b=>
      simp [ho,hk] at h
      subst b
      exact ⟨a,rfl,rfl⟩

theorem readAgree_exact (orig kept:Slots) (e:RExpr) (h:readAgree orig kept e=true) :
    ∀ i,Reads (erase e) i→total orig i=total kept i := by
  intro i hi
  have hc:checkSlot orig kept i=true := List.all_eq_true.mp h i ((need_exact e i).mpr hi)
  obtain ⟨v,ho,hk⟩:=slot_exact orig kept i hc
  simp [total,ho,hk]

/-- The trimmed environment may differ arbitrarily in all truly unread
slots. Native exact raw-ID trim is a special case of this semantic agreement. -/
theorem trim_semantic (orig kept:Slots) (e:RExpr) (h:readAgree orig kept e=true) :
    (erase e).subst (total kept)=(erase e).subst (total orig) :=
  (subst_reads_agree (erase e) (total orig) (total kept) (readAgree_exact orig kept e h)).symm

theorem trim_universe_semantic (orig kept:Slots) (e:RExpr) (ls:List VLevel)
    (h:readAgree orig kept e=true) :
    ((erase e).instL ls).subst (total kept)=((erase e).instL ls).subst (total orig) := by
  rw [←erase_instL]
  apply trim_semantic
  simpa [readAgree,need_instL] using h

theorem closed_empty_semantic (e:RExpr) (orig:Slots) (h:need e=[]) :
    (erase e).subst (total orig)=erase e := by
  apply closed_empty_readback
  intro i hi
  have hm: i∈need e := (need_exact e i).mpr hi
  simp [h] at hm

#print axioms need_exact
#print axioms need_instL
#print axioms slot_exact
#print axioms readAgree_exact
#print axioms trim_semantic
#print axioms trim_universe_semantic
#print axioms closed_empty_semantic
end ClosureTrim