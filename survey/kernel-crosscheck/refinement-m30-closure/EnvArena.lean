import RawEnv
import ClosureSource
open Lean4Lean CompactDependent RawEnv
namespace EnvArena

/-- Independent logical decoding of actual native EnvNode fields, separate
from the source env_get answer. Native sparse mask bit order is outermost
first; stored values have that same rank order. -/
inductive Node where
  | empty
  | run (first : RawSlots) (base len:Nat)
  | dense (first : RawSlots) (tail len:Nat) (skip:Option (Nat×Nat))
  | sparse (mask:List Bool) (values:List Nat) (len:Nat)
deriving DecidableEq

def expandOuter : List Bool→List Nat→Option RawSlots
  | [],[]=>some []
  | [],_=>none
  | false::ms,vs=>do return none::(←expandOuter ms vs)
  | true::ms,v::vs=>do return some v::(←expandOuter ms vs)
  | true::_,[]=>none

def rank (mask:List Bool) (i:Nat) : Nat := (mask.take i).count true

theorem expandOuter_rank (mask:List Bool) (vs:List Nat) (xs:RawSlots)
    (h:expandOuter mask vs=some xs) (i:Nat) (hm:mask[i]?=some true) :
    xs[i]?.join=vs[rank mask i]? := by
  induction mask generalizing xs vs i with
  | nil=>simp at hm
  | cons b bs ih=>
    cases b
    · cases he:expandOuter bs vs with
      | none=>simp [expandOuter,he] at h
      | some tail=>
        simp [expandOuter,he] at h; subst xs
        cases i with
        | zero=>simp at hm
        | succ i=>simpa [rank] using ih vs tail he i hm
    · cases vs with
      | nil=>simp [expandOuter] at h
      | cons v vs=>
        cases he:expandOuter bs vs with
        | none=>simp [expandOuter,he] at h
        | some tail=>
          simp [expandOuter,he] at h; subst xs
          cases i with
          | zero=>rfl
          | succ i=>simpa [rank,Nat.succ_eq_add_one,Nat.add_comm] using ih vs tail he i hm

theorem expandOuter_unread (mask:List Bool) (vs:List Nat) (xs:RawSlots)
    (h:expandOuter mask vs=some xs) (i:Nat) (hm:mask[i]?=some false) :
    xs[i]?=some none := by
  induction mask generalizing xs vs i with
  | nil=>simp at hm
  | cons b bs ih=>
    cases b
    · cases he:expandOuter bs vs with
      | none=>simp [expandOuter,he] at h
      | some tail=>
        simp [expandOuter,he] at h; subst xs
        cases i with
        | zero=>rfl
        | succ i=>exact ih vs tail he i hm
    · cases vs with
      | nil=>simp [expandOuter] at h
      | cons v vs=>
        cases he:expandOuter bs vs with
        | none=>simp [expandOuter,he] at h
        | some tail=>
          simp [expandOuter,he] at h; subst xs
          cases i with
          | zero=>simp at hm
          | succ i=>exact ih vs tail he i hm

theorem expandOuter_length (mask:List Bool) (vs:List Nat) (xs:RawSlots)
    (h:expandOuter mask vs=some xs) : xs.length=mask.length := by
  induction mask generalizing vs xs with
  | nil =>
    cases vs <;> simp [expandOuter] at h
    subst xs
    rfl
  | cons b bs ih =>
    cases b
    · cases he:expandOuter bs vs with
      | none=>simp [expandOuter,he] at h
      | some tail=>simp [expandOuter,he] at h; subst xs; simp [ih vs tail he]
    · cases vs with
      | nil=>simp [expandOuter] at h
      | cons v vs=>
        cases he:expandOuter bs vs with
        | none=>simp [expandOuter,he] at h
        | some tail=>simp [expandOuter,he] at h; subst xs; simp [ih vs tail he]

/-- Actual sparse_get computes at = len - 1 - k, then rank among the
outermost-first mask bits. This establishes exact inner-slot semantics. -/
theorem sparse_inner_rank (mask:List Bool) (vs:List Nat) (xs:RawSlots)
    (h:expandOuter mask vs=some xs) (k:Nat) (hk:k<mask.length)
    (hm:mask[mask.length-1-k]?=some true) :
    xs.reverse[k]?.join=vs[rank mask (mask.length-1-k)]? := by
  have hl:=expandOuter_length mask vs xs h
  have h' : k<xs.length:=by rwa [hl]
  rw [List.getElem?_reverse h',hl]
  exact expandOuter_rank mask vs xs h _ hm

theorem sparse_inner_unread (mask:List Bool) (vs:List Nat) (xs:RawSlots)
    (h:expandOuter mask vs=some xs) (k:Nat) (hk:k<mask.length)
    (hm:mask[mask.length-1-k]?=some false) :
    xs.reverse[k]?=some none := by
  have hl:=expandOuter_length mask vs xs h
  have h' : k<xs.length:=by rwa [hl]
  rw [List.getElem?_reverse h',hl]
  exact expandOuter_unread mask vs xs h _ hm

#print axioms sparse_inner_rank
#print axioms sparse_inner_unread
def derive (p:Array RawSlots) : Node→Option RawSlots
  | .empty=>some []
  | .run pre base len=>do
    let rest←p[base]?
    if pre.length>0 ∧ pre.length≤ClosureSource.envRun ∧ pre.length+rest.length=len then some (pre++rest) else none
  | .dense pre tail len skip=>do
    let rest←p[tail]?
    let all:=pre++rest
    if pre.length>0 ∧ all.length=len then
      match skip with
      | none=>if rest=[] then some all else none
      | some (sid,past)=>do
        let suffix←p[sid]?
        if pre.length≤past ∧ past≤len ∧ all.drop past=suffix then some all else none
    else none
  | .sparse mask vs len=>do
    if mask.length=len then
      let outer←expandOuter mask vs
      return outer.reverse
    else none

structure Row where
  id : Nat
  rawId : Nat
  node : Node
  observed : RawSlots

def append (p:Array RawSlots) (r:Row) : Option (Array RawSlots) := do
  let logical←derive p r.node
  if r.id=p.size ∧ r.observed=logical then some (p.push logical) else none

def decode : List Row→Array RawSlots→Option (Array RawSlots)
  | [],p=>some p
  | r::rs,p=>do decode rs (←append p r)

theorem append_exact (p q:Array RawSlots) (r:Row) (h:append p r=some q) :
    r.id=p.size ∧ derive p r.node=some r.observed ∧ q=p.push r.observed := by
  unfold append at h
  cases hd:derive p r.node with
  | none=>simp [hd] at h
  | some xs=>
    by_cases hp:r.id=p.size ∧ r.observed=xs
    · simp [hd,hp] at h
      exact ⟨hp.1,by rw [hp.2],by rw [hp.2]; exact h.symm⟩
    · simp [hd,hp] at h

/-- Every admitted environment array slot is exactly the corresponding
observed source env_get list, in row publication order. -/
theorem decode_alignment (rs:List Row) (p q:Array RawSlots) (h:decode rs p=some q) :
    q.toList=p.toList++rs.map Row.observed := by
  induction rs generalizing p with
  | nil=>simp [decode] at h; subst q; simp
  | cons r rs ih =>
    cases hp:append p r with
    | none=>simp [decode,hp] at h
    | some p' =>
      obtain ⟨_,_,hpush⟩:=append_exact p p' r hp
      have htail:decode rs p'=some q:=by simpa [decode,hp] using h
      rw [ih p' htail,hpush]
      simp [List.append_assoc]

theorem decoded_source_row (rs:List Row) (q:Array RawSlots)
    (h:decode rs #[]=some q) (i:Nat) (r:Row) (hr:rs[i]?=some r) :
    q[i]?=some r.observed := by
  have ha:=decode_alignment rs #[] q h
  have hb:=congrArg (fun xs:List RawSlots=>xs[i]?) ha
  simpa [hr] using hb

#print axioms decode_alignment
#print axioms decoded_source_row
/-- Actual env_get skips older frames when the raw skip identity is validated
against the independently reconstructed suffix. Both direct and skip read
give exactly the same logical slot. -/
theorem skip_exact (pre tail suffix:RawSlots) (past i:Nat)
    (hs:(pre++tail).drop past=suffix) (hi:past≤i) :
    (pre++tail)[i]?=suffix[i-past]? := by
  rw [←hs,List.getElem?_drop]
  congr 2
  omega

theorem tail_exact (pre tail:RawSlots) (i:Nat) (hi:pre.length≤i) :
    (pre++tail)[i]?=tail[i-pre.length]? :=
  List.getElem?_append_right hi

theorem head_exact (pre tail:RawSlots) (i:Nat) (hi:i<pre.length) :
    (pre++tail)[i]?=pre[i]? :=
  List.getElem?_append_left hi

#print axioms expandOuter_rank
#print axioms expandOuter_unread
#print axioms append_exact
#print axioms skip_exact
#print axioms tail_exact
#print axioms head_exact
end EnvArena