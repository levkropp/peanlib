import RawTerm
open Lean4Lean CompactDependent NativeEval RawTerm
namespace RawTermInvariant

def refs : Node→List Nat
  | .app f a=>[f,a]
  | _=>[]

theorem derive_congr (read s:Nat→Option Expr) (n:Node)
    (h:∀ i∈refs n,read i=s i) : derive read n=derive s n := by
  cases n <;> try rfl
  case app f a =>
    have hf:=h f (by simp [refs])
    have ha:=h a (by simp [refs])
    simp [derive,hf,ha]

theorem derived_refs (p:Array Expr) (n:Node) (e:Expr)
    (h:derive (fun i=>p[i]?) n=some e) :
    ∀ i∈refs n,i<p.size := by
  cases n <;> simp [refs]
  case app f a =>
    cases hf:p[f]? with
    | none=>simp [derive,hf] at h
    | some ef =>
      cases ha:p[a]? with
      | none=>simp [derive,hf,ha] at h
      | some ea =>
        have hfl: f<p.size := (Array.getElem?_eq_some_iff.mp hf).choose
        have hal: a<p.size := (Array.getElem?_eq_some_iff.mp ha).choose
        exact ⟨hfl,hal⟩

structure State where
  nodes : Array Node
  terms : Array Expr

def Good (s:State) : Prop :=
  s.nodes.size=s.terms.size ∧
  ∀ i n,s.nodes[i]?=some n→
    s.terms[i]?=derive (fun j=>s.terms[j]?) n ∧ ∀ j∈refs n,j<i

def empty : State := ⟨#[],#[]⟩
theorem empty_good : Good empty := by
  refine ⟨rfl,?_⟩
  intro i n h
  simp [empty] at h

def push (s:State) (r:Row) : Option State := do
  let ts←RawTerm.append s.terms r
  return ⟨s.nodes.push r.node,ts⟩

theorem push_good (s t:State) (r:Row)
    (g:Good s) (hp:push s r=some t) : Good t := by
  unfold push at hp
  cases ha:RawTerm.append s.terms r with
  | none=>simp [ha] at hp
  | some ts=>
    simp [ha] at hp
    subst t
    obtain ⟨_,_,e,he,hts⟩:=append_read s.terms ts r ha
    subst ts
    refine ⟨by simp [g.1],?_⟩
    intro i n hn
    simp only at hn
    rw [Array.getElem?_push] at hn
    by_cases hi:i=s.nodes.size
    · rw [if_pos hi] at hn
      injection hn with hn
      subst n
      have hr:∀ j∈refs r.node,j<s.terms.size := derived_refs s.terms r.node e he
      have hder:=derive_congr (fun j=>(s.terms.push e)[j]?) (fun j=>s.terms[j]?) r.node (fun j hj=>by
        rw [Array.getElem?_push,if_neg (Nat.ne_of_lt (hr j hj))])
      refine ⟨?_,?_⟩
      · simp only [hi,g.1,Array.getElem?_push_size]
        rw [hder,he]
      · intro j hj
        rw [hi,g.1]
        exact hr j hj
    · rw [if_neg hi] at hn
      obtain ⟨hold,hrefs⟩:=g.2 i n hn
      have hil:i<s.terms.size := by
        rw [←g.1]
        exact (Array.getElem?_eq_some_iff.mp hn).choose
      have hder:=derive_congr (fun j=>(s.terms.push e)[j]?) (fun j=>s.terms[j]?) n (fun j hj=>by
        rw [Array.getElem?_push,if_neg (Nat.ne_of_lt (Nat.lt_trans (hrefs j hj) hil))])
      refine ⟨?_,hrefs⟩
      calc
        (s.terms.push e)[i]? = s.terms[i]? := by rw [Array.getElem?_push,if_neg (Nat.ne_of_lt hil)]
        _ = derive (fun j=>s.terms[j]?) n := hold
        _ = derive (fun j=>(s.terms.push e)[j]?) n := hder.symm

def run : State→List Row→Option State
  | s,[]=>some s
  | s,r::rs=>do run (←push s r) rs

theorem run_good (s t:State) (rs:List Row) (h:run s rs=some t) (g:Good s) : Good t := by
  induction rs generalizing s with
  | nil=>simp [run] at h; subst t; exact g
  | cons r rs ih =>
    cases hp:push s r with
    | none=>simp [run,hp] at h
    | some q=>apply ih q (by simpa [run,hp] using h); exact push_good s q r g hp

theorem good_consistent (s:State) (g:Good s) :
    RawTerm.Consistent (fun i=>s.nodes[i]?) (fun i=>s.terms[i]?) :=
  fun i n h=>(g.2 i n h).1

theorem admitted_walk_exact (rows:List Row) (s:State) (hs:run empty rows=some s)
    (fuel i:Nat) (acc:List Nat) (e:Expr) (accE:List Expr)
    (he:s.terms[i]?=some e) (ha:acc.mapM (fun i=>s.terms[i]?)=some accE)
    (out:Nat×List Nat) (h:walkIds (fun i=>s.nodes[i]?) fuel i acc=some out) :
    ∃ head args,s.terms[out.1]?=some head ∧
      out.2.mapM (fun i=>s.terms[i]?)=some args ∧ walk e accE=(head,args) :=
  walkIds_exact _ _ (good_consistent s (run_good empty s rows hs empty_good)) fuel i acc e accE he ha out h

#print axioms derive_congr
#print axioms derived_refs
#print axioms empty_good
#print axioms push_good
#print axioms run_good
#print axioms admitted_walk_exact
end RawTermInvariant