import ClosureTrim
open Lean4Lean CompactDependent ClosureTrim
namespace RawSyntax

inductive Node where
  | bvar (i:Nat)
  | sort (l:VLevel)
  | const (n:Name) (ls:List VLevel)
  | nat (n:Nat)
  | app (f a:Nat)
  | lam (A b:Nat)
  | pi (A b:Nat)

structure Row where
  raw : Nat
  closed : Bool
  range : Nat
  node : Node

abbrev Table := List (Nat×RExpr)

def lookup : Table→Nat→Option RExpr
  | [],_=>none
  | (i,e)::xs,k=>if i=k then some e else lookup xs k

theorem lookup_exact (p:Table) (k:Nat) (e:RExpr) (h:lookup p k=some e) :
    (k,e)∈p := by
  induction p with
  | nil=>simp [lookup] at h
  | cons q qs ih=>
    rcases q with ⟨i,v⟩
    by_cases he:i=k
    · simp [lookup,he] at h
      subst i;subst v
      simp
    · have h':lookup qs k=some e := by simpa [lookup,he] using h
      simp [ih h']

def derive (p:Table) : Node→Option RExpr
  | .bvar i=>some (.bvar i)
  | .sort l=>some (.sort l)
  | .const n ls=>some (.const n ls)
  | .nat n=>some (.nat n)
  | .app f a=>do return .app (←lookup p f) (←lookup p a)
  | .lam A b=>do return .lam (←lookup p A) (←lookup p b)
  | .pi A b=>do return .pi (←lookup p A) (←lookup p b)

def freeRange (e:RExpr) : Nat := (need e).foldl (fun m i=>max m (i+1)) 0

def append (p:Table) (r:Row) : Option Table:=do
  if (lookup p r.raw).isSome then none else
    let e←derive p r.node
    if r.closed=(need e).isEmpty ∧ r.range=freeRange e then
      return (r.raw,e)::p
    else none

def decode : List Row→Table→Option Table
  | [],p=>some p
  | r::rs,p=>do decode rs (←append p r)

theorem append_exact (p q:Table) (r:Row) (h:append p r=some q) :
    lookup p r.raw=none ∧ ∃ e,derive p r.node=some e ∧ q=(r.raw,e)::p ∧
      r.closed=(need e).isEmpty ∧ r.range=freeRange e := by
  unfold append at h
  cases hl:lookup p r.raw with
  | some e=>simp [hl] at h
  | none=>
    cases hd:derive p r.node with
    | none=>simp [hl,hd] at h
    | some e =>
      by_cases hp:r.closed=(need e).isEmpty ∧ r.range=freeRange e
      · simp [hl,hd,hp] at h
        exact ⟨rfl,e,rfl,h.symm,hp⟩
      · simp [hl,hd,hp] at h

#print axioms lookup_exact
#print axioms append_exact
end RawSyntax