import NativeEval
open Lean4Lean CompactDependent NativeEval
namespace RawTerm

inductive Node where
  | sort (l:VLevel)
  | constant (n:Name) (ls:List VLevel)
  | nat (n:Nat)
  | app (f a:Nat)
deriving DecidableEq

def derive (read:Nat→Option Expr) : Node→Option Expr
  | .sort l=>some (.sort l)
  | .constant n ls=>some (.const n ls)
  | .nat n=>some (.nat n)
  | .app f a=>do return .app (←read f) (←read a)

structure Row where
  id : Nat
  rawId : Nat
  closed : Bool
  node : Node

def append (prior:Array Expr) (r:Row) : Option (Array Expr) := do
  if r.closed && r.id=prior.size then return prior.push (←derive (fun i=>prior[i]?) r.node)
  else none

def decode : List Row→Array Expr→Option (Array Expr)
  | [],p=>some p
  | r::rs,p=>do decode rs (←append p r)

theorem append_read (p q:Array Expr) (r:Row) (h:append p r=some q) :
    r.closed=true ∧ r.id=p.size ∧ ∃ e,derive (fun i=>p[i]?) r.node=some e ∧ q=p.push e := by
  unfold append at h
  split at h
  next hr=>
    cases hd:derive (fun i=>p[i]?) r.node with
    | none=>simp [hd] at h
    | some e =>
      simp [hd] at h
      have hc : r.closed=true ∧ r.id=p.size := by simpa using hr
      exact ⟨hc.1,hc.2,e,rfl,h.symm⟩
  next hr=>simp at h

/-- Exact native ExprId left-spine traversal. The accumulator represents the
Rust vector before .rev(), including fixed-array fallback to the wide walk. -/
def walkIds (rows:Nat→Option Node) : Nat→Nat→List Nat→Option (Nat×List Nat)
  | 0,_,_=>none
  | fuel+1,i,rev=>do
    match ←rows i with
    | .app f a=>walkIds rows fuel f (rev++[a])
    | _=>return (i,rev.reverse)

def Consistent (rows:Nat→Option Node) (read:Nat→Option Expr) : Prop :=
  ∀ i n,rows i=some n→read i=derive read n

theorem mapM_append_some (read:Nat→Option Expr) (xs ys:List Nat) (as bs:List Expr)
    (ha:xs.mapM read=some as) (hb:ys.mapM read=some bs) :
    (xs++ys).mapM read=some (as++bs) := by
  simp [List.mapM_append,ha,hb]

theorem mapM_reverse_some (read:Nat→Option Expr) (xs:List Nat) (as:List Expr)
    (ha:xs.mapM read=some as) : xs.reverse.mapM read=some as.reverse := by
  induction xs generalizing as with
  | nil=>simp at ha; subst as; rfl
  | cons x xs ih =>
    cases hx:read x with
    | none=>simp [List.mapM_cons,hx] at ha
    | some v=>
      cases hr:xs.mapM read with
      | none=>simp [List.mapM_cons,hx,hr] at ha
      | some vs=>
        simp [List.mapM_cons,hx,hr] at ha
        subst as
        simpa [List.reverse_cons] using mapM_append_some read xs.reverse [x] vs.reverse [v] (ih vs hr) (by simp [hx])

theorem walkIds_exact (rows:Nat→Option Node) (read:Nat→Option Expr)
    (consistent:Consistent rows read) (fuel i:Nat) (acc:List Nat) (e:Expr) (accE:List Expr)
    (he:read i=some e) (ha:acc.mapM read=some accE)
    (out:Nat×List Nat) (h:walkIds rows fuel i acc=some out) :
    ∃ head args,read out.1=some head ∧ out.2.mapM read=some args ∧ walk e accE=(head,args) := by
  induction fuel generalizing i acc e accE out with
  | zero=>simp [walkIds] at h
  | succ fuel ih=>
    cases hn:rows i with
    | none=>simp [walkIds,hn] at h
    | some n =>
      have hc:=consistent i n hn
      rw [he] at hc
      cases n with
      | sort l =>
        simp [derive] at hc
        subst e
        simp [walkIds,hn] at h
        subst out
        exact ⟨.sort l,accE.reverse,he,mapM_reverse_some read acc accE ha,rfl⟩
      | constant c ls =>
        simp [derive] at hc
        subst e
        simp [walkIds,hn] at h
        subst out
        exact ⟨.const c ls,accE.reverse,he,mapM_reverse_some read acc accE ha,rfl⟩
      | nat n =>
        simp [derive] at hc
        subst e
        simp [walkIds,hn] at h
        subst out
        exact ⟨.nat n,accE.reverse,he,mapM_reverse_some read acc accE ha,rfl⟩
      | app f a =>
        cases hf:read f with
        | none=>simp [derive,hf] at hc
        | some ef=>
          cases hx:read a with
          | none=>simp [derive,hf,hx] at hc
          | some ea=>
            simp [derive,hf,hx] at hc
            subst e
            simp only [walkIds,hn] at h
            have ha':(acc++[a]).mapM read=some (accE++[ea]) :=
              mapM_append_some read acc [a] accE [ea] ha (by simp [hx])
            obtain ⟨hh,args,hhead,hargs,hw⟩ := ih f (acc++[a]) ef (accE++[ea]) hf ha' out h
            exact ⟨hh,args,hhead,hargs,hw⟩

#print axioms append_read
#print axioms mapM_append_some
#print axioms mapM_reverse_some
#print axioms walkIds_exact
end RawTerm