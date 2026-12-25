import NativeEval
open Lean4Lean CompactDependent NativeEval
namespace RawReadback

inductive Node where
  | sort (l:VLevel)
  | constant (n:Name) (ls:List VLevel)
  | small (lo hi:Nat)
  | large (n:Nat)
  | app (head:Nat) (total:Nat) (prev:Option Nat) (own:List Nat)
deriving DecidableEq

structure Row where
  id : Nat
  closed : Bool
  node : Node
deriving DecidableEq

structure View where
  expr : RExpr
  spine : Option (Nat×Nat)
deriving DecidableEq

def ownArgs (n:Nat) : Nat := (n-1)%NativeSource.spinePart+1

def operands (prior:Array View) (xs:List Nat) : Option (List RExpr) :=
  xs.mapM fun i => (prior[i]?).map View.expr

/-- Checked raw value view of the source's short/segmented App representation.
A predecessor must name the same head and exactly a whole number of chunks.
Every index is an earlier published value in the immutable prior array. -/
def derive (prior:Array View) (n:Node) : Option View := do
  match n with
  | .sort l=>return ⟨.sort l,none⟩
  | .constant c ls=>return ⟨.const c ls,none⟩
  | .small lo hi =>
    if lo<2^32 ∧ hi<2^32 then return ⟨.nat (unpackSmall (lo,hi)),none⟩ else none
  | .large n =>
    if n≥2^64 then return ⟨.nat n,none⟩ else none
  | .app head total prev own =>
    if 0<total ∧ own.length=ownArgs total then
      let h ← prior[head]?
      let xs ← operands prior own
      match prev with
      | none => if total≤NativeSource.spinePart then return ⟨applyArgs h.expr xs,some (head,total)⟩ else none
      | some j =>
        if total>NativeSource.spinePart then
          let p ← prior[j]?
          match p.spine with
          | some (h',k) =>
            if head=h' ∧ k+own.length=total ∧ k%NativeSource.spinePart=0 then
              return ⟨applyArgs p.expr xs,some (head,total)⟩
            else none
          | none=>none
        else none
    else none

def append (prior:Array View) (row:Row) : Option (Array View) := do
  if row.id=prior.size ∧ row.closed=true then
    return prior.push (← derive prior row.node)
  else none

def decode : List Row → Array View → Option (Array View)
  | [],p=>some p
  | r::rs,p=> do decode rs (← append p r)

theorem operands_exact (prior:Array View) (ids:List Nat) (es:List RExpr)
    (h:operands prior ids=some es) :
    List.Forall₂ (fun i e => ∃ v,prior[i]?=some v ∧ v.expr=e) ids es := by
  induction ids generalizing es with
  | nil =>
    simp [operands] at h
    subst es
    exact .nil
  | cons i is ih =>
    cases hi:prior[i]? with
    | none => simp [operands,hi] at h
    | some v =>
      cases hr:operands prior is with
      | none=>simp [operands,hi,List.mapM_cons] at h; rw [operands] at hr; simp [hr] at h
      | some xs =>
        have hr' : List.mapM (fun i => (prior[i]?).map View.expr) is = some xs := hr
        simp [operands,hi,List.mapM_cons,hr'] at h
        subst es
        exact .cons ⟨v,hi,rfl⟩ (ih xs hr)

theorem app_short_exact (p:Array View) (head total:Nat) (own:List Nat) (v:View)
    (h:derive p (.app head total none own)=some v) :
    ∃ h xs, p[head]?=some h ∧ operands p own=some xs ∧
      0<total ∧ total≤NativeSource.spinePart ∧ own.length=ownArgs total ∧
      v.expr=applyArgs h.expr xs ∧ v.spine=some (head,total) := by
  simp only [derive] at h
  split at h
  next hp =>
    cases hh:p[head]? with
    | none=>simp [hh] at h
    | some hv =>
      simp only [hh] at h
      cases hx:operands p own with
      | none=>simp [hx] at h
      | some xs =>
        simp only [hx] at h
        split at h
        next ht =>
          simp at h
          subst v
          exact ⟨hv,xs,rfl,rfl,hp.1,ht,hp.2,rfl,rfl⟩
        next ht=>simp at h
  next hp=>simp at h

theorem app_long_exact (p:Array View) (head total j:Nat) (own:List Nat) (v:View)
    (h:derive p (.app head total (some j) own)=some v) :
    ∃ h prev xs k, p[head]?=some h ∧ p[j]?=some prev ∧
      operands p own=some xs ∧ 0<total ∧ total>NativeSource.spinePart ∧ own.length=ownArgs total ∧
      prev.spine=some (head,k) ∧ k+own.length=total ∧ k%NativeSource.spinePart=0 ∧
      v.expr=applyArgs prev.expr xs ∧ v.spine=some (head,total) := by
  simp only [derive] at h
  split at h
  next hp =>
    cases hh:p[head]? with
    | none=>simp [hh] at h
    | some hv =>
      simp only [hh] at h
      cases hx:operands p own with
      | none=>simp [hx] at h
      | some xs =>
        simp only [hx] at h
        split at h
        next ht =>
          cases hj:p[j]? with
          | none=>simp [hj] at h
          | some pr =>
            simp only [hj] at h
            cases hs:pr.spine with
            | none=>simp [hs] at h
            | some s =>
              rcases s with ⟨head',k⟩
              by_cases hk:head=head' ∧ k+own.length=total ∧ k%NativeSource.spinePart=0
              · simp [hs,hk] at h
                subst v
                exact ⟨hv,pr,xs,k,rfl,rfl,rfl,hp.1,ht,hp.2,by rw [hs, hk.1],hk.2.1,hk.2.2,rfl,by simp [hk.1]⟩
              · simp [hs,hk] at h
        next ht=>simp at h
  next hp=>simp at h

theorem append_exact (p q:Array View) (r:Row) (h:append p r=some q) :
    r.id=p.size ∧ r.closed=true ∧ ∃ v,derive p r.node=some v ∧ q=p.push v := by
  unfold append at h
  split at h
  next hp =>
    cases hd:derive p r.node with
    | none=>simp [hd] at h
    | some v =>
      simp [hd] at h
      exact ⟨hp.1,hp.2,v,rfl,h.symm⟩
  next hp=>simp at h

#print axioms operands_exact
#print axioms app_short_exact
#print axioms app_long_exact
#print axioms append_exact
end RawReadback