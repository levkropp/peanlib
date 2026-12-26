import ClosedTraceSource
open Lean WholeSource
namespace ClosedEnvelope

def prior (p:List Frame) (id:Nat) : Option Frame := p.find? (fun f=>f.id==id)

def failed (f:Frame) : Bool := (f.mode==.E || f.mode==.C) && f.result==0

def childList (p:List Frame) (f:Frame) : Option (List Frame) :=
 f.children.mapM (prior p)

def checkedChildren (p:List Frame) (f:Frame) : Option (List Frame) := do
 let xs←childList p f
 if xs.all (fun q=>q.parent==f.id) then some xs else none

def memoOK (p:List Frame) (f:Frame) : Bool :=
 match f.memo with
 | none=>false
 | some i=>match prior p i with
   | none=>false
   | some q=>q.mode==.E && q.result==1 &&
      ((q.left==f.left && q.right==f.right) || (q.left==f.right && q.right==f.left))

def pair (q:Frame) (m:Mode) (l r:Nat) : Bool :=
 q.mode==m && q.result==1 && q.left==l && q.right==r

def typeChild (q f:Frame) : Bool :=
 q.mode==.T && q.left==f.left && q.result==f.actualType

/-- Pure reusable source acceptance envelope, corresponding to the actual
closed verifier structural precheck. Failed probes are allowed as trace
observations only, not equality witnesses. -/
def check (p:List Frame) (f:Frame) : Bool :=
 if (prior p f.id).isSome then false else
 match checkedChildren p f with
 | none=>false
 | some cs=>
   if failed f then f.marker=="failed_probe" else
   match f.mode with
   | .T => f.marker=="type-node" || f.marker=="type-cache"
   | .A => f.marker=="argument" && f.result==1 &&
     (match cs with
      | [q]=>typeChild q f && f.actualType==f.right
      | [q,e]=>typeChild q f && f.actualType != f.right && pair e .E f.actualType f.right
      | _=>false)
   | .E => f.result==1 &&
     (if f.marker=="identity" then f.left==f.right && cs.isEmpty && f.memo.isNone
      else if f.marker=="memo" then cs.isEmpty && memoOK p f
      else if f.marker=="core" then
        (match cs with | [q]=>pair q .C f.left f.right | _=>false)
      else false)
   | .C => f.result==1 && ["app","lazy","reduce","quick","proj"].contains f.marker

def proofCount (f:Frame) : Nat := if failed f then 0 else if f.mode=.A then 2 else 1

def proofNamesOK (f:Frame) (ns:List Name) : Bool := ns.length==proofCount f

theorem failed_no_proof (f:Frame) (ns:List Name)
    (hf:failed f=true) (h:proofNamesOK f ns=true) : ns=[] := by
  simpa [proofNamesOK,proofCount,hf] using h

theorem prior_id (p:List Frame) (i:Nat) (q:Frame)
    (h:prior p i=some q) : q∈p ∧ q.id=i := by
  exact ⟨List.mem_of_find?_eq_some h,by simpa using List.find?_some h⟩

theorem memo_success (p:List Frame) (f:Frame) (h:memoOK p f=true) :
    ∃ i q, f.memo=some i ∧ prior p i=some q ∧ q∈p ∧ q.id=i ∧
      q.mode=.E ∧ q.result=1 ∧ ((q.left=f.left ∧ q.right=f.right) ∨ (q.left=f.right ∧ q.right=f.left)) := by
  unfold memoOK at h
  cases hm:f.memo with
  | none=>simp [hm] at h
  | some i=>
    cases hp:prior p i with
    | none=>simp [hm,hp] at h
    | some q=>
      simp [hm,hp,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
      have hi:=prior_id p i q hp
      exact ⟨i,q,rfl,hp,hi.1,hi.2,h.1.1,h.1.2,h.2⟩

theorem check_memo_success (p:List Frame) (f:Frame)
    (h:check p f=true) (hm:f.mode=.E) (hr:f.result=1) (hk:f.marker="memo") :
    ∃ i q, f.memo=some i ∧ prior p i=some q ∧ q∈p ∧ q.id=i ∧
      q.mode=.E ∧ q.result=1 ∧ ((q.left=f.left ∧ q.right=f.right) ∨ (q.left=f.right ∧ q.right=f.left)) := by
  have hf:failed f=false:=by simp [failed,hm,hr]
  unfold check at h
  split at h
  · simp at h
  · cases hh:checkedChildren p f with
    | none=>simp [hh] at h
    | some cs=>
      simp [hh,hf,hm,hr,hk] at h
      exact memo_success p f h.2

#print axioms failed_no_proof
#print axioms prior_id
#print axioms memo_success
#print axioms check_memo_success

theorem priorMap_exact (p:List Frame) (ids:List Nat) (xs:List Frame)
    (h:ids.mapM (prior p)=some xs) :
    xs.map Frame.id=ids ∧ ∀ x∈xs,x∈p := by
  induction ids generalizing xs with
  | nil=>simp at h;subst xs;simp
  | cons i ids ih=>
    cases hp:prior p i with
    | none=>simp [hp] at h
    | some a=>
      cases ht:ids.mapM (prior p) with
      | none=>simp [hp,ht] at h
      | some tail=>
        simp [hp,ht] at h
        subst xs
        have hi:=prior_id p i a hp
        have hs:=ih tail ht
        constructor
        · simp [hi.2,hs.1]
        · intro x hx
          rcases List.mem_cons.mp hx with he|he
          · subst x;exact hi.1
          · exact hs.2 x he

theorem checkedChildren_exact (p:List Frame) (f:Frame) (xs:List Frame)
    (h:checkedChildren p f=some xs) :
    xs.map Frame.id=f.children ∧ ∀ x∈xs,x∈p ∧ x.parent=f.id := by
  unfold checkedChildren childList at h
  cases hc:f.children.mapM (prior p) with
  | none=>simp [hc] at h
  | some ls=>
    simp [hc] at h
    obtain ⟨ha,hx⟩:=h
    subst xs
    have hs:=priorMap_exact p f.children ls hc
    exact ⟨hs.1,fun x hx=>⟨hs.2 x hx,ha x hx⟩⟩

theorem accepted_header (p:List Frame) (f:Frame) (h:check p f=true) :
    prior p f.id=none ∧ ∃ xs, checkedChildren p f=some xs ∧ xs.map Frame.id=f.children ∧
      ∀ x∈xs,x∈p ∧ x.parent=f.id := by
  unfold check at h
  cases hp:prior p f.id with
  | some q=>simp [hp] at h
  | none=>
    cases hc:checkedChildren p f with
    | none=>simp [hp,hc] at h
    | some xs=>exact ⟨rfl,xs,rfl,checkedChildren_exact p f xs hc⟩

#print axioms priorMap_exact
#print axioms checkedChildren_exact
#print axioms accepted_header

end ClosedEnvelope