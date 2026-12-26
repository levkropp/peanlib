import ClosedEnvelope
open Lean WholeSource
namespace FastNativeEnvelope
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev Index := Array (Option Frame)
def get (xs : Index) (i : Nat) : Option Frame := xs[i]?.join

def childrenWith (read : Nat → Option Frame) (f : Frame) : Option (List Frame) := do
 let xs ← f.children.mapM read
 if xs.all (fun q=>q.parent==f.id) then some xs else none
def memoWith (read : Nat → Option Frame) (f : Frame) : Bool :=
 match f.memo with
 | none => false
 | some i => match read i with
   | none=>false
   | some q=>q.mode==.E && q.result==1 &&
      ((q.left==f.left && q.right==f.right) || (q.left==f.right && q.right==f.left))

/-- Same M37 structural envelope, abstracted over prior frame lookup.
A native conversion success remains a trace observation, not proof evidence. -/
def checkWith (read : Nat → Option Frame) (f : Frame) : Bool :=
 if (read f.id).isSome then false else
 match childrenWith read f with
 | none => false
 | some cs =>
   if ClosedEnvelope.failed f then f.marker=="failed_probe" else
   match f.mode with
   | .T => f.marker=="type-node" || f.marker=="type-cache"
   | .A => f.marker=="argument" && f.result==1 &&
     (match cs with
      | [q]=>ClosedEnvelope.typeChild q f && f.actualType==f.right
      | [q,e]=>ClosedEnvelope.typeChild q f && f.actualType != f.right &&
          ClosedEnvelope.pair e .E f.actualType f.right
      | _=>false)
   | .E => f.result==1 &&
     (if f.marker=="identity" then f.left==f.right && cs.isEmpty && f.memo.isNone
      else if f.marker=="memo" then cs.isEmpty && memoWith read f
      else if f.marker=="core" then
        (match cs with | [q]=>ClosedEnvelope.pair q .C f.left f.right | _=>false)
      else false)
   | .C => f.result==1 && ["app","lazy","reduce","quick","proj"].contains f.marker

theorem reference_eq (p : List Frame) (f : Frame) :
 checkWith (ClosedEnvelope.prior p) f = ClosedEnvelope.check p f := by
 rfl

def Consistent (xs : Index) (p : List Frame) : Prop :=
 ∀ i, get xs i = ClosedEnvelope.prior p i

theorem empty_consistent (n : Nat) : Consistent (Array.replicate n none) [] := by
 intro i
 simp [get,ClosedEnvelope.prior,Array.getElem?_replicate]
 split <;> rfl

theorem publish_consistent (xs : Index) (p : List Frame) (f : Frame)
 (h : Consistent xs p) (hi : f.id < xs.size) :
 Consistent (xs.setIfInBounds f.id (some f)) (f::p) := by
 intro i
 by_cases eq : f.id=i
 · subst i
   simp [get,hi,ClosedEnvelope.prior]
 · simp [get,eq,ClosedEnvelope.prior,beq_iff_eq]
   exact h i

def RefOK : List Frame → List Frame → Prop
 | _, [] => True
 | p, f::fs => ClosedEnvelope.check p f=true ∧ RefOK (f::p) fs

/-- Bounded dense frame IDs. No frame is published until it has passed
exact prior structural checks. Zero is reserved for a root-parent sentinel. -/
def fold : List Frame → Index → Option Index
 | [], xs => some xs
 | f::fs, xs =>
   if f.id != 0 && f.id < xs.size && checkWith (get xs) f then
     fold fs (xs.setIfInBounds f.id (some f))
   else none

theorem fold_sound (fs : List Frame) (xs : Index) (p : List Frame)
 (hc : Consistent xs p) {ys : Index} (h : fold fs xs = some ys) :
 RefOK p fs ∧ Consistent ys (fs.reverse ++ p) := by
 induction fs generalizing xs p with
 | nil =>
   simp [fold] at h
   subst ys
   exact ⟨True.intro,hc⟩
 | cons f fs ih =>
   simp only [fold] at h
   split at h
   · rename_i guard
     have hs : (f.id != 0 ∧ f.id < xs.size) ∧ checkWith (get xs) f=true := by
       simpa [Bool.and_eq_true] using guard
     have hr : ClosedEnvelope.check p f=true := by
       rw [← reference_eq]
       have hfun : get xs = ClosedEnvelope.prior p := funext hc
       rw [← hfun]
       exact hs.2
     have hp := publish_consistent xs p f hc hs.1.2
     have both := ih _ (f::p) hp h
     exact ⟨⟨hr,both.1⟩,by simpa [List.reverse_cons,List.append_assoc] using both.2⟩
   · simp at h

def run (fs : List Frame) : Option Index :=
 fold fs (Array.replicate (fs.length+1) none)

theorem run_sound {fs : List Frame} {xs : Index} (h : run fs = some xs) :
 RefOK [] fs ∧ Consistent xs fs.reverse := by
 have both := fold_sound fs (Array.replicate (fs.length+1) none) [] (empty_consistent _) h
 simpa using both

def rootOK (xs : Index) (fs : List Frame) (d : Target) : Bool :=
 let roots := fs.filter (fun f=>f.parent==0)
 roots.length==2 && d.headerId != d.valueId &&
 roots.any (fun f=>f.id==d.headerId) && roots.any (fun f=>f.id==d.valueId) &&
 fs.all (fun f=>if f.parent==0 then true else
   match get xs f.parent with
   | none=>false
   | some q=>q.children.contains f.id) &&
 (match get xs d.headerId, get xs d.valueId with
  | some h,some v => h.mode==.T && h.left==d.typeVal && h.result==d.typeSort &&
      v.mode==.T && v.left==d.valueVal && v.result==d.inferred && d.inferred==d.typeVal
  | _,_ => false)

#print axioms reference_eq
#print axioms empty_consistent
#print axioms publish_consistent
#print axioms fold_sound
#print axioms run_sound
end FastNativeEnvelope
