import FastNativeEnvelope
open Lean WholeSource
namespace FrameTrie
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option backward.match.sparseCases false
abbrev Key := List Bool

inductive Store where
 | empty
 | branch (slot : Option Frame) (left right : Store)
def read : Key → Store → Option Frame
 | _, .empty=>none
 | [],.branch x _ _=>x
 | false::k,.branch _ l _=>read k l
 | true::k,.branch _ _ r=>read k r
def put : Key → Store → Frame → Store
 | [],.empty,x=>.branch (some x) .empty .empty
 | [],.branch _ l r,x=>.branch (some x) l r
 | false::k,.empty,x=>.branch none (put k .empty x) .empty
 | true::k,.empty,x=>.branch none .empty (put k .empty x)
 | false::k,.branch v l r,x=>.branch v (put k l x) r
 | true::k,.branch v l r,x=>.branch v l (put k r x)
theorem read_empty (k : Key) : read k .empty=none := by cases k <;> rfl
theorem put_here (t : Store) (k : Key) (x : Frame) : read k (put k t x)=some x := by
 induction k generalizing t with
 | nil=>cases t <;> rfl
 | cons b ks ih=>cases t <;> cases b <;> exact ih _
theorem put_other (t : Store) (k q : Key) (x : Frame) (h:k≠q) :
 read q (put k t x)=read q t := by
 induction k generalizing t q with
 | nil =>
   cases q with
   | nil=>exact False.elim (h rfl)
   | cons b qs=>
     cases t with
     | empty=>cases b <;> exact read_empty qs
     | branch v l r=>cases b <;> rfl
 | cons b ks ih=>
   cases q with
   | nil=>cases t <;> cases b <;> rfl
   | cons c qs=>
     cases b <;> cases c
     · have ne:ks≠qs:=fun e=>h (congrArg (List.cons false) e)
       cases t with
       | empty=>exact (ih .empty qs ne).trans (read_empty qs)
       | branch v l r=>exact ih l qs ne
     · cases t with
       | empty=>exact read_empty qs
       | branch v l r=>rfl
     · cases t with
       | empty=>exact read_empty qs
       | branch v l r=>rfl
     · have ne:ks≠qs:=fun e=>h (congrArg (List.cons true) e)
       cases t with
       | empty=>exact (ih .empty qs ne).trans (read_empty qs)
       | branch v l r=>exact ih r qs ne

/-- Fixed bit-depth. Soundness does not assume injectivity: collision with
an occupied slot rejects before publication, and readback checks raw ID. -/
def key (i : Nat) : Key := (List.range 16).map fun j=> i.testBit j
def get (t : Store) (id : Nat) : Option Frame := do
 let f ← read (key id) t
 if f.id==id then some f else none
def Consistent (t : Store) (p : List Frame) : Prop :=
 ∀ i,get t i=ClosedEnvelope.prior p i

theorem empty_consistent : Consistent .empty [] := by
 intro i
 simp [get,read_empty,ClosedEnvelope.prior]

theorem publish_consistent (t : Store) (p : List Frame) (f : Frame)
 (h : Consistent t p) (slot : read (key f.id) t=none) :
 Consistent (put (key f.id) t f) (f::p) := by
 intro i
 by_cases hi:i=f.id
 · subst i
   simp [get,put_here,ClosedEnvelope.prior]
 · have hf : f.id≠i := Ne.symm hi
   by_cases hk:key i=key f.id
   · have old : get t i=none := by simp [get,hk,slot]
     have earlier := (h i).symm.trans old
     simp [get,hk,put_here,ClosedEnvelope.prior,beq_iff_eq,hf]
     exact earlier.symm
   · have ne : key f.id≠key i := Ne.symm hk
     simp [get,put_other t _ _ f ne,ClosedEnvelope.prior,beq_iff_eq,hf]
     simpa [get,ClosedEnvelope.prior,beq_iff_eq] using h i

def fold (limit : Nat) : List Frame → Store → Option Store
 | [],t=>some t
 | f::fs,t=>
   if f.id != 0 && f.id < limit && (read (key f.id) t).isNone &&
       FastNativeEnvelope.checkWith (get t) f then
     fold limit fs (put (key f.id) t f)
   else none

theorem fold_sound (limit : Nat) (fs : List Frame) (t : Store) (p : List Frame)
 (hc : Consistent t p) {u : Store} (h : fold limit fs t=some u) :
 FastNativeEnvelope.RefOK p fs ∧ Consistent u (fs.reverse ++ p) := by
 induction fs generalizing t p with
 | nil=>simp [fold] at h;subst u;exact ⟨True.intro,hc⟩
 | cons f fs ih=>
   unfold fold at h
   split at h
   · rename_i guard
     have hs : (((f.id != 0 ∧ f.id < limit) ∧ (read (key f.id) t).isNone=true) ∧
         FastNativeEnvelope.checkWith (get t) f=true) := by
       simpa [Bool.and_eq_true] using guard
     have slot : read (key f.id) t=none := Option.isNone_iff_eq_none.mp hs.1.2
     have hr : ClosedEnvelope.check p f=true := by
       rw [←FastNativeEnvelope.reference_eq]
       have same : get t=ClosedEnvelope.prior p := funext hc
       rw [←same]; exact hs.2
     have both := ih _ (f::p) (publish_consistent t p f hc slot) h
     exact ⟨⟨hr,both.1⟩,by simpa [List.reverse_cons,List.append_assoc] using both.2⟩
   · simp at h

def run (fs : List Frame) : Option Store :=
 fold (fs.length+1) fs .empty

theorem run_sound {fs t} (h : run fs=some t) :
 FastNativeEnvelope.RefOK [] fs ∧ Consistent t fs.reverse := by
 have both := fold_sound (fs.length+1) fs .empty [] empty_consistent h
 simpa using both

#print axioms put_here
#print axioms put_other
#print axioms publish_consistent
#print axioms fold_sound
#print axioms run_sound
end FrameTrie
