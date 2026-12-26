import View
namespace Peanlib.PNatIntervalFintype
open Peanlib.PNatIntervalView Peanlib.Compare

theorem memMapWitness {α β:Type} (f:α→β) (l:List α) (y:β) (h:y∈l.map f) : ∃ x, x∈l ∧ f x=y := by
  induction l with
  | nil=>cases h
  | cons a l ih=>
    cases h with
    | head=>exact ⟨a,.head _,rfl⟩
    | tail _ h=>obtain ⟨x,hx,e⟩:=ih h; exact ⟨x,.tail _ hx,e⟩

theorem filterMem (l:List Nat) (x:Nat) (h:x∈filterPos l) : x∈l := by
  induction l with
  | nil=>cases h
  | cons y l ih=>
    change x∈(match decide (0<y) with | true=>y::filterPos l | false=>filterPos l) at h
    cases e : decide (0<y) with
    | false=>rw [e] at h; exact .tail _ (ih h)
    | true=>
      rw [e] at h
      cases h with
      | head=>exact .head _
      | tail _ h=>exact .tail _ (ih h)

theorem pListMem (start len:Nat) (x:Pos) (h:x∈pList start len) : x.val∈List.range' start len := by
  unfold pList at h
  obtain ⟨u,_hu,e⟩ := memMapWitness _ _ _ h
  have hv:=filterMem (List.range' start len) u.val u.property
  exact Eq.mp (congrArg (fun t:Nat=>t∈List.range' start len) (congrArg Subtype.val e)) hv

theorem rangeBounds (start len:Nat) (x:Nat) (h:x∈List.range' start len) : start≤x ∧ x<start+len := by
  induction len generalizing start with
  | zero=>cases h
  | succ len ih=>
    change x∈start::List.range' (start+1) len at h
    cases h with
    | head=>exact ⟨Nat.le_refl _,Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (Nat.lt_succ_self _)⟩
    | tail _ h=>
      obtain ⟨lo,hi⟩:=ih (start+1) h
      exact ⟨Nat.le_trans (Nat.le_succ _) lo,Eq.mp (congrArg (fun t:Nat=>x<t) ((Nat.succ_add start len).trans (Nat.add_succ start len).symm)) hi⟩

theorem stopBound (start stop:Nat) (x:Pos) (h:x∈pList start (stop-start)) : start≤x.val ∧ x.val<stop := by
  obtain ⟨lo,hi⟩:=rangeBounds start (stop-start) x.val (pListMem _ _ _ h)
  by_cases h:start≤stop
  · exact ⟨lo,Eq.mp (congrArg (fun t:Nat=>x.val<t) (addSub h)) hi⟩
  · rw [subZero (Nat.le_of_lt (Nat.lt_of_not_ge h)),Nat.add_zero] at hi
    exact False.elim (Nat.not_lt_of_ge lo hi)

def fCount (l:List Pos) (P:Pos→Prop) (h:∀ x∈l,P x) : Nat := (l.pmap (fun x hx=>(⟨x,hx⟩ : Subtype P)) h).length

theorem fCountLength (l:List Pos) (P:Pos→Prop) (h:∀ x∈l,P x) : fCount l P h=l.length := pmapLen _ _ _

def fIcc (a b:Pos) : Nat := fCount (pList a.val (b.val+1-a.val)) (fun x=>a.val≤x.val ∧ x.val≤b.val) (by
  intro x h; obtain ⟨lo,hi⟩:=stopBound a.val (b.val+1) x h; exact ⟨lo,Nat.le_of_lt_succ hi⟩)
def fIco (a b:Pos) : Nat := fCount (pList a.val (b.val-a.val)) (fun x=>a.val≤x.val ∧ x.val<b.val) (by
  intro x h; exact stopBound a.val b.val x h)
def fIoc (a b:Pos) : Nat := fCount (pList (a.val+1) (b.val-a.val)) (fun x=>a.val<x.val ∧ x.val≤b.val) (by
  intro x h; rw [←Nat.succ_sub_succ_eq_sub] at h
  obtain ⟨lo,hi⟩:=stopBound (a.val+1) (b.val+1) x h; exact ⟨lo,Nat.le_of_lt_succ hi⟩)
def fIoo (a b:Pos) : Nat := fCount (pList (a.val+1) (b.val-a.val-1)) (fun x=>a.val<x.val ∧ x.val<b.val) (by
  intro x h; exact stopBound (a.val+1) b.val x h)
def fUIcc (a b:Pos) : Nat := fCount (pList (Nat.min a.val b.val) (Nat.max a.val b.val+1-Nat.min a.val b.val)) (fun x=>Nat.min a.val b.val≤x.val ∧ x.val≤Nat.max a.val b.val) (by
  intro x h; obtain ⟨lo,hi⟩:=stopBound (Nat.min a.val b.val) (Nat.max a.val b.val+1) x h; exact ⟨lo,Nat.le_of_lt_succ hi⟩)
end Peanlib.PNatIntervalFintype
#print axioms Peanlib.PNatIntervalFintype.pListMem
#print axioms Peanlib.PNatIntervalFintype.rangeBounds
#print axioms Peanlib.PNatIntervalFintype.stopBound
#print axioms Peanlib.PNatIntervalFintype.fIcc
#print axioms Peanlib.PNatIntervalFintype.fIco
#print axioms Peanlib.PNatIntervalFintype.fIoc
#print axioms Peanlib.PNatIntervalFintype.fIoo
#print axioms Peanlib.PNatIntervalFintype.fUIcc

