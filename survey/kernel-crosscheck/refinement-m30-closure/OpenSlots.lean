import CompactNat
open Lean4Lean CompactDependent
namespace OpenSlots

/-- A native environment readback keeps one entry per actual logical slot.
Unread placeholders are None, not an arbitrary expression. An attempted
read of such a slot fails closed. Values are compact RExpr in one outer
de Bruijn scope (free runtime local IDs have already been mapped there). -/
abbrev Slots := List (Option RExpr)

def read (xs:Slots) (i:Nat) : Option RExpr := xs[i]?.join

def liftSlots (xs:Slots) : Slots :=
  some (.bvar 0)::xs.map (Option.map fun e=>liftN 1 e 0)

def substSlots : RExpr→Slots→Option RExpr
  | .bvar i,xs=>read xs i
  | .sort l,_=>some (.sort l)
  | .const c us,_=>some (.const c us)
  | .nat n,_=>some (.nat n)
  | .app f a,xs=>do return .app (←substSlots f xs) (←substSlots a xs)
  | .lam A b,xs=>do return .lam (←substSlots A xs) (←substSlots b (liftSlots xs))
  | .pi A b,xs=>do return .pi (←substSlots A xs) (←substSlots b (liftSlots xs))

def Consistent (xs:Slots) (σ:VExpr.Subst) : Prop :=
  ∀ i e,read xs i=some e→σ i=erase e

def total (xs:Slots) : VExpr.Subst :=
  fun i=>match read xs i with | some v=>erase v | none=>.bvar i

theorem total_consistent (xs:Slots) : Consistent xs (total xs) := by
  intro i e h
  simp [total,h]

theorem read_cons_zero (x:Option RExpr) (xs:Slots) :
    read (x::xs) 0=x := rfl
theorem read_cons_succ (x:Option RExpr) (xs:Slots) (i:Nat) :
    read (x::xs) (i+1)=read xs i := rfl

theorem read_lift_succ (xs:Slots) (i:Nat) :
    read (liftSlots xs) (i+1)=(read xs i).map (fun e=>liftN 1 e 0) := by
  simp only [liftSlots,read,List.getElem?_cons_succ,List.getElem?_map]
  cases h:xs[i]? with
  | none=>rfl
  | some o=>cases o <;> rfl

theorem lift_consistent (xs:Slots) (σ:VExpr.Subst) (h:Consistent xs σ) :
    Consistent (liftSlots xs) σ.lift := by
  intro i e he
  cases i with
  | zero =>
    simp [liftSlots,read] at he
    subst e
    rfl
  | succ i =>
    rw [read_lift_succ] at he
    cases hr:read xs i with
    | none=>simp [hr] at he
    | some v=>
      simp [hr] at he
      subst e
      simp [VExpr.Subst.lift,h i v hr,erase_lift]

theorem nat_subst (n:Nat) (σ:VExpr.Subst) : (natSem n).subst σ=natSem n := by
  induction n <;> simp [natSem, *]

/-- Executable partial simultaneous substitution respects the independent
declarative capture-avoiding substitution exactly. Missing/unread slots have
no semantic authority; they cannot contribute to a successful result. -/
theorem substSlots_sound (e: RExpr) (xs:Slots) (σ:VExpr.Subst) (r:RExpr)
    (hc:Consistent xs σ) (h:substSlots e xs=some r) :
    erase r=(erase e).subst σ := by
  induction e generalizing xs σ r with
  | bvar i=>exact (hc i r h).symm
  | sort l=>simp [substSlots] at h; subst r; rfl
  | const c ls=>simp [substSlots] at h; subst r; rfl
  | nat n=>simp [substSlots] at h; subst r; exact (nat_subst n σ).symm
  | app f a ihf iha=>
    cases hf:substSlots f xs with
    | none=>simp [substSlots,hf] at h
    | some fv=>
      cases ha:substSlots a xs with
      | none=>simp [substSlots,hf,ha] at h
      | some av=>
        simp [substSlots,hf,ha] at h; subst r
        simp [erase,ihf xs σ fv hc hf,iha xs σ av hc ha]
  | lam A b ihA ihb=>
    cases hA:substSlots A xs with
    | none=>simp [substSlots,hA] at h
    | some Av=>
      cases hb:substSlots b (liftSlots xs) with
      | none=>simp [substSlots,hA,hb] at h
      | some bv=>
        simp [substSlots,hA,hb] at h; subst r
        simp [erase,VExpr.subst,ihA xs σ Av hc hA,ihb (liftSlots xs) σ.lift bv (lift_consistent xs σ hc) hb]
  | pi A b ihA ihb=>
    cases hA:substSlots A xs with
    | none=>simp [substSlots,hA] at h
    | some Av=>
      cases hb:substSlots b (liftSlots xs) with
      | none=>simp [substSlots,hA,hb] at h
      | some bv=>
        simp [substSlots,hA,hb] at h; subst r
        simp [erase,VExpr.subst,ihA xs σ Av hc hA,ihb (liftSlots xs) σ.lift bv (lift_consistent xs σ hc) hb]

theorem read_semantic (xs:Slots) (i:Nat) (v:RExpr) (h:read xs i=some v) :
    erase v=(erase (.bvar i)).subst (total xs) :=
  substSlots_sound (.bvar i) xs (total xs) v (total_consistent xs) h

theorem total_cons (x:RExpr) (xs:Slots) :
    Consistent (some x::xs) ((total xs).cons (erase x)) := by
  intro i e he
  cases i with
  | zero=>simp [read] at he; subst e; rfl
  | succ i=>exact total_consistent xs i e he

/-- Source inst_miss pushes exactly the argument into the kept closure
environment and evaluates its original body. This is capture-avoiding
dependent instantiation, not a nondependent codomain approximation. -/
theorem body_instantiation (body:RExpr) (ls:List VLevel) (xs:Slots) (x out:RExpr)
    (h:substSlots (instL ls body) (some x::xs)=some out) :
    erase out=(((erase body).instL ls).subst (total xs).lift).inst (erase x) := by
  rw [VExpr.inst_lift_cons,←erase_instL]
  exact substSlots_sound _ _ _ _ (total_cons x xs) h

#print axioms total_consistent
#print axioms read_lift_succ
#print axioms lift_consistent
#print axioms nat_subst
#print axioms substSlots_sound
#print axioms read_semantic
#print axioms total_cons
#print axioms body_instantiation
end OpenSlots