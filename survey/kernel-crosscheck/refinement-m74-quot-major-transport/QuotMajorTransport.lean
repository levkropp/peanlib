import QuotMajorWhnf
namespace RustQuot
open Lean4Lean RustRec RustApp RustCore RustEval RustIota RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Walk the actual dependent application from left to right. Normalize only
the designated argument, at the type derived from the preceding arguments.
Every later argument is independently checked at the original substitution. -/
def normalizeAt (env : VEnv) (U : Nat) (Γ : List VExpr) (fuel : Nat) :
    Nat → VExpr → List VExpr → Option (List VExpr × VExpr)
  | 0,.forallE A B,a::rest => do
    let wh ← ctorWhnf env U Γ A fuel a
    let ty ← structuralWalk env U Γ (B.inst a) rest
    some (wh::rest,ty)
  | n+1,.forallE A B,a::rest => do
    let aty ← infer env U Γ a
    if aty≠A then none else
    let (bs,ty) ← normalizeAt env U Γ fuel n (B.inst a) rest
    some (a::bs,ty)
  | _,_,_ => none

theorem normalize_at_walk (env : VEnv) (U : Nat) (Γ : List VExpr) (fuel n : Nat)
    (f g ty : VExpr) (as bs : List VExpr) (out : VExpr)
    (h : normalizeAt env U Γ fuel n ty as=some (bs,out)) :
    EqAppWalk env U Γ f g ty as bs out := by
  induction n generalizing f g ty as bs with
  | zero =>
    cases ty <;> cases as <;> simp [normalizeAt,Option.bind_eq_some_iff] at h
    case forallE.cons A B a rest =>
      obtain ⟨wh,hw,t,ht,he,hout⟩:=h
      exact .cons (ctor_whnf_sound _ _ _ _ _ _ _ hw).1
        (same_args_eq_walk _ _ _ _ _ _ _ _ t)
  | succ n ih =>
    cases ty <;> cases as <;> simp [normalizeAt,Option.bind_eq_some_iff] at h
    case forallE.cons A B a rest =>
      obtain ⟨aty,ha,he,⟨tail,t⟩,hr,hbs,hout⟩:=h
      all_goals exact .cons (he ▸ infer_sound ha) (ih _ _ _ _ _ hr)

/-- Authenticate the head against the independently checked primitive
environment. Caller cannot choose a different head or a different major index. -/
def elimHead : QKind → List VLevel → Option VExpr
  | .lift,ls => some (.const `Quot.lift ls)
  | .ind,ls => some (.const `Quot.ind ls)
  | _,_ => none

def normalizeElim (U : Nat) (Γ : List VExpr) (fuel : Nat)
    (kind : QKind) (ls : List VLevel) (as : List VExpr) : Option (List VExpr × VExpr) := do
  let env := quotEnv
  let hd ← elimHead kind ls
  let ty ← infer env U Γ hd
  let (m,_) ← reducePlan kind
  normalizeAt env U Γ fuel m ty as

theorem normalize_elim_sound (U : Nat) (Γ : List VExpr) (fuel : Nat)
    (kind : QKind) (ls : List VLevel) (as bs : List VExpr) (out : VExpr)
    (h : normalizeElim U Γ fuel kind ls as=some (bs,out)) :
    ∃ hd, elimHead kind ls=some hd ∧
      quotEnv.IsDefEq U Γ (apps hd as) (apps hd bs) out := by
  change ((elimHead kind ls).bind fun hd => (infer quotEnv U Γ hd).bind fun ty => (reducePlan kind).bind fun p => normalizeAt quotEnv U Γ fuel p.1 ty as)=some (bs,out) at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨hd,hh,ty,ht,⟨m,i⟩,hm,hw⟩:=h
  exact ⟨hd,hh,eq_app_walk_sound _ _ _ _ _ _ _ _ _ (infer_sound ht)
      (normalize_at_walk _ _ _ _ _ _ _ _ _ _ _ hw)⟩

/-- The actual source position is the only argument changed. In particular
no respectfulness premise, earlier parameter, or trailing application is erased. -/
inductive OnlyMajor : Nat → List VExpr → List VExpr → Prop where
  | here (a wh : VExpr) (rest : List VExpr) : ctorShape wh=true →
      OnlyMajor 0 (a::rest) (wh::rest)
  | next {n as bs} (a : VExpr) : OnlyMajor n as bs →
      OnlyMajor (n+1) (a::as) (a::bs)

theorem only_major_exact (n : Nat) (as bs : List VExpr)
    (h : OnlyMajor n as bs) :
    ∃ a wh, as[n]?=some a ∧ bs=as.set n wh ∧ ctorShape wh=true := by
  induction h with
  | here a wh rest hs => exact ⟨a,wh,rfl,rfl,hs⟩
  | next a _ ih =>
    obtain ⟨x,wh,hx,hbs,hs⟩:=ih
    exact ⟨x,wh,hx,congrArg (List.cons a) hbs,hs⟩

theorem normalize_at_position (env : VEnv) (U : Nat) (Γ : List VExpr) (fuel n : Nat)
    (ty : VExpr) (as bs : List VExpr) (out : VExpr)
    (h : normalizeAt env U Γ fuel n ty as=some (bs,out)) : OnlyMajor n as bs := by
  induction n generalizing ty as bs with
  | zero =>
    cases ty <;> cases as <;> simp [normalizeAt,Option.bind_eq_some_iff] at h
    case forallE.cons A B a rest =>
      obtain ⟨wh,hw,t,ht,he,hout⟩:=h
      obtain ⟨_,l,al,rel,x,hx⟩ := ctor_whnf_sound _ _ _ _ _ _ _ hw
      apply OnlyMajor.here
      rw [hx]
      simp [ctorShape,rawSpine,apps]
  | succ n ih =>
    cases ty <;> cases as <;> simp [normalizeAt,Option.bind_eq_some_iff] at h
    case forallE.cons A B a rest =>
      obtain ⟨aty,ha,he,⟨tail,t⟩,hr,hbs,hout⟩:=h
      all_goals exact .next a (ih _ _ _ hr)

def coldLiftArgs := [b 5,b 4,b 3,b 2,b 1,nestedMajor]
def coldIndMajorType := apps (.const `Quot [u]) [b 4,b 3]
def coldIndMajor : VExpr := .app (.lam coldIndMajorType (b 0)) (apps (.const `Quot.mk [u]) [b 4,b 3,b 0])
def coldIndArgs := [b 4,b 3,b 2,b 1,coldIndMajor]
def coldIndResult : VExpr := .app (b 2) coldIndMajor

theorem lift_normalize_elim : normalizeElim 2 liftCtx 2 .lift [u,v] coldLiftArgs=some (liftArgs,liftResult) := by decide
theorem ind_normalize_elim : normalizeElim 1 indCtx 1 .ind [u] coldIndArgs=some (indArgs,coldIndResult) := by decide
theorem rejected_elim_fuel : normalizeElim 2 liftCtx 1 .lift [u,v] coldLiftArgs=none := by decide
theorem rejected_elim_kind : normalizeElim 2 liftCtx 2 .ctor [u] coldLiftArgs=none := by decide

theorem normalize_elim_position (U : Nat) (Γ : List VExpr) (fuel : Nat)
    (kind : QKind) (ls : List VLevel) (as bs : List VExpr) (out : VExpr)
    (h : normalizeElim U Γ fuel kind ls as=some (bs,out)) :
    ∃ m i a wh, reducePlan kind=some (m,i) ∧ as[m]?=some a ∧ bs=as.set m wh ∧ ctorShape wh=true := by
  change ((elimHead kind ls).bind fun hd => (infer quotEnv U Γ hd).bind fun ty => (reducePlan kind).bind fun p => normalizeAt quotEnv U Γ fuel p.1 ty as)=some (bs,out) at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨hd,hh,ty,ht,⟨m,i⟩,hm,hw⟩:=h
  obtain ⟨a,wh,ha,hbs,hs⟩:=only_major_exact _ _ _ (normalize_at_position _ _ _ _ _ _ _ _ _ hw)
  exact ⟨m,i,a,wh,hm,ha,hbs,hs⟩

theorem normalized_then_primitive (U : Nat) (Γ : List VExpr) (fuel : Nat)
    (kind : QKind) (ls : List VLevel) (as bs : List VExpr) (A B hd result : VExpr)
    (level : VLevel)
    (norm : normalizeElim U Γ fuel kind ls as=some (bs,A))
    (head : elimHead kind ls=some hd)
    (selected : sourceQuotReduce kind bs=some result)
    (primitive : quotEnv.IsDefEq U Γ (apps hd bs) result B)
    (resultType : quotEnv.IsDefEq U Γ B A (.sort level)) :
    sourceQuotReduce kind bs=some result ∧
    quotEnv.IsDefEq U Γ (apps hd as) result A := by
  obtain ⟨h,hh,he⟩:=normalize_elim_sound _ _ _ _ _ _ _ _ norm
  rw [head] at hh
  cases hh
  exact ⟨selected,.trans he (.defeqDF resultType primitive)⟩

theorem actual_cold_lift_eq : quotEnv.IsDefEq 2 liftCtx
    (apps (.const `Quot.lift [u,v]) coldLiftArgs) liftRhs liftResult := by
  obtain ⟨h,hh,he⟩:=normalize_elim_sound _ _ _ _ _ _ _ _ lift_normalize_elim
  have hh' : h=.const `Quot.lift [u,v] := by simpa [elimHead] using hh.symm
  subst h
  exact .trans he actual_quot_lift_eq

theorem actual_ind_motive_infer : infer quotEnv 1 indCtx (b 2)=some (.forallE coldIndMajorType prop) := by decide
theorem actual_ind_major_norm : ctorWhnf quotEnv 1 indCtx coldIndMajorType 1 coldIndMajor=
    some (apps (.const `Quot.mk [u]) [b 4,b 3,b 0]) := by decide

theorem actual_ind_result_type_transport :
    quotEnv.IsDefEq 1 indCtx indResult coldIndResult (.sort .zero) := by
  have hm := (ctor_whnf_sound _ _ _ _ _ _ _ actual_ind_major_norm).1
  have hf := infer_sound actual_ind_motive_infer
  exact .appDF hf (.symm hm)

theorem actual_cold_ind_eq : quotEnv.IsDefEq 1 indCtx
    (apps (.const `Quot.ind [u]) coldIndArgs) indRhs coldIndResult := by
  exact (normalized_then_primitive _ _ _ _ _ _ _ _ _ _ _ _ ind_normalize_elim
    rfl actual_quot_ind_reduce actual_quot_ind_eq actual_ind_result_type_transport).2

#print axioms normalize_elim_position
#print axioms normalized_then_primitive
#print axioms actual_cold_lift_eq
#print axioms actual_ind_motive_infer
#print axioms actual_ind_major_norm
#print axioms actual_ind_result_type_transport
#print axioms actual_cold_ind_eq

#print axioms only_major_exact
#print axioms normalize_at_position
#print axioms lift_normalize_elim
#print axioms ind_normalize_elim
#print axioms rejected_elim_fuel
#print axioms rejected_elim_kind

#print axioms normalize_at_walk
#print axioms normalize_elim_sound
end RustQuot
