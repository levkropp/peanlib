import QuotMajorTransport
namespace RustQuot
open Lean4Lean RustRec RustApp RustCore RustEval RustIota RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def schemaFor : QKind → Option VDefEq
  | .lift => some liftSchema
  | .ind => some indSchema
  | _ => none

theorem schema_for_member (k : QKind) (df : VDefEq) (h : schemaFor k=some df) :
    df∈[liftSchema,indSchema] := by
  cases k <;> simp [schemaFor] at h <;> simp [←h]

/-- Exact source index chooses the representative of the saturated constructor.
No user-supplied equality or schema instantiation is trusted. -/
def representativeArgs (kind : QKind) (as : List VExpr) :
    Option (List VExpr × List VExpr) := do
  let (m,_) ← reducePlan kind
  let major ← as[m]?
  match (rawSpine major).1,(rawSpine major).2.reverse with
  | .const `Quot.mk [_],[_,_,a] => some (as.take m ++ [a],as.drop (m+1))
  | _,_ => none

/-- Typed source reduction after major normalization. Exact pinned rule
schema, independent beta checks, source-selected output, and every surplus
argument are checked. Result type is the original normalized-spine type. -/
def checkedPrimitive (U : Nat) (Γ : List VExpr) (kind : QKind)
    (ls : List VLevel) (as : List VExpr) : Option (VExpr × VExpr) := do
  let hd ← elimHead kind ls
  let df ← schemaFor kind
  let (params,tail) ← representativeArgs kind as
  if ls.length=df.uvars then do
   if ls.all (fun l => decide (l.WF U)) then do
    let base ← structuralWalk quotEnv U Γ (df.type.instL ls) params
    let pre ← betaMany quotEnv U Γ base params.length (apps (df.lhs.instL ls) params)
    let post ← betaMany quotEnv U Γ base params.length (apps (df.rhs.instL ls) params)
    let A ← structuralWalk quotEnv U Γ base tail
    let result ← sourceQuotReduce kind as
    if apps pre tail=apps hd as then
      if apps post tail=result then some (result,A) else none
    else none
   else none
  else none

theorem checked_primitive_sound (U : Nat) (Γ : List VExpr) (kind : QKind)
    (ls : List VLevel) (as : List VExpr) (result A : VExpr)
    (h : checkedPrimitive U Γ kind ls as=some (result,A)) :
    ∃ hd, elimHead kind ls=some hd ∧ sourceQuotReduce kind as=some result ∧
      quotEnv.IsDefEq U Γ (apps hd as) result A := by
  unfold checkedPrimitive at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨hd,hh,df,hdf,params,tail,hp,hlen,hls,base,hb,pre,hpre,post,hpost,B,hB,z,hz,he1,he2,he3,he4⟩:=h
  subst z
  subst B
  have core : quotEnv.IsDefEq U Γ pre post base :=
    checked_quot_schema_open _ _ actual_quot_env (schema_for_member _ _ hdf) _ _ _ _ _ _ _ hls hlen hb _ _ hpre hpost
  have lifted := eq_app_walk_sound _ _ _ _ _ _ _ _ _ core (same_args_eq_walk _ _ _ _ _ _ _ _ hB)
  rw [he1,he3] at lifted
  exact ⟨hd,hh,he3 ▸ hz,lifted⟩
 
theorem primitive_lift_checked : checkedPrimitive 2 liftCtx .lift [u,v] liftArgs=some (liftRhs,liftResult) := by
  decide

theorem primitive_ind_checked : checkedPrimitive 1 indCtx .ind [u] indArgs=some (indRhs,indResult) := by
  decide

theorem primitive_wrong_major : checkedPrimitive 2 liftCtx .lift [u,v] coldLiftArgs=none := by decide
theorem primitive_wrong_levels : checkedPrimitive 2 liftCtx .lift [u] liftArgs=none := by decide

/-- For a dependent eliminator's changed result proposition, check the
actual motive head and both major arguments; no abstract conversion oracle. -/
def checkMotiveTransport (U : Nat) (Γ : List VExpr) (fuel : Nat)
    (f a b A B : VExpr) : Bool := Id.run do
  let some (.forallE domain body) := infer quotEnv U Γ f | return false
  let some wh := ctorWhnf quotEnv U Γ domain fuel a | return false
  return decide (wh=b ∧ A=.app f a ∧ B=.app f b ∧ body.inst b=prop)

theorem motive_transport_sound (U : Nat) (Γ : List VExpr) (fuel : Nat)
    (f a b A B : VExpr) (h : checkMotiveTransport U Γ fuel f a b A B=true) :
    quotEnv.IsDefEq U Γ B A (.sort .zero) := by
  unfold checkMotiveTransport at h
  cases hf : infer quotEnv U Γ f with
  | none => simp [hf] at h
  | some ty =>
    cases ty <;> simp [hf] at h
    case forallE domain body =>
      cases hw : ctorWhnf quotEnv U Γ domain fuel a with
      | none => simp [hw] at h
      | some w =>
        simp [hw] at h
        obtain ⟨⟨⟨he,hA⟩,hB⟩,hprop⟩:=h
        obtain ⟨hA,hB,hp⟩:=hprop
        try subst A
        try subst B
        have e := VEnv.IsDefEq.appDF (infer_sound hf) (.symm (ctor_whnf_sound _ _ _ _ _ _ _ hw).1)
        rw [hp] at e
        exact e

def checkResultTransport (U : Nat) (Γ : List VExpr) (fuel : Nat) (kind : QKind)
    (as bs : List VExpr) (A B : VExpr) : Bool :=
  if A=B then true else
  match kind,as[2]?,as[4]?,bs[4]? with
  | .ind,some motive,some a,some b=>checkMotiveTransport U Γ fuel motive a b A B
  | _,_,_,_=>false

theorem result_transport_sound (U : Nat) (Γ : List VExpr) (fuel : Nat) (kind : QKind)
    (as bs : List VExpr) (A B e f : VExpr)
    (h : checkResultTransport U Γ fuel kind as bs A B=true)
    (he : quotEnv.IsDefEq U Γ e f B) : quotEnv.IsDefEq U Γ e f A := by
  unfold checkResultTransport at h
  split at h
  · rename_i hAB
    exact hAB ▸ he
  · split at h
    · exact .defeqDF (motive_transport_sound _ _ _ _ _ _ _ _ h) he
    · cases h

def checkColdElim (U : Nat) (Γ : List VExpr) (fuel : Nat) (kind : QKind)
    (ls : List VLevel) (as : List VExpr) : Option (VExpr × VExpr) := do
  let (bs,A) ← normalizeElim U Γ fuel kind ls as
  let (out,B) ← checkedPrimitive U Γ kind ls bs
  if checkResultTransport U Γ fuel kind as bs A B then some (out,A) else none

theorem cold_elim_sound (U : Nat) (Γ : List VExpr) (fuel : Nat) (kind : QKind)
    (ls : List VLevel) (as : List VExpr) (out A : VExpr)
    (h : checkColdElim U Γ fuel kind ls as=some (out,A)) :
    ∃ hd bs, elimHead kind ls=some hd ∧ sourceQuotReduce kind bs=some out ∧
      quotEnv.IsDefEq U Γ (apps hd as) out A := by
  unfold checkColdElim at h
  simp [Option.bind_eq_some_iff] at h
  obtain ⟨bs,T,hN,res,B,hP,hR,hout,ht⟩:=h
  subst res
  subst T
  obtain ⟨hd,hh,hn⟩:=normalize_elim_sound _ _ _ _ _ _ _ _ hN
  obtain ⟨hd',hh',hs,hp⟩:=checked_primitive_sound _ _ _ _ _ _ _ hP
  rw [hh] at hh'
  cases hh'
  exact ⟨hd,bs,hh,hs,.trans hn (result_transport_sound _ _ _ _ _ _ _ _ _ _ hR hp)⟩

theorem cold_lift_checked : checkColdElim 2 liftCtx 2 .lift [u,v] coldLiftArgs=some (liftRhs,liftResult) := by decide
theorem cold_ind_checked : checkColdElim 1 indCtx 1 .ind [u] coldIndArgs=some (indRhs,coldIndResult) := by decide
theorem cold_wrong_fuel : checkColdElim 2 liftCtx 1 .lift [u,v] coldLiftArgs=none := by decide
theorem cold_wrong_kind : checkColdElim 1 indCtx 1 .ctor [u] coldIndArgs=none := by decide

#print axioms result_transport_sound
#print axioms cold_elim_sound
#print axioms cold_lift_checked
#print axioms cold_ind_checked
#print axioms cold_wrong_fuel
#print axioms cold_wrong_kind

#print axioms motive_transport_sound

#print axioms schema_for_member
#print axioms checked_primitive_sound
#print axioms primitive_lift_checked
#print axioms primitive_ind_checked
#print axioms primitive_wrong_major
#print axioms primitive_wrong_levels
end RustQuot
