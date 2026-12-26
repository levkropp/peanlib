import DefEqMemo
namespace RustSame
open Lean4Lean RustMemo RustApp
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

structure EqState where
  keys : KeyState
  memo : EqPhysical
def EqState.empty (bits : Nat) : EqState := ⟨KeyState.empty,MapState.empty _ _ bits⟩

def EqStateValid (db : Readback) (env : VEnv) (U : Nat) (Γ : List VExpr) (A : VExpr) (s : EqState) :
    Prop := KeyReach db s.keys ∧ EqValid db env U Γ A s.memo

def CoreSound (env : VEnv) (U : Nat) (Γ : List VExpr) (A : VExpr)
    (core : VExpr→VExpr→Bool) : Prop :=
  ∀ e f,env.HasType U Γ e A→core e f=true→env.IsDefEq U Γ e f A

theorem structural_core_sound (env : VEnv) (U : Nat) (Γ : List VExpr) (A : VExpr) :
    CoreSound env U Γ A readSame := by
  intro e f typed h
  have he := (read_same_exact _ _).mp h
  subst f
  exact typed

def coreMiss (db : Readback) (core : VExpr→VExpr→Bool) (s : EqState)
    (most t u kt ku : Nat) : Option EqState := do
  let e ← db t
  let f ← db u
  if core e f then
    let next ← sourceInsert pairHash most s.memo (pair kt ku) ()
    some {s with memo:=next}
  else none

def afterKeys (db : Readback) (core : VExpr→VExpr→Bool) (s : EqState)
    (most t u kt ku : Nat) : Option EqState :=
  if kt=ku then some s
  else if (sourceGet s.memo.bits s.memo.table pairHash (pair kt ku)).isSome then some s
  else coreMiss db core s most t u kt ku

def defeqStep (db : Readback) (core : VExpr→VExpr→Bool) (s : EqState)
    (most t u : Nat) (bt bu : Bool) (ht hu : UInt64) : Option EqState :=
  if parseApp ExactSame.defeqRust SameGrammar.defeqRust &&
     parseApp ExactSame.beforeRust SameGrammar.beforeRust &&
     parseApp ExactSame.missRust SameGrammar.missRust then
    if t=u then some s else do
      let (kt,s1) ← keyStep db s.keys t bt ht
      let (ku,s2) ← keyStep db s1 u bu hu
      afterKeys db core {s with keys:=s2} most t u kt ku
  else none

theorem core_miss_sound (db : Readback) (env : VEnv) (U : Nat) (Γ : List VExpr) (A e f : VExpr)
    (core : VExpr→VExpr→Bool) (s next : EqState) (most t u kt ku : Nat)
    (he : db t=some e) (hf : db u=some f) (typed : env.HasType U Γ e A)
    (hc : CoreSound env U Γ A core) (h : coreMiss db core s most t u kt ku=some next) :
    env.IsDefEq U Γ e f A ∧
      ∃ m,sourceInsert pairHash most s.memo (pair kt ku) ()=some m ∧ next={s with memo:=m} := by
  unfold coreMiss at h
  simp only [he,hf] at h
  change (if core e f then (sourceInsert pairHash most s.memo (pair kt ku) ()).bind
      fun m=>some {s with memo:=m} else none)=some next at h
  split at h
  · rename_i hq
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨m,hm,hn⟩ := h
    cases hn
    exact ⟨hc _ _ typed hq,⟨m,hm,rfl⟩⟩
  · cases h

theorem after_keys_sound (db : Readback) (env : VEnv) (U : Nat) (Γ : List VExpr) (A e f : VExpr)
    (core : VExpr→VExpr→Bool) (s next : EqState) (s1 s2 : KeyState)
    (most t u kt ku : Nat) (bt bu : Bool) (ht hu : UInt64)
    (valid : EqStateValid db env U Γ A s)
    (he : db t=some e) (hf : db u=some f) (typed : env.HasType U Γ e A)
    (hc : CoreSound env U Γ A core)
    (a : keyStep db s.keys t bt ht=some (kt,s1))
    (b : keyStep db s1 u bu hu=some (ku,s2))
    (h : afterKeys db core {s with keys:=s2} most t u kt ku=some next) :
    env.IsDefEq U Γ e f A ∧ EqStateValid db env U Γ A next := by
  have reach2 : KeyReach db s2 := .next (.next valid.1 a) b
  unfold afterKeys at h
  split at h
  · rename_i hk
    subst ku
    cases h
    exact ⟨typed_shared_key db env U Γ A e f s.keys s1 s2 t u kt bt bu ht hu valid.1 a b he hf typed,reach2,valid.2⟩
  · cases hm : sourceGet s.memo.bits s.memo.table pairHash (pair kt ku) with
    | some x =>
      cases x
      simp [hm] at h
      cases h
      exact ⟨typed_after_key_memo db env U Γ A e f s.keys s1 s2 s.memo t u kt ku bt bu ht hu valid.1 a b he hf valid.2 hm,reach2,valid.2⟩
    | none =>
      simp [hm] at h
      obtain ⟨htyped,m,hput,hnext⟩ := core_miss_sound db env U Γ A e f core {s with keys:=s2} next most t u kt ku he hf typed hc h
      subst next
      have vm := core_success_store db env U Γ A e f s.keys s1 s2 s.memo m most t u kt ku bt bu ht hu valid.1 a b he hf valid.2 htyped hput
      exact ⟨htyped,reach2,vm⟩

theorem defeq_step_sound (db : Readback) (env : VEnv) (U : Nat) (Γ : List VExpr) (A e f : VExpr)
    (core : VExpr→VExpr→Bool) (s next : EqState) (most t u : Nat)
    (bt bu : Bool) (ht hu : UInt64) (valid : EqStateValid db env U Γ A s)
    (he : db t=some e) (hf : db u=some f) (typed : env.HasType U Γ e A)
    (hc : CoreSound env U Γ A core)
    (h : defeqStep db core s most t u bt bu ht hu=some next) :
    env.IsDefEq U Γ e f A ∧ EqStateValid db env U Γ A next := by
  simp only [defeqStep,source_defeq,source_before,source_miss,Bool.and_self,↓reduceIte] at h
  split at h
  · rename_i same
    subst u
    rw [he] at hf
    cases hf;cases h
    exact ⟨typed,valid⟩
  · change ((keyStep db s.keys t bt ht).bind fun (kt,s1)=>
      (keyStep db s1 u bu hu).bind fun (ku,s2)=>afterKeys db core {s with keys:=s2} most t u kt ku)=some next at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨⟨kt,s1⟩,a,hh⟩ := h
    rw [Option.bind_eq_some_iff] at hh
    obtain ⟨⟨ku,s2⟩,b,hh⟩ := hh
    exact after_keys_sound db env U Γ A e f core s next s1 s2 most t u kt ku bt bu ht hu valid he hf typed hc a b hh

/-- Restricted executable front end with no assumed core oracle. Misses are
admitted only when independent structural comparator proves equality. -/
theorem structural_defeq_step_sound (db : Readback) (env : VEnv) (U : Nat) (Γ : List VExpr) (A e f : VExpr)
    (s next : EqState) (most t u : Nat) (bt bu : Bool) (ht hu : UInt64)
    (valid : EqStateValid db env U Γ A s)
    (he : db t=some e) (hf : db u=some f) (typed : env.HasType U Γ e A)
    (h : defeqStep db readSame s most t u bt bu ht hu=some next) :
    env.IsDefEq U Γ e f A ∧ EqStateValid db env U Γ A next :=
  defeq_step_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ valid he hf typed (structural_core_sound _ _ _ _) h

#print axioms structural_core_sound
#print axioms core_miss_sound
#print axioms after_keys_sound
#print axioms defeq_step_sound
#print axioms structural_defeq_step_sound
end RustSame
