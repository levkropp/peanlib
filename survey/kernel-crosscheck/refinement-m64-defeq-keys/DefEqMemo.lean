import Keys
import Reach
namespace RustSame
open Lean4Lean RustScope RustMemo
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def pair (a b : Nat) : Nat × Nat := if a≤b then (a,b) else (b,a)
def pairHash (k : Nat × Nat) : UInt32 :=
  ((mix k.1.toUInt64 k.2.toUInt64 >>> 32).toUInt32) ||| 1

theorem pair_symmetric (a b : Nat) : pair a b=pair b a := by
  unfold pair
  split <;> split <;> simp_all <;> omega

def PairJudg (db : Readback) (env : VEnv) (U : Nat) (Γ : List VExpr) (A : VExpr)
    (k : Nat × Nat) (_ : Unit) : Prop :=
  ∃ e f,db k.1=some e ∧ db k.2=some f ∧ env.IsDefEq U Γ e f A

theorem pair_judg_store (db : Readback) (env : VEnv) (U : Nat) (Γ : List VExpr)
    (A e f : VExpr) (a b : Nat) (ha : db a=some e) (hb : db b=some f)
    (h : env.IsDefEq U Γ e f A) : PairJudg db env U Γ A (pair a b) () := by
  unfold pair
  split
  · exact ⟨e,f,ha,hb,h⟩
  · exact ⟨f,e,hb,ha,.symm h⟩

theorem pair_judg_read (db : Readback) (env : VEnv) (U : Nat) (Γ : List VExpr)
    (A e f : VExpr) (a b : Nat) (ha : db a=some e) (hb : db b=some f)
    (h : PairJudg db env U Γ A (pair a b) ()) : env.IsDefEq U Γ e f A := by
  unfold pair at h
  split at h
  · obtain ⟨x,y,hx,hy,hh⟩ := h
    rw [ha] at hx
    rw [hb] at hy
    cases hx;cases hy;exact hh
  · obtain ⟨x,y,hx,hy,hh⟩ := h
    rw [hb] at hx
    rw [ha] at hy
    cases hx;cases hy;exact .symm hh

abbrev EqPhysical := MapState (Nat × Nat) Unit
def EqValid (db : Readback) (env : VEnv) (U : Nat) (Γ : List VExpr) (A : VExpr) (m : EqPhysical) : Prop :=
  MapReach pairHash (PairJudg db env U Γ A) m

/-- Source success memo at fixed independent environment/context/type.
Cross-context native use needs a separate weakening/rebinding proof. -/
theorem typed_memo_hit (db : Readback) (env : VEnv) (U : Nat) (Γ : List VExpr) (A e f : VExpr)
    (m : EqPhysical) (a b : Nat) (valid : EqValid db env U Γ A m)
    (ha : db a=some e) (hb : db b=some f)
    (h : sourceGet m.bits m.table pairHash (pair a b)=some ()) :
    env.IsDefEq U Γ e f A := by
  exact pair_judg_read _ _ _ _ _ _ _ _ _ ha hb
    (reachable_get_sound pairHash (PairJudg db env U Γ A) m (pair a b) () valid h)

theorem typed_memo_insert (db : Readback) (env : VEnv) (U : Nat) (Γ : List VExpr) (A e f : VExpr)
    (m next : EqPhysical) (most a b : Nat) (valid : EqValid db env U Γ A m)
    (ha : db a=some e) (hb : db b=some f) (typed : env.IsDefEq U Γ e f A)
    (h : sourceInsert pairHash most m (pair a b) ()=some next) :
    EqValid db env U Γ A next :=
  .insert valid (pair_judg_store _ _ _ _ _ _ _ _ _ ha hb typed) h

theorem typed_shared_key (db : Readback) (env : VEnv) (U : Nat) (Γ : List VExpr) (A e f : VExpr)
    (s s1 s2 : KeyState) (v w k : Nat) (bv bw : Bool) (hv hw : UInt64)
    (r : KeyReach db s) (a : keyStep db s v bv hv=some (k,s1))
    (b : keyStep db s1 w bw hw=some (k,s2))
    (he : db v=some e) (hf : db w=some f) (typed : env.HasType U Γ e A) :
    env.IsDefEq U Γ e f A := by
  obtain ⟨x,hx,hy⟩ := shared_key_same _ _ _ _ _ _ _ _ _ _ _ r a b
  rw [he] at hx;rw [hf] at hy
  cases hx;cases hy
  exact typed

theorem typed_after_key_memo (db : Readback) (env : VEnv) (U : Nat) (Γ : List VExpr) (A e f : VExpr)
    (s s1 s2 : KeyState) (m : EqPhysical) (v w kv kw : Nat) (bv bw : Bool) (hv hw : UInt64)
    (r : KeyReach db s) (a : keyStep db s v bv hv=some (kv,s1))
    (b : keyStep db s1 w bw hw=some (kw,s2)) (he : db v=some e) (hf : db w=some f)
    (valid : EqValid db env U Γ A m)
    (hit : sourceGet m.bits m.table pairHash (pair kv kw)=some ()) :
    env.IsDefEq U Γ e f A := by
  obtain ⟨⟨x,hx,hkx⟩,va⟩ := key_step_sound _ _ _ _ _ _ _ (key_reach_valid _ _ r) a
  obtain ⟨⟨y,hy,hky⟩,_⟩ := key_step_sound _ _ _ _ _ _ _ va b
  rw [he] at hx;rw [hf] at hy
  cases hx;cases hy
  exact typed_memo_hit _ _ _ _ _ _ _ _ _ _ valid hkx hky hit

/-- Source true core comparison is the sole permissible insertion. This
lemma composes an independently proved typed equality; it is not justified
merely by native core_in returning true. -/
theorem core_success_store (db : Readback) (env : VEnv) (U : Nat) (Γ : List VExpr) (A e f : VExpr)
    (s s1 s2 : KeyState) (m next : EqPhysical) (most v w kv kw : Nat) (bv bw : Bool) (hv hw : UInt64)
    (r : KeyReach db s) (a : keyStep db s v bv hv=some (kv,s1))
    (b : keyStep db s1 w bw hw=some (kw,s2)) (he : db v=some e) (hf : db w=some f)
    (valid : EqValid db env U Γ A m) (typed : env.IsDefEq U Γ e f A)
    (h : sourceInsert pairHash most m (pair kv kw) ()=some next) :
    EqValid db env U Γ A next := by
  obtain ⟨⟨x,hx,hkx⟩,va⟩ := key_step_sound _ _ _ _ _ _ _ (key_reach_valid _ _ r) a
  obtain ⟨⟨y,hy,hky⟩,_⟩ := key_step_sound _ _ _ _ _ _ _ va b
  rw [he] at hx;rw [hf] at hy
  cases hx;cases hy
  exact typed_memo_insert _ _ _ _ _ _ _ _ _ _ _ _ valid hkx hky typed h

#print axioms pair_symmetric
#print axioms pair_judg_store
#print axioms pair_judg_read
#print axioms typed_memo_hit
#print axioms typed_memo_insert
#print axioms typed_shared_key
#print axioms typed_after_key_memo
#print axioms core_success_store
end RustSame
