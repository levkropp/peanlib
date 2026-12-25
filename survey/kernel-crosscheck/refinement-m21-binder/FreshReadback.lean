import BinderSource
import ConversionSource
open Lean4Lean
namespace SleanFresh

/-- Monomorphic bound-ID syntax model for readback of PiTyped/Expansion,
separate from actual Rust Node decoder. Binder IDs are unique session
locals; we rename a binder to a globally fresh ID. -/
inductive Named where
  | var (id : Nat)
  | sort (u : VLevel)
  | const (c : Name) (ls : List VLevel)
  | app (f a : Named)
  | lam (id : Nat) (a b : Named)
  | pi (id : Nat) (a b : Named)

def fresh (id : Nat) : Named → Prop
  | .var x => x ≠ id
  | .sort _ | .const .. => True
  | .app a b => fresh id a ∧ fresh id b
  | .lam x a b | .pi x a b => x ≠ id ∧ fresh id a ∧ fresh id b

def ren (old new id : Nat) : Nat := if id=old then new else id

theorem ren_eq (old new a b : Nat) (ha : a ≠ new) (hb : b ≠ new) :
    ren old new a = ren old new b ↔ a=b := by
  unfold ren
  by_cases aa : a=old <;> by_cases bb : b=old <;> simp_all <;> omega

def index : List Nat → Nat → Option Nat
  | [],_ => none
  | k::ks,x => if k=x then some 0 else (index ks x).map Nat.succ

theorem index_ren (old new : Nat) (ctx : List Nat) (x : Nat)
    (hctx : new ∉ ctx) (hx : x ≠ new) :
    index (ctx.map (ren old new)) (ren old new x) = index ctx x := by
  induction ctx with
  | nil => rfl
  | cons k ks ih =>
    have hk : k ≠ new := by intro h; exact hctx (by simp [h])
    have hs : new ∉ ks := by intro h; exact hctx (by simp [h])
    simp only [List.map_cons,index,ren_eq old new k x hk hx,ih hs]

def rename (old new : Nat) : Named → Named
  | .var k => .var (ren old new k)
  | .sort u => .sort u
  | .const c ls => .const c ls
  | .app a b => .app (rename old new a) (rename old new b)
  | .lam x a b => .lam (ren old new x) (rename old new a) (rename old new b)
  | .pi x a b => .pi (ren old new x) (rename old new a) (rename old new b)

def readback (ctx : List Nat) : Named → Option VExpr
  | .var k => (index ctx k).map VExpr.bvar
  | .sort u => some (.sort u)
  | .const c ls => some (.const c ls)
  | .app a b => do return .app (← readback ctx a) (← readback ctx b)
  | .lam x a b => do return .lam (← readback ctx a) (← readback (x::ctx) b)
  | .pi x a b => do return .forallE (← readback ctx a) (← readback (x::ctx) b)

theorem readback_rename (old new : Nat) (ctx : List Nat) (e : Named)
    (hc : new ∉ ctx) (he : fresh new e) :
    readback (ctx.map (ren old new)) (rename old new e) = readback ctx e := by
  induction e generalizing ctx with
  | var x => simp [rename,readback,index_ren old new ctx x hc he]
  | sort u => rfl
  | const c ls => rfl
  | app a b ih1 ih2 => simp [rename,readback,ih1 ctx hc he.1,ih2 ctx hc he.2]
  | lam x a b ih1 ih2 =>
    have hn : new ∉ x::ctx := by simp [Ne.symm he.1,hc]
    simp only [rename,readback,ih1 ctx hc he.2.1,← List.map_cons,ih2 (x::ctx) hn he.2.2]
  | pi x a b ih1 ih2 =>
    have hn : new ∉ x::ctx := by simp [Ne.symm he.1,hc]
    simp only [rename,readback,ih1 ctx hc he.2.1,← List.map_cons,ih2 (x::ctx) hn he.2.2]

/-- For the particular freshening of a binder x while keeping the outer scope,
x is not already in the outer scope (session-unique locals). -/
theorem rename_ctx (old new : Nat) (ctx : List Nat) (h : old ∉ ctx) :
    ctx.map (ren old new) = ctx := by
  induction ctx with
  | nil => rfl
  | cons k ks ih =>
    have hk : k ≠ old := by intro h'; exact h (by simp [h'])
    have hs : old ∉ ks := by intro h'; exact h (by simp [h'])
    simp [ren,hk,ih hs]

theorem freshBinder_readback (old new : Nat) (ctx : List Nat) (e : Named)
    (hold : old ∉ ctx) (hnew : new ∉ old::ctx) (he : fresh new e) :
    readback (new::ctx) (rename old new e) = readback (old::ctx) e := by
  have hr := readback_rename old new (old::ctx) e hnew he
  simpa [ren,rename_ctx old new ctx hold] using hr

#print axioms ren_eq
#print axioms index_ren
#print axioms readback_rename
#print axioms rename_ctx
#print axioms freshBinder_readback
theorem index_insert (pre ctx : List Nat) (x y : Nat) (h : x ≠ y) :
    index (pre++y::ctx) x = (index (pre++ctx) x).map (fun i => liftVar 1 i pre.length) := by
  induction pre with
  | nil =>
    have hy : y ≠ x := Ne.symm h
    simp [index,hy,liftVar,Nat.add_comm]
  | cons k pre ih =>
    simp only [List.cons_append,List.length_cons,index]
    by_cases hk : k=x
    · simp [hk,liftVar]
    · simp only [hk,if_false,ih,Option.map_map]
      congr 1
      ext i
      unfold Function.comp
      simp only [liftVar]
      by_cases hi : i < pre.length
      · simp [hi, Nat.succ_lt_succ_iff]
      · simp [hi,Nat.succ_lt_succ_iff,Nat.add_comm]

theorem readback_insert (pre ctx : List Nat) (y : Nat) (e : Named)
    (he : fresh y e) :
    readback (pre++y::ctx) e =
      (readback (pre++ctx) e).map (fun b => b.liftN 1 pre.length) := by
  induction e generalizing pre ctx with
  | var x => simp [readback,index_insert pre ctx x y he,Option.map_map,Function.comp_def,VExpr.liftN]
  | sort u => rfl
  | const c ls => rfl
  | app a b ih1 ih2 =>
    simp only [readback,ih1 pre ctx he.1,ih2 pre ctx he.2]
    cases readback (pre++ctx) a <;> cases readback (pre++ctx) b <;> rfl
  | lam x a b ih1 ih2 =>
    simp only [readback,ih1 pre ctx he.2.1,← List.cons_append,ih2 (x::pre) ctx he.2.2]
    cases readback (pre++ctx) a <;> cases readback ((x::pre)++ctx) b <;> rfl
  | pi x a b ih1 ih2 =>
    simp only [readback,ih1 pre ctx he.2.1,← List.cons_append,ih2 (x::pre) ctx he.2.2]
    cases readback (pre++ctx) a <;> cases readback ((x::pre)++ctx) b <;> rfl

/-- Exact named Expansion readback: allocate fresh local, make app of
original function to it, and bind it under the original domain. -/
theorem expansion_readback (ctx : List Nat) (y : Nat) (a s : Named)
    (freshS : fresh y s) (ha : readback ctx a = some A) (hs : readback ctx s = some S) :
    readback ctx (.lam y a (.app s (.var y))) =
      some (.lam A (.app S.lift (.bvar 0))) := by
  have hr := readback_insert [] ctx y s freshS
  simp only [List.nil_append,List.length_nil,hs,Option.map_some] at hr
  simp [readback,index,ha,hr,VExpr.lift]

#print axioms index_insert
#print axioms readback_insert
#print axioms expansion_readback
theorem expansion_sound {env : VEnv} {U : Nat} {G : List VExpr}
    (ctx : List Nat) (y : Nat) (a s : Named)
    (freshS : fresh y s) (ha : readback ctx a = some A) (hs : readback ctx s = some S)
    (hType : env.HasType U G S (.forallE A B))
    (h : ∀ expanded, readback ctx (.lam y a (.app s (.var y))) = some expanded →
      env.IsDefEq U G t expanded (.forallE A B)) :
    env.IsDefEq U G t S (.forallE A B) :=
  SleanConv.eta_sound hType (h _ (expansion_readback ctx y a s freshS ha hs))

#print axioms expansion_sound
end SleanFresh