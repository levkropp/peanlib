import NativeConst
namespace RustInst
open KernelLevels RustConst RustCheck RustTypedReadback RustByteGate RustScope RustLevelFlags SleanMetadata Lean4Lean
set_option maxHeartbeats 8000000

theorem compute_const_raw_complete (rows : List WRow) (db : Db) (c ls : Nat)
    (t : Target) (sig : TypedTarget) (vals : LevelListRow) (sub : Substitution)
    (ht : originalTheoremAt rows c=some t) (hs : readTarget rows t=some sig)
    (hv : TableLookup db.lists ls=some vals) (hsub : makeSub t.levelParams vals.trees=some sub) :
    computeConstRaw rows db c ls=some (substTerms sub sig.rawType) := by
  simp [computeConstRaw,ht,hs,hv,hsub]

theorem run_const_complete (rows : List WRow) (env : VEnv) (s : Session) (cm : ConstMemo)
    (mode : Safety) (block : List Nat) (psId c ls : Nat) (cur ids : List Nat)
    (names : NameTable) (path : NamePath) (name : Lean.Name) (ci : VConstant)
    (scope : RustScope.Memo) (values : LevelListRow) (args : List VLevel) (next : ConstMemo) (raw : RawExpr) (ty : VExpr)
    (hn : nameTable (rows.length+1) rows=some names)
    (hp : TableLookup names c=some path) (hd : decodeName path=some name)
    (hc : env.constants name=some ci)
    (hu : use (declaredAt rows) s.db s.memo mode block psId c ls ids false=some scope)
    (hv : TableLookup s.db.lists ls=some values) (ha : values.trees.mapM (translate cur)=some args)
    (hr : constTypeRaw rows s.db cm c ls=some (next,raw)) (ht : toVExpr cur raw=some ty) :
    runConst rows env s cm mode block psId c ls cur ids=some ⟨scope,next,.const name args,ty⟩ := by
  simp [runConst,source_check_node,source_const_type,hn,hp,hd,hc,hu,hv,ha,hr,ht]

#print axioms compute_const_raw_complete
#print axioms run_const_complete
end RustInst
