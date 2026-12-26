import ConstRaw
import ListsEq
namespace RustInst
open KernelLevels RustConst RustCheck RustTypedReadback RustByteGate RustScope RustLevelFlags SleanMetadata Lean4Lean
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

structure ConstResult where
  scopeMemo : RustScope.Memo
  constMemo : ConstMemo
  term : VExpr
  type : VExpr

/-- Logical readback of actual parsed Tag::Const checker branch: exact declared
name, verified prior environment lookup (the source loader/get boundary),
const_use, const_type memo/miss raw universe substitution, and translation of
the exact resulting type in the current declaration's parameter order. -/
def runConst (rows : List WRow) (env : VEnv) (s : Session) (cm : ConstMemo) (mode : Safety)
    (block : List Nat) (psId c ls : Nat) (cur ids : List Nat) : Option ConstResult := do
  if !(parseCommented ExactCheck.checkNode CheckGrammar.checkNode &&
      RustConst.parse ExactConst.constTypeRust ConstGrammar.constTypeRust) then none else
  let names ← nameTable (rows.length+1) rows
  let path ← TableLookup names c
  let name ← decodeName path
  let _ci ← env.constants name
  let scope ← use (declaredAt rows) s.db s.memo mode block psId c ls ids false
  let values ← TableLookup s.db.lists ls
  let args ← values.trees.mapM (translate cur)
  let (cm',raw) ← constTypeRaw rows s.db cm c ls
  let out ← toVExpr cur raw
  some ⟨scope,cm',.const name args,out⟩

theorem actual_const_branch_typed (rows : List WRow) (env : VEnv) (s : Session) (cm : ConstMemo)
    (mode : Safety) (block : List Nat) (psId c ls : Nat) (cur ids : List Nat) (g : List VExpr)
    (out : ConstResult) (verified : Verified rows env) (context : OnCtx g (env.IsType cur.length))
    (sr : RustScope.Reach s) (cr : ConstReach rows s.db cm)
    (begin : beginDecl s.db.lists psId cur=some psId)
    (h : runConst rows env s cm mode block psId c ls cur ids=some out) :
    env.HasType cur.length g out.term out.type ∧
      MemoValid s.db out.scopeMemo ∧ ConstReach rows s.db out.constMemo ∧
      (∃ values,TableLookup s.db.lists ls=some values ∧ ∀ l∈values.trees,∀ n∈params l,n∈cur) := by
  simp only [runConst,source_check_node,source_const_type] at h
  change ((nameTable (rows.length+1) rows).bind fun names=>(TableLookup names c).bind fun path=>
    (decodeName path).bind fun name=>(env.constants name).bind fun ci=>
    (use (declaredAt rows) s.db s.memo mode block psId c ls ids false).bind fun scope=>
    (TableLookup s.db.lists ls).bind fun values=>(values.trees.mapM (translate cur)).bind fun args=>
    (constTypeRaw rows s.db cm c ls).bind fun pr=>(toVExpr cur pr.2).bind fun ty=>
    some ⟨scope,pr.1,.const name args,ty⟩)=some out at h
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨names,hn,path,hp,name,hd,ci,hci,scope,hscope,values,hv,args,hargs,⟨cm',raw⟩,hraw,ty,hty,he⟩ := h
  subst out
  have srValid := reach_valid sr
  obtain ⟨d,vals,hd',hv',arity,_,_,_,hm,_⟩ :=
    use_sound (declaredAt rows) s.db s.memo scope mode block psId c ls ids srValid.1 srValid.2 hscope
  obtain ⟨earlier,t,pf,ps,sig,vEarlier,hrow,hde,hread,hcie,htype,hval⟩ :=
    verified_const_signature _ _ _ _ _ _ _ _ verified hci hn hp hd hd'
  have cmValid := const_reach_valid _ _ cr
  have computed := (const_type_cache_sound _ _ _ _ _ _ _ cmValid hraw).2
  obtain ⟨target,sig',vals',sub,htarget,hsig',hvals',hps,hvps,hsub,heraw⟩ :=
    compute_const_raw_exact _ _ _ _ _ computed
  have eTarget := theorem_at_exact _ _ _ _ _ _ _ hrow htarget
  subst target
  have eSig := Option.some.inj (hsig'.symm.trans hread)
  subst sig'
  have eVals := Option.some.inj (hvals'.symm.trans hv)
  subst vals'
  subst ci
  have hrExact := (read_target_exact _ _ _ hread).2.2.2.1
  have ht : toVExpr sub.ps sig.rawType=some sig.type := by rw [hps];exact hrExact
  have ha : sub.values.mapM (translate cur)=some args := by rw [hvps];exact hargs
  have hpLen : sub.ps.length=ps.length := by rw [hps]
  have hout : toVExpr cur (substTerms sub sig.rawType)=some ty := by rw [←heraw];exact hty
  have typed := const_type_transport _ _ _ name ⟨ps.length,sig.type⟩ sub cur args sig.rawType ty
    verified context hci hsub hpLen ha ht hout
  obtain ⟨_,vv,_,hvv,_,_,_,hvs⟩ := use_values_agree (declaredAt rows) s {s with memo:=scope}
    mode block psId c ls cur ids sr begin hscope
  exact ⟨typed,hm,.next cr hraw,vv,hvv,hvs⟩

#print axioms actual_const_branch_typed
end RustInst
