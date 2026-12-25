from pathlib import Path
import runpy,sys
# Reuse prior narrow source translator; it emits its own existing eight defs
# and exposes exact source body()/trans() to this extension.
prior=Path(r"C:\Users\Med\AppData\Local\Temp\slean-peanis-refinement-m17-verified-policy\translate_policy.py")
saved=sys.argv[:]; source=saved[1] if len(saved)>1 else "verified_policy.rs"; target=saved[2] if len(saved)>2 else "CacheSource.lean"; sys.argv=[str(prior),source,"GeneratedM17FromM18.lean"]
ns=runpy.run_path(str(prior));sys.argv=saved
trans=ns["trans"];body=ns["body"]
types={
"evalClosedHit":("eval_closed_hit","(request_expr request_sub cached_expr cached_sub : Nat) : Bool"),
"evalOpenHit":("eval_open_hit","(request_expr request_env request_sub cached_expr cached_env cached_sub : Nat) : Bool"),
"instHit":("inst_hit","(request_closure request_arg cached_closure cached_arg : Nat) : Bool"),
}
s="import CacheSemantics\nnamespace NbeCacheSource\n"
for name,(rust,ty) in types.items():
 s+=f"def {name} {ty} := {trans(rust)}\n"
assert ''.join(body("deq_pair").split())=="ifa<=b{(a,b)}else{(b,a)}"
s+="def deqPair (a b : Nat) : Nat × Nat := if a≤b then (a,b) else (b,a)\n"
s+="""
theorem closed_source_exact (a b c d : Nat) :
    evalClosedHit a b c d = true ↔ a≠4294967295 ∧ a=c ∧ b=d := by simp [evalClosedHit,Bool.and_eq_true,and_assoc]
theorem open_source_exact (a b c d e f : Nat) :
    evalOpenHit a b c d e f = true ↔ a≠4294967295 ∧ a=d ∧ b=e ∧ c=f := by simp [evalOpenHit,Bool.and_eq_true,and_assoc]
theorem inst_source_exact (a b c d : Nat) :
    instHit a b c d = true ↔ a≠4294967295 ∧ a=c ∧ b=d := by simp [instHit,Bool.and_eq_true,and_assoc]
theorem pair_source_exact (a b : Nat) : deqPair a b = NbeMemo.pair a b := rfl
theorem open_source_equal_keys (q c : NbeMemo.EvalKey)
    (h : evalOpenHit q.expr q.env q.sub c.expr c.env c.sub = true) : q=c := by
  have ⟨_,he,hv,hs⟩ := (open_source_exact _ _ _ _ _ _).mp h
  rcases q with ⟨qe,qv,qs⟩
  rcases c with ⟨ce,cv,cs⟩
  simp at he hv hs
  subst ce;subst cv;subst cs;rfl
theorem closed_source_equal_keys (q c : NbeMemo.EvalKey) (hq : q.env=0) (hc : c.env=0)
    (h : evalClosedHit q.expr q.sub c.expr c.sub = true) : q=c := by
  have ⟨_,he,hs⟩ := (closed_source_exact _ _ _ _).mp h
  rcases q with ⟨qe,qv,qs⟩
  rcases c with ⟨ce,cv,cs⟩
  simp at he hs hq hc
  subst ce;subst cv;subst cs;subst qv;rfl
theorem inst_source_equal_keys (q c : NbeMemo.InstKey)
    (h : instHit q.closure q.argument c.closure c.argument = true) : q=c := by
  have ⟨_,hc,ha⟩ := (inst_source_exact _ _ _ _).mp h
  rcases q with ⟨qc,qa⟩
  rcases c with ⟨cc,ca⟩
  simp at hc ha
  subst cc;subst ca;rfl
#print axioms closed_source_exact
#print axioms open_source_exact
#print axioms inst_source_exact
#print axioms pair_source_exact
#print axioms open_source_equal_keys
#print axioms closed_source_equal_keys
#print axioms inst_source_equal_keys
end NbeCacheSource
"""
Path(target).write_text(s,"utf8")
print("actual exact 4 cache primitive function bodies generated")


