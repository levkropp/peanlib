import CacheSemantics
namespace NbeCacheSource
def evalClosedHit (request_expr request_sub cached_expr cached_sub : Nat) : Bool := (((request_expr != 4294967295) && (request_expr == cached_expr)) && (request_sub == cached_sub))
def evalOpenHit (request_expr request_env request_sub cached_expr cached_env cached_sub : Nat) : Bool := ((((request_expr != 4294967295) && (request_expr == cached_expr)) && (request_env == cached_env)) && (request_sub == cached_sub))
def instHit (request_closure request_arg cached_closure cached_arg : Nat) : Bool := (((request_closure != 4294967295) && (request_closure == cached_closure)) && (request_arg == cached_arg))
def deqPair (a b : Nat) : Nat × Nat := if a≤b then (a,b) else (b,a)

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
