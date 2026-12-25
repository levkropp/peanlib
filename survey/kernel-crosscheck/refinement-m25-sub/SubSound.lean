import SubAuthority
open Lean4Lean PermitsModel SubModel SubAuthority
namespace SubSound
variable {env : VEnv} {U : Nat} {G : List VExpr}
theorem up_sound (sig : Sig env) (h : Instances env U G) (t:Term) :
    env.IsDefEq U G (upT (termSem t)) (termSem (up t)) T := by
  induction t with
  | var n=>exact h.upVar n
  | zero=>exact h.upZero
  | succ t ih=>exact .trans (h.upSucc t) (.appDF sig.termSuccTy ih)
  | add a b ih1 ih2=>exact .trans (h.upAdd a b) (.appDF (.appDF sig.termAddTy ih1) ih2)
  | mul a b ih1 ih2=>exact .trans (h.upMul a b) (.appDF (.appDF sig.termMulTy ih1) ih2)

theorem action_sound (sig : Sig env) (h : Instances env U G) (s:SubData) (n:Nat) :
    env.IsDefEq U G (numAt (subSem s) (CompactDependent.natSem n)) (termSem (action s n)) T := by
  induction s generalizing n with
  | single t =>
    cases n with
    | zero=>exact h.baseZ t
    | succ n=>exact h.baseS t n
  | liftNum s ih =>
    cases n with
    | zero=>exact h.liftZ s
    | succ n=>exact .trans (h.liftS s n) (.trans (.appDF sig.termUpTy (ih n)) (up_sound sig h (action s n)))
  | liftSet s ih=>exact .trans (h.liftSet s n) (ih n)

theorem sub_sound (sig : Sig env) (h : Instances env U G) (s:SubData) (t:Term) :
    env.IsDefEq U G (subT (subSem s) (termSem t)) (termSem (subst s t)) T := by
  induction t with
  | var n=>exact .trans (h.subVar s n) (action_sound sig h s n)
  | zero=>exact h.subZero s
  | succ a ih=>exact .trans (h.subSucc s a) (.appDF sig.termSuccTy ih)
  | add a b ih1 ih2=>exact .trans (h.subAdd s a b) (.appDF (.appDF sig.termAddTy ih1) ih2)
  | mul a b ih1 ih2=>exact .trans (h.subMul s a b) (.appDF (.appDF sig.termMulTy ih1) ih2)

theorem termSub_sound (ord : env.Ordered) (sig : Sig env) (h : ∀ r∈finiteRules,env.defeqs r.2)
    (s : SubData) (t : Term) :
    env.IsDefEq U G (subT (subSem s) (termSem t)) (termSem (subst s t)) T :=
  sub_sound sig (instances ord sig (closedRules h)) s t

#print axioms up_sound
#print axioms action_sound
#print axioms sub_sound
#print axioms termSub_sound
end SubSound