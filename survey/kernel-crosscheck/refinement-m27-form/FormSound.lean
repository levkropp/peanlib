import FormAuthority
open Lean4Lean CompactDependent PermitsModel SubModel FormModel FormAuthority
namespace FormSound
variable {env : VEnv} {U : Nat} {G : List VExpr}
theorem setAction_sound (sig : Sig env) (h:Instances env U G) (s:SubData) (n:Nat) :
    env.IsDefEq U G (setAt (subSem s) (natSem n)) (natSem (setAction s n)) N := by
  induction s generalizing n with
  | single t=>exact h.setBase t n
  | liftNum s ih=>exact .trans (h.setLiftN s n) (ih n)
  | liftSet s ih=>
    cases n with
    | zero=>exact h.setLiftSZ s
    | succ n=>exact .trans (h.setLiftSS s n) (.appDF sig.old.natSuccTy (ih n))

theorem formSub_sound (sig : Sig env) (h:Instances env U G)
    (old:SubAuthority.Instances env U G) (s:SubData) (f:Form) :
    env.IsDefEq U G (formSubE (subSem s) (formSem f)) (formSem (formSub s f)) F := by
  induction f generalizing s with
  | bot=>exact h.subBot s
  | eq a b =>
    have ha := SubSound.sub_sound sig.old old s a
    have hb := SubSound.sub_sound sig.old old s b
    exact .trans (h.subEq s a b) (.appDF (.appDF sig.formEqTy ha) hb)
  | mem a n =>
    have ha := SubSound.sub_sound sig.old old s a
    have hn := setAction_sound sig h s n
    exact .trans (h.subMem s a n) (.appDF (.appDF sig.formMemTy ha) hn)
  | imp a b ih1 ih2=>exact .trans (h.subImp s a b) (.appDF (.appDF sig.formImpTy (ih1 s)) (ih2 s))
  | allN f ih=>exact .trans (h.subAllN s f) (.appDF sig.formAllNTy (ih (.liftNum s)))
  | allS f ih=>exact .trans (h.subAllS s f) (.appDF sig.formAllSTy (ih (.liftSet s)))

theorem atN_sound (sig : Sig env) (h:Instances env U G)
    (old:SubAuthority.Instances env U G) (f:Form) (t:Term) :
    env.IsDefEq U G (atNE (formSem f) (termSem t)) (formSem (formSub (.single t) f)) F :=
  .trans (h.atN f t) (formSub_sound sig h old (.single t) f)

theorem neg_sound (h:Instances env U G) (f:Form) :
    env.IsDefEq U G (negE (formSem f)) (formSem (.imp f .bot)) F :=
  h.neg f

#print axioms setAction_sound
#print axioms formSub_sound
#print axioms atN_sound
#print axioms neg_sound
end FormSound