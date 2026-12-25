namespace Peanlib.BitwiseRec
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.BitwiseView Peanlib.BitView
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000

def BWTruthPA (a00 a01 a10 a11 r s t : Nat) : Prop :=
  NPair (r=0 → s=0 → t=a00) (NPair (r=0 → s=1 → t=a01)
    (NPair (r=1 → s=0 → t=a10) (r=1 → s=1 → t=a11)))

theorem codeTruth (f : Bool→Bool→Bool) (a b : Bool) :
    BWTruthPA (f false false).toNat (f false true).toNat (f true false).toNat (f true true).toNat a.toNat b.toNat (f a b).toNat := by
  unfold BWTruthPA
  intro no; apply no
  · intro ha hb; have ea := (codeEq a false).mpr ha; have eb := (codeEq b false).mpr hb; subst a; subst b; rfl
  · intro no; apply no
    · intro ha hb; have ea := (codeEq a false).mpr ha; have eb := (codeEq b true).mpr hb; subst a; subst b; rfl
    · intro no; apply no
      · intro ha hb; have ea := (codeEq a true).mpr ha; have eb := (codeEq b false).mpr hb; subst a; subst b; rfl
      · intro ha hb; have ea := (codeEq a true).mpr ha; have eb := (codeEq b true).mpr hb; subst a; subst b; rfl

end Peanlib.BitwiseRec
