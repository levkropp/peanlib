namespace Peanlib.BitwiseView
open Peanlib.ScopeListSum Peanlib.Compare

def BWTablePA (c00 c01 c10 c11 a b r s t : Nat) : Prop :=
  NPair (a=0 → t=c01*s) (NPair (b=0 → t=c10*r)
   (NPair (a≠0 → b≠0 → r=0 → s=0 → t=c00)
    (NPair (a≠0 → b≠0 → r=0 → s=1 → t=c01)
     (NPair (a≠0 → b≠0 → r=1 → s=0 → t=c10)
      (a≠0 → b≠0 → r=1 → s=1 → t=c11)))))

def BWGraphPA (a00 a01 a10 a11 n m z : Nat) : Prop :=
  ∀ k p a b q r s t : Nat,
    nTrace (fun _ x => x*2) k p → nQuot n p a → nQuot m p b → nQuot z p q →
      nRem a 2 r → nRem b 2 s → nRem q 2 t → BWTablePA a00 a01 a10 a11 a b r s t

theorem digitOutTable (f : Bool→Bool→Bool) (a b : Nat) :
    BWTablePA (f false false).toNat (f false true).toNat (f true false).toNat (f true true).toNat a b (a%2) (b%2) (digitOut f a b) := by
  unfold BWTablePA
  intro no; apply no
  · intro ha; subst a; exact digitOutLeft f b
  · intro no; apply no
    · intro hb; subst b; exact digitOutRight f a
    · intro no; apply no
      · intro ha hb hr hs; rw [digitOutStep f a b ha hb]; unfold digit; rw [hr,hs]; rfl
      · intro no; apply no
        · intro ha hb hr hs; rw [digitOutStep f a b ha hb]; unfold digit; rw [hr,hs]; rfl
        · intro no; apply no
          · intro ha hb hr hs; rw [digitOutStep f a b ha hb]; unfold digit; rw [hr,hs]; rfl
          · intro ha hb hr hs; rw [digitOutStep f a b ha hb]; unfold digit; rw [hr,hs]; rfl

theorem bwGraphPA (powerTotal : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (f : Bool→Bool→Bool) (n m : Nat) :
    BWGraphPA (f false false).toNat (f false true).toNat (f true false).toNat (f true true).toNat n m (cleanNatBitwise f n m) := by
  intro k p a b q r s t hp ha hb hq hr hs ht
  have ep := (nPowerIff powerTotal 2 k p).mp hp
  subst p
  have ea := (ndivIff n _ a).mp ha
  have eb := (ndivIff m _ b).mp hb
  have eq := (ndivIff (cleanNatBitwise f n m) _ q).mp hq
  subst a; subst b; subst q
  have er := (nmodIff _ 2 r).mp hr
  have es := (nmodIff _ 2 s).mp hs
  have et := (nmodIff _ 2 t).mp ht
  subst r; subst s; subst t
  change BWTablePA _ _ _ _ (n/Nat.pow 2 k) (m/Nat.pow 2 k) _ _ ((cleanNatBitwise f n m/Nat.pow 2 k)%2)
  rw [bwDigits f n m k]
  exact digitOutTable f _ _
theorem nativeDigitGoal (powerTotal : ∀ a n, nEx (nTrace (fun _ x => x*a) n)) (n i : Nat) :
    ∀ p q r : Nat, nTrace (fun _ x => x*2) i p → nQuot n p q → nRem q 2 r → r=(Peanlib.BitView.cleanTestBit n i).toNat := by
  intro p q r hp hq hr
  have ep := (nPowerIff powerTotal 2 i p).mp hp
  subst p
  have eq := (ndivIff n _ q).mp hq
  subst q
  have er := (nmodIff _ 2 r).mp hr
  rw [Peanlib.BitView.codeTestBit]
  exact er
end Peanlib.BitwiseView
#print axioms Peanlib.BitwiseView.digitOutTable
#print axioms Peanlib.BitwiseView.bwGraphPA
