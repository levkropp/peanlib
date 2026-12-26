import NormBase
namespace Peanlib.PadicNormExact
open Peanlib.Compare Peanlib.RatValuation
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384

theorem zeroNorm (p:Nat):norm p rzero=rzero := if_pos rfl
theorem zpowNatNeg (p n:Nat) : rzpow (rnat p) (Int.neg (Int.ofNat n))=rinv (rnat (Nat.pow p n)) := by
  cases n with
  | zero=>change rpow (rnat p) 0=rinv (rnat (Nat.pow p 0));rw [powNatFields];exact invOne.symm
  | succ n=>change rinv (rpow (rnat p) (n+1))=rinv (rnat (Nat.pow p (n+1)));rw [powNatFields]

theorem invLeInv {a b:Nat} (ha:0<a) (hb:0<b) : rle (rinv (rnat a)) (rinv (rnat b)) ↔ b≤a := by
  have A:=invNatFields ha;have B:=invNatFields hb
  unfold rle Rat.blt
  rw [A.1,A.2,B.1,B.2]
  change decide (Int.ofNat (1*a)<Int.ofNat (1*b))=false↔b≤a
  rw [Nat.one_mul,Nat.one_mul]
  exact ⟨fun h=>Nat.le_of_not_gt (fun e=>Bool.noConfusion ((decide_eq_true ((natIntLt _ _).mpr e)).symm.trans h)),fun h=>decide_eq_false (fun e=>Nat.not_lt_of_ge h ((natIntLt _ _).mp e))⟩

theorem castNonnegative (q:Rat) (n:Nat) (h:q.num=Int.ofNat n) : rle rzero q := by
  unfold rle Rat.blt
  rw [h]
  cases n with
  | zero=>rfl
  | succ n=>
    rw [decide_eq_false (intNatNotNeg (n+1))]
    change (if Int.ofNat (n+1)=0 then decide (0<(rzero).num) else if (decide (0<Int.ofNat (n+1)) && decide (rzero.num≤0))=true then false else _) = false
    have hne : Int.ofNat (n+1)≠0 := fun e=>Nat.noConfusion (Int.ofNat.inj e)
    rw [if_neg hne,decide_eq_true (intNatPos n)]
    rfl

theorem zeroLeInv {a:Nat} (ha:0<a) : rle rzero (rinv (rnat a)) := castNonnegative _ 1 (invNatFields ha).1
theorem zeroLtOne : rlt rzero rone := rfl
theorem zeroLeOne : rle rzero rone := rfl

theorem normZeroTest {p:Nat} {q:Rat} (hp:Prime p) (hq:q≠rzero) : norm p q≠rzero := by
  unfold norm;rw [if_neg hq]
  have ppos : 0<p := Nat.lt_trans (Nat.succ_pos 0) (primeLower p hp)
  cases e : Int.neg (R p q) with
  | ofNat n=>
    change rpow (rnat p) n≠rzero
    rw [powNatFields]
    exact intCastNonzero (fun e=>Nat.ne_of_gt (powPosPA ppos n) (Int.ofNat.inj e))
  | negSucc n=>
    change rinv (rpow (rnat p) (n+1))≠rzero
    rw [powNatFields]
    have h := (invNatFields (powPosPA ppos (n+1))).1
    intro e
    have bad : Int.ofNat 1=Int.ofNat 0 := h.symm.trans (congrArg Rat.num e)
    exact Nat.noConfusion (Int.ofNat.inj bad)

theorem exactNonzero : ∀ {p:Nat} [_hp:Fact (Prime p)] {q:Rat},q≠rzero→norm p q≠rzero := by
  intro p hp q h;exact normZeroTest hp.out h

theorem exactZeroOfEq : ∀ {p:Nat} [_hp:Fact (Prime p)] {q:Rat},norm p q=rzero→q=rzero := by
  intro p hp q h;apply Decidable.byContradiction;intro no;exact normZeroTest hp.out no h

theorem exactNonneg : ∀ {p:Nat} (q:Rat),rle rzero (norm p q) := by
  intro p q
  by_cases hz:q=rzero
  · rw [hz,zeroNorm];rfl
  · unfold norm;rw [if_neg hz]
    by_cases pz:p=0
    · subst p
      have vr : R 0 q=0 := by
        unfold R I;rw [vSmall (Nat.zero_le 1) q.num.natAbs,vSmall (Nat.zero_le 1) q.den];rfl
      rw [vr]
      change rle rzero (rpow (rnat 0) 0)
      rw [powNatFields];exact zeroLeOne
    · have pp := Nat.pos_of_ne_zero pz
      cases e : Int.neg (R p q) with
      | ofNat n=>
        change rle rzero (rpow (rnat p) n)
        rw [powNatFields];exact castNonnegative _ _ rfl
      | negSucc n=>
        change rle rzero (rinv (rpow (rnat p) (n+1)))
        rw [powNatFields];exact zeroLeInv (powPosPA pp (n+1))

theorem exactOfInt : ∀ {p:Nat} [_hp:Fact (Prime p)] (z:Int),rle (norm p (rint z)) rone := by
  intro p hp z
  by_cases hz:z=0
  · subst z;change rle (norm p rzero) rone;rw [zeroNorm];exact zeroLeOne
  · rw [normInt (p:=p) hz]
    exact invLeOne (powPosPA (Nat.lt_trans (Nat.succ_pos 0) (primeLower p hp.out)) _)

theorem exactOfNat : ∀ {p:Nat} [_hp:Fact (Prime p)] (n:Nat),rle (norm p (rnat n)) rone := by
  intro p hp n;exact exactOfInt (Int.ofNat n)

theorem powOneIff {p v:Nat} (hp:1<p) : Nat.pow p v=1↔v=0 := by
  constructor
  · intro h;apply Decidable.byContradiction;intro no
    have e:=powStrictPA (n:=0) (m:=v) hp (Nat.pos_of_ne_zero no)
    change 1<Nat.pow p v at e
    exact Nat.lt_irrefl _ (h ▸ e)
  · intro h;rw [h];rfl

theorem powGtOneIff {p v:Nat} (hp:1<p) : 1<Nat.pow p v↔0<v := by
  constructor
  · intro h;apply Nat.pos_of_ne_zero;intro hz
    have e:Nat.pow p v=1:=(powOneIff hp).mpr hz
    exact Nat.lt_irrefl _ (e ▸ h)
  · intro h;exact powStrictPA (n:=0) (m:=v) hp h

theorem dvdValOne {p n:Nat} (hp:Prime p) (hn:n≠0) : p∣n↔1≤V p n := by
  have h := powDvdVal (k:=1) hp hn
  change (1*p ∣ n↔1≤V p n) at h
  rw [Nat.one_mul] at h
  exact h

theorem exactIntLtOne : ∀ {p:Nat} [_hp:Fact (Prime p)] (z:Int),rlt (norm p (rint z)) rone↔Int.ofNat p∣z := by
  intro p hp z
  by_cases hz:z=0
  · subst z;change rlt (norm p rzero) rone↔Int.ofNat p∣0;rw [zeroNorm]
    exact ⟨fun _=>⟨0,Int.mul_zero _ |>.symm⟩,fun _=>zeroLtOne⟩
  · rw [normInt (p:=p) hz]
    have hl:=primeLower p hp.out
    have pos:=Nat.lt_trans (Nat.succ_pos 0) hl
    have hn : z.natAbs≠0 := fun e=>hz (natAbsZero e)
    exact (invLtOne (powPosPA pos _)).trans ((powGtOneIff hl).trans ((dvdValOne hp.out hn).symm.trans (dvdAbs p z).symm))

theorem exactNatLtOne : ∀ {p:Nat} [_hp:Fact (Prime p)] (n:Nat),rlt (norm p (rnat n)) rone↔p∣n := by
  intro p hp n;exact (exactIntLtOne (Int.ofNat n)).trans (dvdAbs p (Int.ofNat n))

theorem exactIntEqOne : ∀ {p:Nat} [_hp:Fact (Prime p)] (z:Int),norm p (rint z)=rone↔¬Int.ofNat p∣z := by
  intro p hp z
  by_cases hz:z=0
  · subst z;change norm p rzero=rone↔¬Int.ofNat p∣0;rw [zeroNorm]
    exact ⟨fun h=>False.elim (Nat.noConfusion (Int.ofNat.inj (congrArg Rat.num h))),fun h=>False.elim (h ⟨0,Int.mul_zero _ |>.symm⟩)⟩
  · rw [normInt (p:=p) hz]
    have hl:=primeLower p hp.out
    have pos:=Nat.lt_trans (Nat.succ_pos 0) hl
    have hn : z.natAbs≠0 := fun e=>hz (natAbsZero e)
    have iff : V p z.natAbs=0↔¬Int.ofNat p∣z := by
      constructor
      · intro e h
        have hle:1≤V p z.natAbs := (dvdValOne hp.out hn).mp ((dvdAbs p z).mp h)
        exact Nat.not_succ_le_zero _ (e ▸ hle)
      · intro hd;apply Decidable.byContradiction;intro nz
        exact hd ((dvdAbs p z).mpr ((dvdValOne hp.out hn).mpr (Nat.pos_of_ne_zero nz)))
    exact (invEqOne (powPosPA pos _)).trans ((powOneIff hl).trans iff)

theorem exactNatEqOne : ∀ {p:Nat} [_hp:Fact (Prime p)] (n:Nat),norm p (rnat n)=rone↔¬p∣n := by
  intro p hp n;exact (exactIntEqOne (Int.ofNat n)).trans ⟨fun h dv=>h ((dvdAbs p (Int.ofNat n)).mpr dv),fun h dv=>h ((dvdAbs p (Int.ofNat n)).mp dv)⟩

theorem powOrderIff {p a b:Nat} (hp:1<p) : Nat.pow p a≤Nat.pow p b↔a≤b := by
  constructor
  · intro h;apply Decidable.byContradiction;intro no
    have hc := powStrictPA hp (Nat.lt_of_not_ge no)
    exact Nat.not_lt_of_ge h hc
  · exact powMonoPA (Nat.lt_trans (Nat.succ_pos 0) hp)

theorem exactDvdIff : ∀ {p:Nat} [_hp:Fact (Prime p)] {n:Nat} {z:Int},Int.ofNat (Nat.pow p n)∣z ↔ rle (norm p (rint z)) (rzpow (rnat p) (Int.neg (Int.ofNat n))) := by
  intro p hp n z
  have hl:=primeLower p hp.out
  have pos:=Nat.lt_trans (Nat.succ_pos 0) hl
  rw [zpowNatNeg]
  by_cases hz:z=0
  · subst z;change Int.ofNat (Nat.pow p n)∣0↔rle (norm p rzero) (rinv (rnat (Nat.pow p n)))
    rw [zeroNorm]
    exact ⟨fun _=>zeroLeInv (powPosPA pos n),fun _=>⟨0,(Int.mul_zero _).symm⟩⟩
  · rw [normInt (p:=p) hz]
    have hn : z.natAbs≠0 := fun e=>hz (natAbsZero e)
    exact (dvdAbs _ z).trans ((powDvdVal hp.out hn).trans ((powOrderIff hl).symm.trans (invLeInv (powPosPA pos _) (powPosPA pos n)).symm))
theorem exactNotInt : ∀ (p:Nat) {a:Rat} [_hp:Fact (Prime p)],rlt rone (norm p a)→¬a.isInt := by
  intro p a hp h hi
  have hd : a.den=1 := by
    change (a.den==1)=true at hi
    cases e:a.den with
    | zero=>rw [e] at hi;exact False.elim (Bool.noConfusion hi)
    | succ n=>
      cases n with
      | zero=>rfl
      | succ n=>rw [e] at hi;exact False.elim (Bool.noConfusion hi)
  have he : a=rint a.num := ratFields rfl hd
  have hle := exactOfInt (p:=p) a.num
  have yes : rone.blt (norm p (rint a.num))=true := he ▸ h
  exact Bool.noConfusion (yes.symm.trans hle)
end Peanlib.PadicNormExact
#print axioms Peanlib.PadicNormExact.exactNonzero
#print axioms Peanlib.PadicNormExact.exactZeroOfEq
#print axioms Peanlib.PadicNormExact.exactNonneg
#print axioms Peanlib.PadicNormExact.exactOfInt
#print axioms Peanlib.PadicNormExact.exactOfNat
#print axioms Peanlib.PadicNormExact.exactIntLtOne
#print axioms Peanlib.PadicNormExact.exactNatLtOne
#print axioms Peanlib.PadicNormExact.exactIntEqOne
#print axioms Peanlib.PadicNormExact.exactNatEqOne
#print axioms Peanlib.PadicNormExact.exactDvdIff

#print axioms Peanlib.PadicNormExact.exactNotInt
