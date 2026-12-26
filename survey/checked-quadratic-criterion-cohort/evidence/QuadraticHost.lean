import PowerView
import ZModExtBridge
import Mathlib.NumberTheory.LegendreSymbol.Basic
namespace Peanlib.QuadraticHost
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FermatPowerView Peanlib.ZModBridge Peanlib.ZModExtBridge
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem smallMod {n i:Nat} (hp:0<n) (hi:i<n) : i%n=i := by
  have E:= (Peanlib.Compare.splitNat hp i).trans (show i=n*0+i by rw [Nat.mul_zero,Nat.zero_add])
  exact (Peanlib.Compare.splitUnique (Nat.mod_lt i hp) hi E).2
private theorem addMulCF (a b c:Nat) : (a+b)*c=a*c+b*c := by
  rw [Nat.mul_comm (a+b) c,Nat.mul_add,Nat.mul_comm c a,Nat.mul_comm c b]
private theorem modMulRight (m a b c:Nat) (h:a%m=b%m) : (a*c)%m=(b*c)%m := by
  have E:=congrArg (fun z=>z*c) (Peanlib.Compare.writeBalanced h)
  rw [addMulCF,addMulCF,Peanlib.Compare.mulAssoc,Peanlib.Compare.mulAssoc] at E
  exact Peanlib.Compare.readBalanced E
theorem zcastProduct (p a b:Nat) (hp:0<p) : zcast p (a*b)=zmul p (zcast p a) (zcast p b) := by
  have ra : a%p=(a%p)%p := (smallMod hp (Nat.mod_lt a hp)).symm
  have rb : b%p=(b%p)%p := (smallMod hp (Nat.mod_lt b hp)).symm
  have e1 := modMulRight p a (a%p) b ra
  have e2 := modMulRight p b (b%p) (a%p) rb
  rw [Nat.mul_comm b (a%p),Nat.mul_comm (b%p) (a%p)] at e2
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ p => apply Fin.ext;exact e1.trans e2

def zpow (n:Nat) : Nat→ZMod n→ZMod n :=
  Nat.casesOn n (fun k a=>Int.pow a k) (fun m=> @npowRec (Fin m.succ) ⟨zone m.succ⟩ ⟨zmul m.succ⟩)
def cleanSquare (p:Nat) (a:ZMod p) : Prop := ∃r:ZMod p,a=zmul p r r
abbrev CongPA (m a b:Nat) := NEx fun u=>NEx fun v=>a+m*u=b+m*v
abbrev SquarePA (p a:Nat) := NEx fun b=>CongPA p (b*b) a
theorem viaVal (p:Nat) (hp:0<p) (a:ZMod p) : zcast p a.val=a := (posCastVal a hp).mpr (smallMod hp (posVal a hp))
theorem mulVals (p:Nat) (hp:0<p) (a b:ZMod p) : zcast p (a.val*b.val)=zmul p a b :=
  (zcastProduct p _ _ hp).trans ((congrArg (fun z=>zmul p z (zcast p b.val)) (viaVal p hp a)).trans (congrArg (zmul p a) (viaVal p hp b)))
theorem zcastOne (p:Nat) : zcast p 1=zone p := by cases p <;> rfl
private theorem zcastLast (p:Nat) (hp:1<p) : zcast p (p-1)=zneg p (zone p) := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ p => cases p with
    | zero => exact False.elim (Nat.lt_irrefl _ hp)
    | succ p =>
      have q:0<p.succ.succ:=Nat.succ_pos _
      have r:1%p.succ.succ=1:=smallMod q hp
      apply Fin.ext
      change (p.succ.succ-1)%p.succ.succ=(p.succ.succ-(1%p.succ.succ))%p.succ.succ
      rw [r]
theorem zpowCast (p:Nat) (hp:0<p) (a k:Nat) : zpow p k (zcast p a)=zcast p (Nat.pow a k) := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ hp)
  | succ p => induction k with
    | zero => change zone p.succ=zcast p.succ 1;exact (zcastOne _).symm
    | succ k ih =>
      change zmul p.succ (zpow p.succ k (zcast p.succ a)) (zcast p.succ a)=zcast p.succ (Nat.pow a k*a)
      rw [ih];exact (zcastProduct _ _ _ hp).symm
theorem zpowValue (p:Nat) (hp:0<p) (a:ZMod p) (k:Nat) : zpow p k a=zcast p (Nat.pow a.val k) :=
  (congrArg (zpow p k) (viaVal p hp a).symm).trans (zpowCast p hp _ _)
theorem powOneFrom (p:Nat) (hp:0<p) (a:ZMod p) (k:Nat) (h:CongPA p (Nat.pow a.val k) 1) : zpow p k a=zone p :=
  (zpowValue p hp a k).trans ((castEq.mpr ((nModEqIff _ _ _).mp h)).trans (zcastOne p))
theorem powOneTo (p:Nat) (hp:0<p) (a:ZMod p) (k:Nat) (h:zpow p k a=zone p) : CongPA p (Nat.pow a.val k) 1 :=
  (nModEqIff _ _ _).mpr (castEq.mp ((zpowValue p hp a k).symm.trans (h.trans (zcastOne p).symm)))
theorem powNegFrom (p:Nat) (hp:1<p) (a:ZMod p) (k:Nat) (h:CongPA p (Nat.pow a.val k) (p-1)) : zpow p k a=zneg p (zone p) :=
  (zpowValue p (Nat.lt_trans (Nat.zero_lt_succ _) hp) a k).trans ((castEq.mpr ((nModEqIff _ _ _).mp h)).trans (zcastLast p hp))
theorem nonzeroPA (p:Nat) (hp:0<p) (a:ZMod p) (ha:a≠zzero p) : ¬CongPA p a.val 0 := by
  intro h
  have e:=((nModEqIff _ _ _).mp h).trans ((dvdMod _ _).mp (dvdToZero p))
  exact ha ((viaVal p hp a).symm.trans (castZero.mpr e))
def boundedDec (P:Nat → Prop) (d:DecidablePred P) : (n:Nat) → Decidable (∃ k, k≤n ∧ P k)
 | 0 => match d 0 with
   | isTrue h => isTrue ⟨0,Nat.le_refl _,h⟩
   | isFalse h => isFalse (fun ⟨k,hk,hp⟩=>h ((Nat.eq_zero_of_le_zero hk) ▸ hp))
 | n+1 => match boundedDec P d n with
   | isTrue h => isTrue (let ⟨k,hk,hp⟩:=h;⟨k,Nat.le_trans hk (Nat.le_succ _),hp⟩)
   | isFalse h => match d (n+1) with
     | isTrue e => isTrue ⟨n+1,Nat.le_refl _,e⟩
     | isFalse e => isFalse (fun ⟨k,hk,hp⟩=> match Nat.eq_or_lt_of_le hk with
       | Or.inl ek => e (ek ▸ hp)
       | Or.inr lk => h ⟨k,Nat.le_of_lt_succ lk,hp⟩)
theorem squareStable (p:Nat) (hp:0<p) (a:ZMod p) : (¬¬cleanSquare p a)→cleanSquare p a := by
  intro h
  let pred (b:Nat) : Prop := a=zmul p (zcast p b) (zcast p b)
  let dec : Decidable (∃b,b≤p∧pred b) := boundedDec pred (fun b=>inferInstance) p
  have hb : ∃b,b≤p∧pred b := by
    apply @Decidable.byContradiction _ dec
    intro reject
    apply h
    intro hs
    obtain ⟨r,e⟩:=hs
    have real := viaVal p hp r
    exact reject ⟨r.val,Nat.le_of_lt (posVal r hp),e.trans ((congrArg (fun z=>zmul p z r) real.symm).trans (congrArg (zmul p (zcast p r.val)) real.symm))⟩
  obtain ⟨b,_,e⟩:=hb
  exact ⟨zcast p b,e⟩
theorem squareToPA (p:Nat) (hp:0<p) (a:ZMod p) (h:cleanSquare p a) : SquarePA p a.val := by
  obtain ⟨b,e⟩:=h
  intro deny
  have eq : zcast p (b.val*b.val)=zcast p a.val := (mulVals p hp b b).trans (e.symm.trans (viaVal p hp a).symm)
  exact deny b.val ((nModEqIff _ _ _).mpr (castEq.mp eq))
theorem squareFromPA (p:Nat) (hp:0<p) (a:ZMod p) (h:SquarePA p a.val) : cleanSquare p a := by
  apply squareStable p hp a
  intro deny
  apply h
  intro b hb
  have e : zcast p (b*b)=zcast p a.val := castEq.mpr ((nModEqIff _ _ _).mp hb)
  exact deny ⟨zcast p b,(viaVal p hp a).symm.trans (e.symm.trans (zcastProduct p b b hp))⟩
end Peanlib.QuadraticHost
#print axioms Peanlib.QuadraticHost.powOneFrom
#print axioms Peanlib.QuadraticHost.powOneTo
#print axioms Peanlib.QuadraticHost.powNegFrom
#print axioms Peanlib.QuadraticHost.nonzeroPA
#print axioms Peanlib.QuadraticHost.boundedDec
#print axioms Peanlib.QuadraticHost.squareStable
#print axioms Peanlib.QuadraticHost.squareToPA
#print axioms Peanlib.QuadraticHost.squareFromPA
