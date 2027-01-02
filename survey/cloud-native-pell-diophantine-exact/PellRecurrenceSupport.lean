import PellGraphHost
import Mathlib.NumberTheory.PellMatiyasevic
import Lean.Util.CollectAxioms
namespace PellMatHost.CheckedPellRecurrence
open PellMatHost.Compare
abbrev nEx (P:Nat→Prop) := (∀ x, P x→False)→False
abbrev cellMod (b i:Nat) := (i.succ*b).succ
abbrev nCell (a b i x:Nat) := nPair (nle x.succ (cellMod b i)) (nEx fun q=>a=q*cellMod b i+x)
def pairNat (a d:Nat) : Nat → Nat×Nat
 | 0 => (1,0)
 | n+1 => ((pairNat a d n).1*a+d*(pairNat a d n).2,(pairNat a d n).1+(pairNat a d n).2*a)
def fX (a d x y:Nat) := x*a+d*y
def fY (a x y:Nat) := x+y*a
abbrev nPell (a d n x y:Nat) :=
 nEx fun ax=>nEx fun bx=>nEx fun ay=>nEx fun by_=>nPair (nCell ax bx 0 1) (nPair (nCell ay by_ 0 0)
  (nPair (∀ i u v, nle i.succ n → nCell ax bx i u → nCell ay by_ i v →
     nPair (nCell ax bx i.succ (fX a d u v)) (nCell ay by_ i.succ (fY a u v)))
  (nPair (nCell ax bx n x) (nCell ay by_ n y))))
theorem singleCell {a b i x y : Nat} (p:nCell a b i x) (q:nCell a b i y) : x=y := by
 apply Decidable.byContradiction
 intro ne
 apply p
 intro hx ex
 apply q
 intro hy ey
 apply ex
 intro u eu
 apply ey
 intro v ev
 have e : cellMod b i*u+x=cellMod b i*v+y := by
   rw [Nat.mul_comm (cellMod b i) u,Nat.mul_comm (cellMod b i) v]
   exact eu.symm.trans ev
 exact ne (splitUnique ((nltIff _ _).mp hx) ((nltIff _ _).mp hy) e).2

theorem readPell {a d n x y:Nat} (p:nPell a d n x y) : (x,y)=pairNat a d n := by
 apply Decidable.byContradiction
 intro bad
 apply p
 intro ax hax
 apply hax
 intro bx hbx
 apply hbx
 intro ay hay
 apply hay
 intro by_ row
 apply row
 intro firstX row
 apply row
 intro firstY row
 apply row
 intro adv row
 apply row
 intro lastX lastY
 have paired (i:Nat) (hi:i≤n) : nCell ax bx i (pairNat a d i).1 ∧ nCell ay by_ i (pairNat a d i).2 := by
   induction i with
   | zero => exact ⟨firstX,firstY⟩
   | succ i ih =>
     have H := ih (Nat.le_of_lt hi)
     have K := adv i _ _ ((nltIff i n).mpr hi) H.1 H.2
     exact ⟨fun no=>K (fun hx _=>hx no),fun no=>K (fun _ hy=>hy no)⟩
 exact bad (congrArg₂ Prod.mk (singleCell lastX (paired n (Nat.le_refl n)).1) (singleCell lastY (paired n (Nat.le_refl n)).2))

theorem pellIff (total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y) (a d n x y:Nat) :
 nPell a d n x y ↔ (x,y)=pairNat a d n :=
 ⟨readPell,fun h no=>total a d n fun u k=>k fun v p=>
    have eq : (u,v)=(x,y) := (readPell p).trans h.symm
    have hu : u=x := congrArg Prod.fst eq
    have hv : v=y := congrArg Prod.snd eq
    (hu ▸ hv ▸ p : nPell a d n x y) no⟩

def pellClean (a:Nat) (_h:1<a) (n:Nat) := pairNat a (a*a-1) n
def xnClean (a:Nat) (h:1<a) (n:Nat) := (pellClean a h n).1
def ynClean (a:Nat) (h:1<a) (n:Nat) := (pellClean a h n).2
end PellMatHost.CheckedPellRecurrence
#print axioms PellMatHost.CheckedPellRecurrence.readPell
#print axioms PellMatHost.CheckedPellRecurrence.pellIff
#print axioms PellMatHost.CheckedPellRecurrence.pellClean
open Lean Meta Elab Command in
run_cmd liftTermElabM do
 for (s,t) in [(``Pell.pell,``PellMatHost.CheckedPellRecurrence.pellClean),(``Pell.xn,``PellMatHost.CheckedPellRecurrence.xnClean),(``Pell.yn,``PellMatHost.CheckedPellRecurrence.ynClean)] do
   let c ← getConstInfo s
   let k ← getConstInfo t
   let .ok true := Kernel.isDefEq (← getEnv) {} c.type k.type | throwError "Pell recurrence type mismatch: {s}"
   let some cv := c.value? | throwError "source value missing"
   let some kv := k.value? | throwError "clean value missing"
   let .ok true := Kernel.isDefEq (← getEnv) {} cv kv | throwError "Pell recurrence value mismatch: {s}"
   logInfo m!"Pell recurrence clean definition kernel-defeq: {s}"
namespace PellMatHost.CheckedPellRecurrence
open PellMatHost.Compare
structure PellCert : Prop where
 start : ∀ a d, nPell a d 0 1 0
 zero : ∀ a d x y, nPell a d 0 x y → nPair (x=1) (y=0)
 step : ∀ a d n x y, nPell a d n x y → nPell a d n.succ (fX a d x y) (fY a x y)
 total : ∀ a d n, nEx fun x=>nEx fun y=>nPell a d n x y
 unique : ∀ a d n x y z w, nPell a d n x y → nPell a d n z w → nPair (x=z) (y=w)
 next : ∀ a d n x y z w, nPell a d n x y → nPell a d n.succ z w → nPair (z=fX a d x y) (w=fY a x y)

theorem baseCF (C:PellCert) (a d:Nat) : (pairNat a d 0).1=1 ∧ (pairNat a d 0).2=0 := by
 let x := (pairNat a d 0).1
 let y := (pairNat a d 0).2
 have H : nPell a d 0 x y := (pellIff C.total a d 0 x y).mpr rfl
 exact ⟨Decidable.byContradiction (fun no=>C.zero a d x y H (fun h _=>no h)),
        Decidable.byContradiction (fun no=>C.zero a d x y H (fun _ h=>no h))⟩

theorem nextCF (C:PellCert) (a d n:Nat) :
 (pairNat a d n.succ).1=fX a d (pairNat a d n).1 (pairNat a d n).2 ∧
 (pairNat a d n.succ).2=fY a (pairNat a d n).1 (pairNat a d n).2 := by
 let x := (pairNat a d n).1
 let y := (pairNat a d n).2
 let z := (pairNat a d n.succ).1
 let w := (pairNat a d n.succ).2
 have H : nPell a d n x y := (pellIff C.total a d n x y).mpr rfl
 have K : nPell a d n.succ z w := (pellIff C.total a d n.succ z w).mpr rfl
 exact ⟨Decidable.byContradiction (fun no=>C.next a d n x y z w H K (fun h _=>no h)),
        Decidable.byContradiction (fun no=>C.next a d n x y z w H K (fun _ h=>no h))⟩

theorem oneCF (C:PellCert) (a d:Nat) : (pairNat a d 1).1=a ∧ (pairNat a d 1).2=1 := by
 have B := baseCF C a d
 have N := nextCF C a d 0
 constructor
 · exact N.1.trans (by unfold fX;rw [B.1,B.2,Nat.one_mul,Nat.mul_zero,Nat.add_zero])
 · exact N.2.trans (by unfold fY;rw [B.1,B.2,Nat.zero_mul,Nat.add_zero])
end PellMatHost.CheckedPellRecurrence
#print axioms PellMatHost.CheckedPellRecurrence.baseCF
#print axioms PellMatHost.CheckedPellRecurrence.nextCF
#print axioms PellMatHost.CheckedPellRecurrence.oneCF
namespace PellMatHost.CheckedPellRecurrence
open PellMatHost.Compare

def xzClean (a:Nat) (h:1<a) (n:Nat) : Int := Int.ofNat (xnClean a h n)
def yzClean (a:Nat) (h:1<a) (n:Nat) : Int := Int.ofNat (ynClean a h n)
def pellZdClean (a:Nat) (h:1<a) (n:Nat) : Zsqrtd (Int.ofNat (a*a-1)) := ⟨xzClean a h n,yzClean a h n⟩
def pMul {d:Int} (z w:Zsqrtd d) : Zsqrtd d := ⟨z.re*w.re+d*z.im*w.im,z.re*w.im+z.im*w.re⟩

theorem pairValCF (C:PellCert) (a d n:Nat) : pairNat a d n=((pairNat a d n).1,(pairNat a d n).2) := by
 have H := (pellIff C.total a d n (pairNat a d n).1 (pairNat a d n).2).mpr rfl
 exact (readPell H).symm
end PellMatHost.CheckedPellRecurrence
#print axioms PellMatHost.CheckedPellRecurrence.pairValCF
