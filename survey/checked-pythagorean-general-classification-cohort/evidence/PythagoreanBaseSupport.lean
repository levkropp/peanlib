import BinaryGraphHost
import Mathlib.NumberTheory.PythagoreanTriples
namespace Peanlib.PythagoreanPA
open Peanlib.Compare
abbrev NEx (P:Nat → Prop) := (∀ x,P x → False) → False
abbrev nMod (m a b:Nat) := NEx fun u=>NEx fun v=>a+m*u=b+m*v
abbrev Cp (a b:Nat) := ∀ d,nDvd d a → nDvd d b → d=1
abbrev NatTriple (a b c:Nat) := a*a+b*b=c*c
abbrev ZTriple (a b c:Int) := a*a+b*b=c*c
structure PyCert : Prop where
 zero : NatTriple 0 0 0
 comm : ∀ a b c,NatTriple a b c → NatTriple b a c
 scale : ∀ a b c k,NatTriple a b c → NatTriple (k*a) (k*b) (k*c)
 unscale : ∀ a b c k,k ≠ 0 → NatTriple (k*a) (k*b) (k*c) → NatTriple a b c
 sqZero : ∀ a:Nat,a*a=0 → a=0
 zeroHyp : ∀ a b,NatTriple a b 0 → nPair (a=0) (b=0)
 coprimeNeZero : ∀ a b c,NatTriple a b c → Cp a b → c ≠ 0
 bitRes : ∀ r:Nat,nle r.succ 2 → r ≠ 0 → r=1
 evenSquare : ∀ a,nRem a 2 0 → nMod 4 (a*a) 0
 oddSquare : ∀ a,nRem a 2 1 → nMod 4 (a*a) 1
 sqNotTwo : ∀ a,nMod 4 (a*a) 2 → False
 primitiveParity : ∀ a b c r t,NatTriple a b c → Cp a b → nRem a 2 r → nRem b 2 t → (nPair (r=0) (t=1) → False) → nPair (r=1) (t=0)

theorem sqAbs (a:Int) : a*a=Int.ofNat (a.natAbs*a.natAbs) := by cases a <;> rfl
theorem ofNatAbsNeg (a:Nat) : (Int.negOfNat a).natAbs=a := by cases a <;> rfl
theorem absMul (a b:Int) : (a*b).natAbs=a.natAbs*b.natAbs := by
 cases a <;> cases b <;> try rfl
 · rename_i a b
   exact ofNatAbsNeg (a*(b+1))
 · rename_i a b
   exact ofNatAbsNeg ((a+1)*b)
theorem absZero (a:Int) (h:a.natAbs=0) : a=0 := by
 cases a with
 | ofNat a => exact congrArg Int.ofNat h
 | negSucc a => exact False.elim (Nat.noConfusion h)
theorem tripleIff (a b c:Int) : ZTriple a b c ↔ NatTriple a.natAbs b.natAbs c.natAbs := by
 unfold ZTriple NatTriple
 rw [sqAbs a,sqAbs b,sqAbs c]
 change Int.ofNat (a.natAbs*a.natAbs+b.natAbs*b.natAbs)=Int.ofNat (c.natAbs*c.natAbs) ↔ _
 exact ⟨Int.ofNat.inj,congrArg Int.ofNat⟩
theorem zeroCF (C:PyCert) : ZTriple 0 0 0 := (tripleIff _ _ _).mpr C.zero
theorem commCF (C:PyCert) {a b c:Int} (h:ZTriple a b c) : ZTriple b a c := (tripleIff _ _ _).mpr (C.comm _ _ _ ((tripleIff _ _ _).mp h))
theorem scaleCF (C:PyCert) {a b c:Int} (h:ZTriple a b c) (k:Int) : ZTriple (k*a) (k*b) (k*c) := by
 apply (tripleIff _ _ _).mpr
 rw [absMul,absMul,absMul]
 exact C.scale _ _ _ _ ((tripleIff _ _ _).mp h)
theorem unscaleCF (C:PyCert) {a b c:Int} (k:Int) (hk:k ≠ 0) (h:ZTriple (k*a) (k*b) (k*c)) : ZTriple a b c := by
 have H: k.natAbs ≠ 0 := fun eq=>hk (absZero k eq)
 have e:NatTriple (k*a).natAbs (k*b).natAbs (k*c).natAbs := (tripleIff _ _ _).mp h
 rw [absMul,absMul,absMul] at e
 exact (tripleIff _ _ _).mpr (C.unscale _ _ _ _ H e)
theorem nonzeroCF (C:PyCert) {a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) : c ≠ 0 := by
 intro hz
 have cp : Cp a.natAbs b.natAbs := (nCoprimeIff _ _).mpr hc
 have nz:=C.coprimeNeZero _ _ _ ((tripleIff _ _ _).mp h) cp
 exact nz (congrArg Int.natAbs hz)
theorem bitOf (C:PyCert) (n:Nat) : n%2=0 ∨ n%2=1 := by
 by_cases e:n%2=0
 · exact Or.inl e
 · exact Or.inr (C.bitRes _ ((nltIff _ _).mpr (Nat.mod_lt n (Nat.succ_pos 1))) e)
theorem absParity (C:PyCert) (a:Int) : a % (2:Int)=Int.ofNat (a.natAbs%2) := by
 cases a with
 | ofNat a => rfl
 | negSucc a =>
   change Int.subNatNat 2 (a%2+1)=Int.ofNat ((a+1)%2)
   have e:=splitNat (Nat.succ_pos 1) a
   have e1:=splitNat (Nat.succ_pos 1) (a+1)
   have h1:=Nat.mod_lt (a+1) (Nat.succ_pos 1)
   cases bitOf C a with
   | inl h =>
     rw [h,Nat.add_zero] at e
     have z : 2*((a+1)/2)+(a+1)%2=2*(a/2)+1 := e1.trans (congrArg (·+1) e.symm)
     rw [(splitUnique h1 (by decide : (1:Nat)<2) z).2,h]
     rfl
   | inr h =>
     rw [h] at e
     have z : 2*((a+1)/2)+(a+1)%2=2*(a/2+1)+0 := by
       rw [Nat.mul_succ,Nat.add_zero]
       exact e1.trans ((congrArg (·+1) e.symm))
     rw [(splitUnique h1 (by decide : (0:Nat)<2) z).2,h]
     rfl
theorem sqNotTwoCF (C:PyCert) (a:Int) : a*a%4 ≠ 2 := by
 intro e
 rw [sqAbs] at e
 change Int.ofNat ((a.natAbs*a.natAbs)%4)=Int.ofNat 2 at e
 exact C.sqNotTwo _ ((nModEqIff _ _ _).mpr (Int.ofNat.inj e))
theorem primitiveParityCF (C:PyCert) {a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) : a%2=0∧b%2=1∨a%2=1∧b%2=0 := by
 let r:=a.natAbs%2
 let t:=b.natAbs%2
 have e:=C.primitiveParity _ _ _ r t ((tripleIff _ _ _).mp h) ((nCoprimeIff _ _).mpr hc) ((nmodIff _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl)
 have ha:=absParity C a
 have hb:=absParity C b
 by_cases h1:r=0∧t=1
 · exact Or.inl ⟨ha.trans (congrArg Int.ofNat h1.1),hb.trans (congrArg Int.ofNat h1.2)⟩
 · have e2: nPair (r=1) (t=0) := e (fun p=>h1 ((nAndIff Iff.rfl Iff.rfl).mp p))
   have h2: r=1∧t=0 := (nAndIff Iff.rfl Iff.rfl).mp e2
   exact Or.inr ⟨ha.trans (congrArg Int.ofNat h2.1),hb.trans (congrArg Int.ofNat h2.2)⟩
def fin4Square (a:Fin 4) : Fin 4 := ⟨(a.val*a.val)%4,Nat.mod_lt _ (by decide)⟩
theorem fin4SqNeTwo (C:PyCert) (a:Fin 4) : fin4Square a ≠ (⟨2,by decide⟩:Fin 4) := by
 intro h
 have e: (a.val*a.val)%4=2 := congrArg Fin.val h
 exact C.sqNotTwo _ ((nModEqIff _ _ _).mpr e)
end Peanlib.PythagoreanPA
#print axioms Peanlib.PythagoreanPA.absMul
#print axioms Peanlib.PythagoreanPA.tripleIff
#print axioms Peanlib.PythagoreanPA.scaleCF
#print axioms Peanlib.PythagoreanPA.unscaleCF
#print axioms Peanlib.PythagoreanPA.absParity
#print axioms Peanlib.PythagoreanPA.primitiveParityCF
#print axioms Peanlib.PythagoreanPA.sqNotTwoCF
