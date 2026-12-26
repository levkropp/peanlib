import PythagoreanBaseSupport
namespace Peanlib.PythagoreanPA
open Peanlib.Compare
abbrev NGcd (a b g:Nat) := nPair (nDvd g a) (nPair (nDvd g b) (∀ d,nDvd d a→nDvd d b→nDvd d g))
structure DivCert : Prop where
 base : PyCert
 squareDvd : ∀ d a,nDvd d a→nDvd (d*d) (a*a)
 cancelSq : ∀ d a,nDvd (d*d) (a*a)→nDvd d a
 gcdDvd : ∀ a b c g,NatTriple a b c→NGcd a b g→nDvd g c
 coprimeOther : ∀ a b c,NatTriple a b c→Cp a b→Cp b c

theorem negMulNat (a b:Nat) : Int.ofNat a * Int.negOfNat b = Int.negOfNat (a*b) := by cases b <;> rfl
theorem dvdFromAbs (g:Nat) (a:Int) (h:g∣a.natAbs) : Int.ofNat g∣a := by
 cases a with
 | ofNat a =>
   obtain ⟨q,e⟩:=h
   exact ⟨Int.ofNat q,congrArg Int.ofNat e⟩
 | negSucc a =>
   obtain ⟨q,e⟩:=h
   exact ⟨Int.negOfNat q,(congrArg Int.negOfNat e).trans (negMulNat g q).symm⟩
theorem gcdDvdAbs (C:DivCert) {a b c:Int} (h:ZTriple a b c) : Int.gcd a b∣c.natAbs := by
 exact (nDvdIff _ _).mp (C.gcdDvd _ _ _ _ ((tripleIff _ _ _).mp h) ((nGcdIff _ _ _).mpr rfl))
theorem gcdDvdCF (C:DivCert) {a b c:Int} (h:ZTriple a b c) : Int.ofNat (Int.gcd a b)∣c := dvdFromAbs _ _ (gcdDvdAbs C h)
theorem coprimeOtherCF (C:DivCert) {a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) : Int.gcd b c=1 :=
 (nCoprimeIff _ _).mp (C.coprimeOther _ _ _ ((tripleIff _ _ _).mp h) ((nCoprimeIff _ _).mpr hc))
theorem natExact (g a:Nat) (hg:0<g) (h:g∣a) : g*(a/g)=a := by
 obtain ⟨q,e⟩:=h
 have s := splitNat hg a
 have qeq := (splitUnique (Nat.mod_lt a hg) hg (s.trans (e.trans (Nat.add_zero _).symm))).1
 rw [qeq]
 exact e.symm
theorem absDivExact (a:Int) (g:Nat) (hg:0<g) (h:g∣a.natAbs) : g*(a / Int.ofNat g).natAbs=a.natAbs := by
 cases a with
 | ofNat a => exact natExact g a hg h
 | negSucc a =>
   cases g with
   | zero => exact False.elim (Nat.not_lt_zero _ hg)
   | succ g =>
     change g.succ*(a/g.succ+1)=a+1
     obtain ⟨q,e⟩:=h
     cases q with
     | zero => exact False.elim (Nat.noConfusion (e.trans (Nat.mul_zero _)))
     | succ q =>
       have e2 : g.succ*q+g+1=a+1 := (Nat.mul_succ g.succ q).symm.trans e.symm
       have es : g.succ*q+g=a := Nat.succ.inj e2
       have eq := (splitUnique (Nat.mod_lt a hg) (Nat.lt_succ_self _) ((splitNat hg a).trans es.symm)).1
       rw [eq]
       exact e.symm
theorem divByZero (a:Int) : a / (Int.ofNat 0)=0 := by
 cases a with
 | negSucc a => rfl
 | ofNat a =>
   change Int.ofNat (a/0)=Int.ofNat 0
   apply congrArg Int.ofNat
   change Nat.div a 0=0
   unfold Nat.div
   rw [dif_neg (Nat.not_lt_zero 0)]
theorem normalizeCF (C:DivCert) {a b c:Int} (h:ZTriple a b c) : ZTriple (a/Int.ofNat (Int.gcd a b)) (b/Int.ofNat (Int.gcd a b)) (c/Int.ofNat (Int.gcd a b)) := by
 let g:= Int.gcd a b
 change ZTriple (a/Int.ofNat g) (b/Int.ofNat g) (c/Int.ofNat g)
 by_cases hg:g=0
 · rw [hg,divByZero,divByZero,divByZero]
   exact zeroCF C.base
 · have gp:=Nat.pos_of_ne_zero hg
   have gg:greatest a.natAbs b.natAbs g:= (greatestIff _ _ _).mpr rfl
   have qa:=absDivExact a g gp gg.1
   have qb:=absDivExact b g gp gg.2.1
   have qc:=absDivExact c g gp (gcdDvdAbs C h)
   apply (tripleIff _ _ _).mpr
   apply C.base.unscale _ _ _ g hg
   rw [qa,qb,qc]
   exact (tripleIff _ _ _).mp h
end Peanlib.PythagoreanPA
#print axioms Peanlib.PythagoreanPA.gcdDvdCF
#print axioms Peanlib.PythagoreanPA.coprimeOtherCF
#print axioms Peanlib.PythagoreanPA.normalizeCF
