import PythagoreanGeneralSupport
namespace Peanlib.PythagoreanPA
open Peanlib.Compare
abbrev OppParity (m n:Int) := m%2=0∧n%2=1∨m%2=1∧n%2=0
structure CoprimeCert : Prop where
 gen : GeneralCert
 diffNotTwo : ∀ m n d r t:Nat,n*n+d=m*m  →  nRem m 2 r  →  nRem n 2 t  →  r ≠ t  →  nDvd 2 d  →  False
 sumNotTwo : ∀ m n r t:Nat,nRem m 2 r  →  nRem n 2 t  →  r+t=1  →  nDvd 2 (m*m+n*n)  →  False
 diffProd : ∀ m n d r t:Nat,Cp m n  →  n*n+d=m*m  →  nRem m 2 r  →  nRem n 2 t  →  r ≠ t  →  Cp d ((2*m)*n)
 diffSum : ∀ m n d r t:Nat,Cp m n  →  n*n+d=m*m  →  nRem m 2 r  →  nRem n 2 t  →  r+t=1  →  Cp d (m*m+n*n)

def FullPrimitive (a b c:Int) : Prop := ∃ m n:Int,
 (a=sqPow m-sqPow n∧b=2*m*n∨a=2*m*n∧b=sqPow m-sqPow n) ∧
 (c=sqPow m+sqPow n∨c=-(sqPow m+sqPow n)) ∧ Int.gcd m n=1 ∧ OppParity m n

theorem absOppParity (C:CoprimeCert) (m n:Int) (h:OppParity m n) : (m.natAbs%2 ≠ n.natAbs%2) ∧ (m.natAbs%2+n.natAbs%2=1) := by
 have em:=absParity C.gen.prim.cls.div.base m
 have en:=absParity C.gen.prim.cls.div.base n
 cases h with
 | inl h =>
   have hm:=Int.ofNat.inj (em.symm.trans h.1)
   have hn:=Int.ofNat.inj (en.symm.trans h.2)
   rw [hm,hn];exact ⟨by decide,rfl⟩
 | inr h =>
   have hm:=Int.ofNat.inj (em.symm.trans h.1)
   have hn:=Int.ofNat.inj (en.symm.trans h.2)
   rw [hm,hn];exact ⟨by decide,rfl⟩
theorem coprimeDiffProdCF (C:CoprimeCert) (m n:Int) (hc:Int.gcd m n=1) (hp:OppParity m n) : Int.gcd (sqPow m-sqPow n) (2*m*n)=1 := by
 let d:=(Peanlib.CheckedQuad.Difference.value (m.natAbs*m.natAbs) (n.natAbs*n.natAbs)).natAbs
 have hd:(sqPow m-sqPow n).natAbs=d := by rw [squarePowAbs,squarePowAbs,diffNat]
 have he:(2*m*n).natAbs=(2*m.natAbs)*n.natAbs := by rw [absMul,absMul];rfl
 have h:=absOppParity C m n hp
 change Nat.gcd (sqPow m-sqPow n).natAbs (2*m*n).natAbs=1
 rw [hd,he]
 cases diffAbsSplit (m.natAbs*m.natAbs) (n.natAbs*n.natAbs) with
 | inl e =>
   exact (nCoprimeIff _ _).mp (C.diffProd _ _ d _ _ ((nCoprimeIff _ _).mpr hc) e.symm ((nmodIff _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl) h.1)
 | inr e =>
   have cp:=coprimeSwapNat m.natAbs n.natAbs hc
   have z:Nat.gcd d ((2*n.natAbs)*m.natAbs)=1 := (nCoprimeIff _ _).mp (C.diffProd _ _ d _ _ ((nCoprimeIff _ _).mpr cp) e.symm ((nmodIff _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl) (fun e=>h.1 e.symm))
   rw [mulAssoc 2 m.natAbs n.natAbs,Nat.mul_comm m.natAbs n.natAbs,← mulAssoc]
   exact z

theorem coprimeDiffSumCF (C:CoprimeCert) (m n:Int) (hc:Int.gcd m n=1) (hp:OppParity m n) : Int.gcd (sqPow m-sqPow n) (sqPow m+sqPow n)=1 := by
 let d:=(Peanlib.CheckedQuad.Difference.value (m.natAbs*m.natAbs) (n.natAbs*n.natAbs)).natAbs
 have hd:(sqPow m-sqPow n).natAbs=d := by rw [squarePowAbs,squarePowAbs,diffNat]
 have h:=absOppParity C m n hp
 change Nat.gcd (sqPow m-sqPow n).natAbs (sqPow m+sqPow n).natAbs=1
 rw [hd,squarePowAbs,squarePowAbs]
 change Nat.gcd d (m.natAbs*m.natAbs+n.natAbs*n.natAbs)=1
 cases diffAbsSplit (m.natAbs*m.natAbs) (n.natAbs*n.natAbs) with
 | inl e => exact (nCoprimeIff _ _).mp (C.diffSum _ _ d _ _ ((nCoprimeIff _ _).mpr hc) e.symm ((nmodIff _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl) h.2)
 | inr e =>
   have cp:=coprimeSwapNat m.natAbs n.natAbs hc
   rw [Nat.add_comm (m.natAbs*m.natAbs) (n.natAbs*n.natAbs)]
   exact (nCoprimeIff _ _).mp (C.diffSum _ _ d _ _ ((nCoprimeIff _ _).mpr cp) e.symm ((nmodIff _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl) ((Nat.add_comm _ _).trans h.2))

theorem fullCoprimeCF (C:CoprimeCert) (a b c:Int) : ZTriple a b c∧Int.gcd a b=1  ↔  FullPrimitive a b c := by
 constructor
 · intro h
   obtain ⟨m,n,e,hg,hp⟩:=primitiveCF C.gen.prim h.1 h.2
   refine ⟨m,n,e,?_,hg,hp⟩
   have basic:=parameterTripleCF C.gen m n
   cases e with
   | inl e =>
     rw [← e.1,← e.2] at basic
     exact eqOrNegOfSqCF C.gen _ _ (h.1.symm.trans basic)
   | inr e =>
     rw [← e.2,← e.1] at basic
     exact eqOrNegOfSqCF C.gen _ _ (h.1.symm.trans (commCF C.gen.prim.cls.div.base basic))
 · intro h
   obtain ⟨m,n,e,f,hg,hp⟩:=h
   have basic:=parameterTripleCF C.gen m n
   have zneg:=negThird basic
   have co:=coprimeDiffProdCF C m n hg hp
   cases e with
   | inl e =>
     rw [← e.1,← e.2] at basic zneg co
     exact ⟨Or.elim f (fun e=>e.symm ▸ basic) (fun e=>e.symm ▸ zneg),co⟩
   | inr e =>
     rw [← e.2,← e.1] at basic zneg co
     refine ⟨Or.elim f (fun e=>e.symm ▸ commCF C.gen.prim.cls.div.base basic) (fun e=>e.symm ▸ commCF C.gen.prim.cls.div.base zneg),?_⟩
     exact coprimeSwapNat b.natAbs a.natAbs co
end Peanlib.PythagoreanPA
#print axioms Peanlib.PythagoreanPA.coprimeDiffProdCF
#print axioms Peanlib.PythagoreanPA.coprimeDiffSumCF
#print axioms Peanlib.PythagoreanPA.fullCoprimeCF
