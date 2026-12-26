import PythagoreanCoprimeSupport
namespace Peanlib.PythagoreanPA
open Peanlib.Compare
structure OddHalfCert : Prop where
 cop : CoprimeCert
 oddDvd : ∀ m n d:Nat,n*n+d=m*m  →  nRem m 2 1  →  nRem n 2 1  →  nPair (nDvd 2 (m*m+n*n)) (nDvd 4 d)
 oddHalf : ∀ m n d q s:Nat,Cp m n  →  nRem m 2 1  →  nRem n 2 1  →  n*n+d=m*m  →  2*q=d  →  2*s=m*m+n*n  →  nPair (nDvd 2 q) (Cp q s)

theorem divFourToTwo {a:Nat} (h:4∣a) : 2∣a := by
 obtain ⟨q,e⟩:=h
 exact ⟨2*q,e.trans (mulAssoc 2 2 q)⟩
theorem natRemZeroDvd {a g:Nat} (gp:0<g) (h:g∣a) : a%g=0 := by
 have e := (splitNat gp a).trans (natExact g a gp h).symm
 exact (splitUnique (Nat.mod_lt _ gp) gp (e.trans (Nat.add_zero _).symm)).2

theorem oddHalfCF (C:OddHalfCert) (m n:Int) (hc:Int.gcd m n=1) (hm:m%2=1) (hn:n%2=1) :
 (2:Int)∣sqPow m+sqPow n ∧ (2:Int)∣sqPow m-sqPow n ∧ (sqPow m-sqPow n)/2%2=0 ∧ Int.gcd ((sqPow m-sqPow n)/2) ((sqPow m+sqPow n)/2)=1 := by
 let d:=(Peanlib.CheckedQuad.Difference.value (m.natAbs*m.natAbs) (n.natAbs*n.natAbs)).natAbs
 let s:=m.natAbs*m.natAbs+n.natAbs*n.natAbs
 have hd:(sqPow m-sqPow n).natAbs=d := by rw [squarePowAbs,squarePowAbs,diffNat]
 have hs:(sqPow m+sqPow n).natAbs=s := by rw [squarePowAbs,squarePowAbs];rfl
 have em:=Int.ofNat.inj ((absParity C.cop.gen.prim.cls.div.base m).symm.trans hm)
 have en:=Int.ofNat.inj ((absParity C.cop.gen.prim.cls.div.base n).symm.trans hn)
 have nm:nRem m.natAbs 2 1 := (nmodIff _ _ _).mpr em.symm
 have nn:nRem n.natAbs 2 1 := (nmodIff _ _ _).mpr en.symm
 have dv:2∣s ∧ 4∣d := by
   cases diffAbsSplit (m.natAbs*m.natAbs) (n.natAbs*n.natAbs) with
   | inl e => exact (nAndIff (nDvdIff _ _) (nDvdIff _ _)).mp (C.oddDvd _ _ d e.symm nm nn)
   | inr e =>
     have h := (nAndIff (nDvdIff _ _) (nDvdIff _ _)).mp (C.oddDvd _ _ d e.symm nn nm)
     refine ⟨?_,h.2⟩
     change 2∣m.natAbs*m.natAbs+n.natAbs*n.natAbs
     rw [Nat.add_comm]
     exact h.1
 have dd:2∣(sqPow m-sqPow n).natAbs := hd.symm ▸ divFourToTwo dv.2
 have ds:2∣(sqPow m+sqPow n).natAbs := hs.symm ▸ dv.1
 let q:=((sqPow m-sqPow n)/2).natAbs
 let t:=((sqPow m+sqPow n)/2).natAbs
 have eqQ:2*q=d := (absDivExact (sqPow m-sqPow n) 2 (Nat.succ_pos 1) dd).trans hd
 have eqS:2*t=s := (absDivExact (sqPow m+sqPow n) 2 (Nat.succ_pos 1) ds).trans hs
 have hpair : 2∣q ∧ Nat.gcd q t=1 := by
   cases diffAbsSplit (m.natAbs*m.natAbs) (n.natAbs*n.natAbs) with
   | inl e => exact (nAndIff (nDvdIff _ _) (nCoprimeIff _ _)).mp (C.oddHalf _ _ d q t ((nCoprimeIff _ _).mpr hc) nm nn e.symm eqQ eqS)
   | inr e =>
     have hG := coprimeSwapNat m.natAbs n.natAbs hc
     have eqS':2*t=n.natAbs*n.natAbs+m.natAbs*m.natAbs := eqS.trans (Nat.add_comm _ _)
     exact (nAndIff (nDvdIff _ _) (nCoprimeIff _ _)).mp (C.oddHalf _ _ d q t ((nCoprimeIff _ _).mpr hG) nn nm e.symm eqQ eqS')
 have mod0 := (absParity C.cop.gen.prim.cls.div.base ((sqPow m-sqPow n)/2)).trans (congrArg Int.ofNat (natRemZeroDvd (Nat.succ_pos 1) hpair.1))
 exact ⟨dvdFromAbs 2 _ ds,dvdFromAbs 2 _ dd,mod0,hpair.2⟩
end Peanlib.PythagoreanPA
#print axioms Peanlib.PythagoreanPA.oddHalfCF
