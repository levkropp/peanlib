import PythagoreanClassSupport
namespace Peanlib.PythagoreanPA
open Peanlib.Compare Peanlib.CheckedQuad.Signed
abbrev NParam (a b c m n:Nat) := nPair (a=2*(m*n)) (nPair (b+n*n=m*m) (nPair (c=m*m+n*n) (Cp m n)))
abbrev PlainParam (a b c m n:Nat) := (a=2*(m*n)) ∧ (b+n*n=m*m) ∧ (c=m*m+n*n) ∧ Nat.gcd m n=1
structure ParamCert : Prop where
 cls : ClassCert
 squareFactors : ∀ a b z,Cp a b → a*b=z*z → NEx fun m=>NEx fun n=>nPair (a=m*m) (b=n*n)
 squareModTwo : ∀ a r,nRem a 2 r → nMod 2 (a*a) r
 oddHyp : ∀ a b c r,NatTriple a b c → nRem a 2 0 → nRem b 2 1 → nRem c 2 r → r=1
 params : ∀ a b c,NatTriple a b c → Cp a b → nRem a 2 0 → nRem b 2 1 → NEx fun m=>NEx fun n=>NParam a b c m n
 parity : ∀ m n b r t,b+n*n=m*m → nRem b 2 1 → nRem m 2 r → nRem n 2 t → (nPair (r=0) (t=1) → False) → nPair (r=1) (t=0)
 normCp : ∀ a b g x y,NGcd a b g → g ≠ 0 → g*x=a → g*y=b → Cp x y

-- Bounded, exhaustive constructive search, not an unrestricted existential elimination.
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
theorem squareAbove (a:Nat) : a≤a*a := by
 cases a with
 | zero => exact Nat.le_refl _
 | succ a =>
   have h:=Nat.mul_le_mul_left a.succ (Nat.succ_le_succ (Nat.zero_le a))
   rw [Nat.mul_one] at h
   exact h

theorem paramRealize (C:ParamCert) (a b c:Nat) (h:NatTriple a b c) (hc:Nat.gcd a b=1) (ha:a%2=0) (hb:b%2=1) : ∃ m n,PlainParam a b c m n := by
 have H:=C.params a b c h ((nCoprimeIff _ _).mpr hc) ((nmodIff _ _ _).mpr ha.symm) ((nmodIff _ _ _).mpr hb.symm)
 let p (m n:Nat) := PlainParam a b c m n
 have dp (m n:Nat) : Decidable (p m n) := by unfold p PlainParam;infer_instance
 let d : Decidable (∃ m,m≤c∧∃ n,n≤c∧p m n) := boundedDec (fun m=>∃ n,n≤c∧p m n) (fun m=>boundedDec (p m) (dp m) c) c
 letI := d
 have bounded : ∃ m,m≤c∧∃ n,n≤c∧p m n := by
   apply Decidable.byContradiction
   intro no
   apply H
   intro m hm
   apply hm
   intro n hn
   apply hn
   intro e rest
   apply rest
   intro leg rest
   apply rest
   intro hyp co
   have mb:m≤c := Nat.le_trans (squareAbove m) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq hyp.symm))
   have nb:n≤c := Nat.le_trans (squareAbove n) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq hyp.symm))
   exact no ⟨m,mb,n,nb,e,leg,hyp,(nCoprimeIff _ _).mp co⟩
 obtain ⟨m,_,n,_,h⟩:=bounded
 exact ⟨m,n,h⟩

theorem parameterParity (C:ParamCert) {m n b:Nat} (h:b+n*n=m*m) (hb:b%2=1) : m%2=0∧n%2=1∨m%2=1∧n%2=0 := by
 let r:=m%2
 let t:=n%2
 have e:=C.parity m n b r t h ((nmodIff _ _ _).mpr hb.symm) ((nmodIff _ _ _).mpr rfl) ((nmodIff _ _ _).mpr rfl)
 by_cases h1:r=0∧t=1
 · exact Or.inl h1
 · exact Or.inr ((nAndIff Iff.rfl Iff.rfl).mp (e (fun p=>h1 ((nAndIff Iff.rfl Iff.rfl).mp p))))

def chooseSign (a:Int) (n:Nat) : Int := match a with
 | .ofNat _ => Int.ofNat n
 | .negSucc _ => Int.negOfNat n
theorem chooseSignAbs (a:Int) (n:Nat) : (chooseSign a n).natAbs=n := by
 cases a with
 | ofNat a => rfl
 | negSucc a => exact ofNatAbsNeg n
theorem chooseSignMul (a:Int) (m n:Nat) (h:a.natAbs=2*(m*n)) : a=Int.ofNat 2*Int.ofNat m*chooseSign a n := by
 cases a with
 | ofNat a => exact congrArg Int.ofNat (h.trans (Peanlib.Compare.mulAssoc 2 m n).symm)
 | negSucc a => exact (congrArg Int.negOfNat (h.trans (Peanlib.Compare.mulAssoc 2 m n).symm)).trans (negMulNat (2*m) n).symm

theorem squarePowAbs (a:Int) : sqPow a=Int.ofNat (a.natAbs*a.natAbs) := by
 cases a with
 | ofNat a => change Int.ofNat ((1*a)*a)=Int.ofNat (a*a);rw [Nat.one_mul]
 | negSucc a => change Int.ofNat ((1*(a+1))*(a+1))=Int.ofNat ((a+1)*(a+1));rw [Nat.one_mul]
theorem diffNat (m n:Nat) : Int.ofNat m-Int.ofNat n=Peanlib.CheckedQuad.Difference.value m n := by
 cases n with
 | succ n => rfl
 | zero =>
   rw [Int.sub_eq_add_neg]
   change Int.ofNat m=Peanlib.CheckedQuad.Difference.value m 0
   exact (Peanlib.CheckedQuad.Difference.pos m).symm
open Peanlib.CheckedQuad.Difference in
theorem diffValue (b m n:Nat) (h:b+n*n=m*m) : value (m*m) (n*n)=Int.ofNat b := by
 rw [← pos]
 exact (eq _ _ _ _).mpr ((Nat.add_zero _).trans (h.symm.trans (Nat.add_comm _ _)))
theorem paritySigned (C:ParamCert) {m n:Nat} (a:Int) (p:m%2=0∧n%2=1∨m%2=1∧n%2=0) :
   (Int.ofNat m)%2=0∧(chooseSign a n)%2=1∨(Int.ofNat m)%2=1∧(chooseSign a n)%2=0 := by
 have hn:=absParity C.cls.div.base (chooseSign a n)
 rw [chooseSignAbs] at hn
 cases p with
 | inl p => exact Or.inl ⟨congrArg Int.ofNat p.1,hn.trans (congrArg Int.ofNat p.2)⟩
 | inr p => exact Or.inr ⟨congrArg Int.ofNat p.1,hn.trans (congrArg Int.ofNat p.2)⟩
theorem coprimeSwapNat (a b:Nat) (h:Nat.gcd a b=1) : Nat.gcd b a=1 :=
 (nCoprimeIff _ _).mp (fun d db da=>(nCoprimeIff _ _).mpr h d da db)
theorem primitiveFromNat (C:ParamCert) (a b:Int) (m n:Nat) (ha:a.natAbs=2*(m*n)) (hb:b.natAbs+n*n=m*m) (hc:Nat.gcd m n=1)
 (hp:m%2=0∧n%2=1∨m%2=1∧n%2=0) : Primitive a b := by
 cases b with
 | ofNat b =>
   refine ⟨Int.ofNat m,chooseSign a n,Or.inr ⟨chooseSignMul a m n ha,?_⟩,?_,paritySigned C a hp⟩
   · rw [squarePowAbs,squarePowAbs,chooseSignAbs]
     change Int.ofNat b=Int.ofNat (m*m)-Int.ofNat (n*n)
     rw [diffNat]
     exact (diffValue b m n hb).symm
   · change Nat.gcd m (chooseSign a n).natAbs=1
     rw [chooseSignAbs];exact hc
 | negSucc b =>
   have ha' : a.natAbs=2*(n*m) := ha.trans (congrArg (2*·) (Nat.mul_comm _ _))
   have hp' : n%2=0∧m%2=1∨n%2=1∧m%2=0 := Or.elim hp (fun h=>Or.inr ⟨h.2,h.1⟩) (fun h=>Or.inl ⟨h.2,h.1⟩)
   refine ⟨Int.ofNat n,chooseSign a m,Or.inr ⟨chooseSignMul a n m ha',?_⟩,?_,paritySigned C a hp'⟩
   · rw [squarePowAbs,squarePowAbs,chooseSignAbs]
     change Int.negSucc b=Int.ofNat (n*n)-Int.ofNat (m*m)
     rw [diffNat,Peanlib.CheckedQuad.Difference.flip,diffValue (b+1) m n hb]
     rfl
   · change Nat.gcd n (chooseSign a m).natAbs=1
     rw [chooseSignAbs];exact coprimeSwapNat m n hc

theorem primitiveEvenOddCF (C:ParamCert) {a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) (ha:a%2=0) (hb:b%2=1) : Primitive a b := by
 have ea:=Int.ofNat.inj ((absParity C.cls.div.base a).symm.trans ha)
 have eb:=Int.ofNat.inj ((absParity C.cls.div.base b).symm.trans hb)
 obtain ⟨m,n,hm⟩:=paramRealize C a.natAbs b.natAbs c.natAbs ((tripleIff _ _ _).mp h) hc ea eb
 exact primitiveFromNat C a b m n hm.1 hm.2.1 hm.2.2.2 (parameterParity C hm.2.1 eb)
theorem primitiveSwap {a b:Int} (h:Primitive b a) : Primitive a b := by
 obtain ⟨m,n,p,hg,hp⟩:=h
 exact ⟨m,n,Or.elim p (fun h=>Or.inr ⟨h.2,h.1⟩) (fun h=>Or.inl ⟨h.2,h.1⟩),hg,hp⟩
theorem primitiveOddCF (C:ParamCert) {a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) (hb:b%2=1) : Primitive a b := by
 cases primitiveParityCF C.cls.div.base h hc with
 | inl h1 => exact primitiveEvenOddCF C h hc h1.1 hb
 | inr h2 => exact False.elim (Nat.noConfusion (Int.ofNat.inj (h2.2.symm.trans hb)))
theorem primitiveCF (C:ParamCert) {a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) : Primitive a b := by
 cases primitiveParityCF C.cls.div.base h hc with
 | inl p => exact primitiveEvenOddCF C h hc p.1 p.2
 | inr p => exact primitiveSwap (primitiveEvenOddCF C (commCF C.cls.div.base h) (coprimeSwapNat _ _ hc) p.2 p.1)
theorem classifiedCF (C:ParamCert) {a b c:Int} (h:ZTriple a b c) : Classified a b := by
 let g:=Int.gcd a b
 have gg:greatest a.natAbs b.natAbs g:=(greatestIff _ _ _).mpr rfl
 by_cases hz:g=0
 · obtain ⟨u,hu⟩:=gg.1
   obtain ⟨v,hv⟩:=gg.2.1
   rw [hz,Nat.zero_mul] at hu hv
   have ha:=absZero a hu
   have hb:=absZero b hv
   subst a;subst b
   exact ⟨0,1,0,Or.inl ⟨rfl,rfl⟩,rfl⟩
 · have gp:=Nat.pos_of_ne_zero hz
   have qa:=absDivExact a g gp gg.1
   have qb:=absDivExact b g gp gg.2.1
   have G:= (nGcdIff a.natAbs b.natAbs g).mpr rfl
   have cp: Int.gcd (a/Int.ofNat g) (b/Int.ofNat g)=1 := (nCoprimeIff _ _).mp (C.normCp _ _ _ _ _ G hz qa qb)
   exact normPrimitiveToClassCF C.cls (primitiveCF C (normalizeCF C.cls.div h) cp)
def Precise (a b c:Int) : Prop := ∃ m n:Int,
 a=sqPow m-sqPow n ∧ b=2*m*n ∧ c=sqPow m+sqPow n ∧ Int.gcd m n=1 ∧ (m%2=0∧n%2=1∨m%2=1∧n%2=0) ∧ 0≤m

theorem intPositiveAbs (z:Int) (h:0<z) : z=Int.ofNat z.natAbs := by
 cases z with
 | ofNat n => rfl
 | negSucc n => change (Int.negSucc (n+1)).NonNeg at h;cases h
theorem preciseFromNat (C:ParamCert) (a b c:Int) (m n:Nat) (ha:a.natAbs=2*(m*n)) (hb:b.natAbs+n*n=m*m) (hz:c.natAbs=m*m+n*n) (hc:Nat.gcd m n=1)
 (hp:m%2=0∧n%2=1∨m%2=1∧n%2=0) (hzpos:0<c) : Precise b a c := by
 cases b with
 | ofNat b =>
   refine ⟨Int.ofNat m,chooseSign a n,?_,chooseSignMul a m n ha,?_,?_,paritySigned C a hp,Int.ofNat_nonneg _⟩
   · rw [squarePowAbs,squarePowAbs,chooseSignAbs]
     change Int.ofNat b=Int.ofNat (m*m)-Int.ofNat (n*n)
     rw [diffNat]
     exact (diffValue b m n hb).symm
   · rw [squarePowAbs,squarePowAbs,chooseSignAbs]
     change c=Int.ofNat (m*m+n*n)
     exact (intPositiveAbs c hzpos).trans (congrArg Int.ofNat hz)
   · change Nat.gcd m (chooseSign a n).natAbs=1
     rw [chooseSignAbs];exact hc
 | negSucc b =>
   have ha' : a.natAbs=2*(n*m) := ha.trans (congrArg (2*·) (Nat.mul_comm _ _))
   have hp' : n%2=0∧m%2=1∨n%2=1∧m%2=0 := Or.elim hp (fun h=>Or.inr ⟨h.2,h.1⟩) (fun h=>Or.inl ⟨h.2,h.1⟩)
   refine ⟨Int.ofNat n,chooseSign a m,?_,chooseSignMul a n m ha',?_,?_,paritySigned C a hp',Int.ofNat_nonneg _⟩
   · rw [squarePowAbs,squarePowAbs,chooseSignAbs]
     change Int.negSucc b=Int.ofNat (n*n)-Int.ofNat (m*m)
     rw [diffNat,Peanlib.CheckedQuad.Difference.flip,diffValue (b+1) m n hb]
     rfl
   · rw [squarePowAbs,squarePowAbs,chooseSignAbs]
     change c=Int.ofNat (n*n+m*m)
     exact (intPositiveAbs c hzpos).trans (congrArg Int.ofNat (hz.trans (Nat.add_comm _ _)))
   · change Nat.gcd n (chooseSign a m).natAbs=1
     rw [chooseSignAbs];exact coprimeSwapNat m n hc
theorem preciseCF (C:ParamCert) {a b c:Int} (h:ZTriple a b c) (hc:Int.gcd a b=1) (ha:a%2=1) (hz:0<c) : Precise a b c := by
 have hb:b%2=0 := by
   cases primitiveParityCF C.cls.div.base h hc with
   | inl h1 => exact False.elim (Nat.noConfusion (Int.ofNat.inj (h1.1.symm.trans ha)))
   | inr h2 => exact h2.2
 have ea:=Int.ofNat.inj ((absParity C.cls.div.base b).symm.trans hb)
 have eb:=Int.ofNat.inj ((absParity C.cls.div.base a).symm.trans ha)
 obtain ⟨m,n,hm⟩:=paramRealize C b.natAbs a.natAbs c.natAbs ((tripleIff _ _ _).mp (commCF C.cls.div.base h)) (coprimeSwapNat _ _ hc) ea eb
 exact preciseFromNat C b a c m n hm.1 hm.2.1 hm.2.2.1 hm.2.2.2 (parameterParity C hm.2.1 eb) hz
end Peanlib.PythagoreanPA
#print axioms Peanlib.PythagoreanPA.boundedDec
#print axioms Peanlib.PythagoreanPA.paramRealize
#print axioms Peanlib.PythagoreanPA.primitiveFromNat
#print axioms Peanlib.PythagoreanPA.primitiveCF
#print axioms Peanlib.PythagoreanPA.classifiedCF

#print axioms Peanlib.PythagoreanPA.preciseCF
