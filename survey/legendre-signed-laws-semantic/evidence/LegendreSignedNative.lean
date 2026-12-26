import LegendreSignedFormal
import JacobiNative
namespace Peanlib.LegendreSignedNative
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QRNative Peanlib.LegendreGateway Peanlib.JacobiNative
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
set_option linter.style.haveILetI false
abbrev SignedMulLaw := ∀ p a A b B r t w x y z:Nat, PrimePA p→CongPA p a (A+r)→CongPA p b (B+t)→
  CongPA p (a*b + A*B) (a*B+A*b+w)→LGraph p r x→LGraph p t y→LGraph p w z→CongPA 3 z (x*y)
abbrev ZeroLaw := ∀ p a x:Nat,LGraph p a x→NPair (x=0→DvdGraphPA p a) (DvdGraphPA p a→x=0)
abbrev ModLaw := ∀ p a b x y:Nat,CongPA p a b→LGraph p a x→LGraph p b y→x=y
theorem checked : NPair SignedMulLaw (NPair ZeroLaw ModLaw) := Peanlib.LegendreSignedLinks.exportedNegative

def posPart : Int→Nat | .ofNat n=>n | .negSucc _=>0
def negPart : Int→Nat | .ofNat _=>0 | .negSucc n=>n+1
def residue (p : Nat) (a : Int) : Nat := (Peanlib.LegendreGateway.zint p a).val
def code (p : Nat) (a : Int) : Nat := signCode (residue p a) p

theorem posNegOfNat (n : Nat) : posPart (Int.negOfNat n)=0 := by cases n <;> rfl
theorem negNegOfNat (n : Nat) : negPart (Int.negOfNat n)=n := by cases n <;> rfl

theorem mulPos (a b : Int) : posPart (Int.mul a b)=posPart a*posPart b+negPart a*negPart b := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      change a*b=a*b+0*0
      rw [Nat.zero_mul,Nat.add_zero]
    | negSucc b =>
      change posPart (Int.negOfNat (a*b.succ))=a*0+0*b.succ
      rw [posNegOfNat,Nat.mul_zero,Nat.zero_mul]
  | negSucc a =>
    cases b with
    | ofNat b =>
      change posPart (Int.negOfNat (a.succ*b))=0*b+a.succ*0
      rw [posNegOfNat,Nat.mul_zero,Nat.zero_mul]
    | negSucc b =>
      change a.succ*b.succ=0*0+a.succ*b.succ
      rw [Nat.zero_mul,Nat.zero_add]

theorem mulNeg (a b : Int) : negPart (Int.mul a b)=posPart a*negPart b+negPart a*posPart b := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b =>
      change 0=a*0+0*b
      rw [Nat.mul_zero,Nat.zero_mul]
    | negSucc b =>
      change negPart (Int.negOfNat (a*b.succ))=a*b.succ+0*0
      rw [negNegOfNat,Nat.zero_mul,Nat.add_zero]
  | negSucc a =>
    cases b with
    | ofNat b =>
      change negPart (Int.negOfNat (a.succ*b))=0*0+a.succ*b
      rw [negNegOfNat,Nat.zero_mul,Nat.zero_add]
    | negSucc b =>
      change 0=0*b.succ+a.succ*0
      rw [Nat.zero_mul,Nat.mul_zero]

theorem residueBalance (p : Nat) (pp : 0<p) (a : Int) :
    CongPA p (posPart a) (negPart a+residue p a) := by
  cases p with
  | zero => exact False.elim (Nat.not_lt_zero _ pp)
  | succ p =>
    cases a with
    | ofNat n =>
      unfold residue
      rw [Peanlib.QRLegendre.zintNat,castVal]
      intro no
      apply no 0
      intro no'
      apply no' (n/p.succ)
      change n+p.succ*0=0+n%p.succ+p.succ*(n/p.succ)
      rw [Nat.mul_zero,Nat.add_zero,Nat.zero_add,Nat.add_comm (n%p.succ)]
      exact (Peanlib.Compare.splitNat pp n).symm
    | negSucc n =>
      let q := n.succ/p.succ
      let d := n.succ%p.succ
      unfold residue Peanlib.LegendreGateway.zint
      change CongPA p.succ 0 (n.succ+((if 0≤Int.negSucc n then
        (⟨n.succ%p.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩:Fin p.succ)
      else ⟨(p.succ-n.succ%p.succ)%p.succ,Nat.mod_lt _ (Nat.succ_pos _)⟩).val))
      rw [if_neg (show ¬0≤Int.negSucc n from fun h=>by cases h)]
      change CongPA p.succ 0 (n.succ+(p.succ-d)%p.succ)
      have sp : p.succ*q+d=n.succ := Peanlib.Compare.splitNat pp n.succ
      by_cases dz : d=0
      · have self : p.succ%p.succ=0 := (Peanlib.Compare.dvdMod _ _).mp ⟨1,(Nat.mul_one _).symm⟩
        rw [dz,Nat.sub_zero,self,Nat.add_zero]
        intro no
        apply no q
        intro no'
        apply no' 0
        rw [Nat.zero_add,Nat.mul_zero,Nat.add_zero]
        rw [dz,Nat.add_zero] at sp
        exact sp
      · have dr : d<p.succ := Nat.mod_lt _ pp
        have dep : d+(p.succ-d)=p.succ := Peanlib.Compare.addSub (Nat.le_of_lt dr)
        have hlt : p.succ-d<p.succ := Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_left (Nat.pos_of_ne_zero dz)) dep
        rw [smallMod pp hlt]
        intro no
        apply no (q+1)
        intro no'
        apply no' 0
        calc
          _ = p.succ*q+p.succ := by rw [Nat.zero_add,Nat.mul_succ]
          _ = p.succ*q+(d+(p.succ-d)) := congrArg (fun k=>p.succ*q+k) dep.symm
          _ = (p.succ*q+d)+(p.succ-d) := (Nat.add_assoc _ _ _).symm
          _ = _ := by rw [sp,Nat.mul_zero,Nat.add_zero]

theorem signedCodeGraph (p : Nat) (pp:0<p) (a:Int) : LGraph p (residue p a) (code p a) :=
  signGraph p (residue p a) pp

def signResidue (p:Nat) (hp:factorPrime p) (r:ZMod p) : Int :=
  @ite Int (r=zzero p) (ZMod.decidableEq p _ _) 0
    (@ite Int (cleanSquare p r) (squareDecision p (Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower p hp)) r) 1 (-1))

theorem codeDecode (p:Nat) (hp:factorPrime p) (a:Int) : decode3 (code p a)=cleanLegendre p hp a := by
  have pp:0<p := Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp)
  have en : zint p (Int.ofNat (residue p a))=zint p a :=
    (Peanlib.QRLegendre.zintNat p (residue p a)).trans (viaVal p pp (zint p a))
  exact (decodeSign (residue p a) p hp).trans (congrArg (signResidue p hp) en)

theorem codeMul (p:Nat) (hp:factorPrime p) (a b:Int) :
    decode3 (code p (Int.mul a b))=Int.mul (decode3 (code p a)) (decode3 (code p b)) := by
  have pp:0<p := Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp)
  have hmul : CongPA p (posPart a*posPart b+negPart a*negPart b)
      (posPart a*negPart b+negPart a*posPart b+residue p (Int.mul a b)) := by
    rw [←mulPos a b,←mulNeg a b]
    exact residueBalance p pp (Int.mul a b)
  apply Decidable.byContradiction
  intro bad
  apply checked
  intro mulLaw _
  exact bad ((residueDecode (mulLaw p (posPart a) (negPart a) (posPart b) (negPart b)
    (residue p a) (residue p b) (residue p (Int.mul a b))
    (code p a) (code p b) (code p (Int.mul a b))
    (primePAFromValue p hp) (residueBalance p pp a) (residueBalance p pp b) hmul
    (signedCodeGraph p pp a) (signedCodeGraph p pp b) (signedCodeGraph p pp (Int.mul a b)))).trans (decodeMul _ _))

theorem cleanMul (p:Nat) [hp:Fact (factorPrime p)] (a b:Int) :
    cleanLegendre p hp.out (Int.mul a b)=Int.mul (cleanLegendre p hp.out a) (cleanLegendre p hp.out b) := by
  rw [←codeDecode p hp.out (Int.mul a b),←codeDecode p hp.out a,←codeDecode p hp.out b]
  exact codeMul p hp.out a b

theorem signCodeBound (a p:Nat) (pp:0<p) : signCode a p<3 := by
  unfold signCode
  rw [dif_pos pp]
  by_cases hz:a%p=0
  · rw [if_pos hz]
    decide
  · rw [if_neg hz]
    letI : Decidable (cleanSquare p (zcast p a)) := squareDecision p pp _
    by_cases hs:cleanSquare p (zcast p a)
    · rw [if_pos hs]
      decide
    · rw [if_neg hs]
      decide

theorem decodeZero (n:Nat) (h:n<3) : decode3 n=0 ↔ n=0 := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n =>
      cases n with
      | zero => decide
      | succ n => exact False.elim (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _)))) h)

theorem codeZero (p:Nat) (hp:factorPrime p) (a:Int) : code p a=0 ↔ p∣residue p a := by
  have pp:0<p := Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp)
  constructor
  · intro h
    letI : Decidable (p∣residue p a) := decidable_of_iff (residue p a%p=0) ((Peanlib.Compare.dvdMod _ _).symm)
    apply Decidable.byContradiction
    intro reject
    apply checked
    intro _ rest
    apply rest
    intro law _
    apply law p (residue p a) (code p a) (signedCodeGraph p pp a)
    intro forward _
    exact reject ((nDvdIff _ _).mp (forward h))
  · intro h
    apply Decidable.byContradiction
    intro reject
    apply checked
    intro _ rest
    apply rest
    intro law _
    apply law p (residue p a) (code p a) (signedCodeGraph p pp a)
    intro _ backward
    exact reject (backward ((nDvdIff _ _).mpr h))

theorem cleanZero (p:Nat) [hp:Fact (factorPrime p)] (a:Int) :
    cleanLegendre p hp.out a=0 ↔ zint p a=zzero p := by
  have pp:0<p := Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp.out)
  have rlt:residue p a<p := posVal (zint p a) pp
  have eRem : residue p a%p=residue p a := smallMod pp rlt
  have eqZero : p∣residue p a ↔ residue p a=0 :=
    (Peanlib.Compare.dvdMod _ _).trans ⟨fun h=>eRem.symm.trans h,fun h=>eRem.trans h⟩
  have valZero : residue p a=0 ↔ zint p a=zzero p :=
    ⟨fun h=>(posValEq _ _ pp).mp (h.trans (posZeroVal pp).symm),
     fun h=>((posValEq _ _ pp).mpr h).trans (posZeroVal pp)⟩
  have codedZero := (decodeZero _ (signCodeBound _ _ pp)).trans ((codeZero p hp.out a).trans (eqZero.trans valZero))
  exact ⟨fun h=>codedZero.mp ((codeDecode p hp.out a).trans h),
    fun h=>(codeDecode p hp.out a).symm.trans (codedZero.mpr h)⟩

def codedMulTarget : Prop := ∀ (p:Nat) [hp:Fact (factorPrime p)] (a b:Int),
    cleanLegendre p hp.out (Int.mul a b)=Int.mul (cleanLegendre p hp.out a) (cleanLegendre p hp.out b)
theorem codedMulProof : codedMulTarget := @cleanMul

def codedZeroTarget : Prop := ∀ (p:Nat) [hp:Fact (factorPrime p)] (a:Int),
    cleanLegendre p hp.out a=0 ↔ zint p a=zzero p
theorem codedZeroProof : codedZeroTarget := @cleanZero

end Peanlib.LegendreSignedNative
#print axioms Peanlib.LegendreSignedNative.checked
#print axioms Peanlib.LegendreSignedNative.mulPos
#print axioms Peanlib.LegendreSignedNative.mulNeg
#print axioms Peanlib.LegendreSignedNative.residueBalance
#print axioms Peanlib.LegendreSignedNative.codeDecode
#print axioms Peanlib.LegendreSignedNative.codeMul
#print axioms Peanlib.LegendreSignedNative.cleanMul

#print axioms Peanlib.LegendreSignedNative.signCodeBound
#print axioms Peanlib.LegendreSignedNative.decodeZero
#print axioms Peanlib.LegendreSignedNative.codeZero
#print axioms Peanlib.LegendreSignedNative.cleanZero
#print axioms Peanlib.LegendreSignedNative.codedMulTarget
#print axioms Peanlib.LegendreSignedNative.codedMulProof
#print axioms Peanlib.LegendreSignedNative.codedZeroTarget
#print axioms Peanlib.LegendreSignedNative.codedZeroProof
