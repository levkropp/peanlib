import FermatFourSupport
import IntParitySupport
import ZModMinAbsSupport
import ParityReplay_b08834f2b77d044a
import ZModXgcdReplay_458331cfd9516096
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.Fermat42Aux
open Peanlib.FermatFour Peanlib.Compare Peanlib.IntParity Peanlib.IntXgcd Peanlib.ZModInt Peanlib.ZModBridge
abbrev RF (a b c:Int) : Prop := a≠0 ∧ b≠0 ∧ Int.add (Int.pow a 4) (Int.pow b 4)=Int.pow c 2
abbrev RM (a b c:Int) : Prop := RF a b c ∧ ∀ x y z:Int, RF x y z→c.natAbs≤z.natAbs
abbrev MF (a b c:Nat) : Prop := a≠0 ∧ b≠0 ∧ nq a+nq b=nsq c
abbrev MM (a b c:Nat) : Prop := MF a b c ∧ ∀ x y z:Nat,MF x y z→c≤z
abbrev GF (a b c:Nat) : Prop := nPair (a≠0) (nPair (b≠0) (nq a+nq b=nsq c))
abbrev GM (a b c:Nat) : Prop := nPair (GF a b c) (∀ x y z:Nat,GF x y z→nle c z)
abbrev GO (a:Nat) : Prop := (∀ k:Nat,a=2*k+1→False)→False
abbrev RO (a:Int) : Prop := Int.emod a 2=1
abbrev RC (a b:Int) : Prop := ∃ x y:Int,Int.add (Int.mul x a) (Int.mul y b)=1
abbrev GC (a b:Nat) : Prop := ∀ d:Nat,nDvd d a→nDvd d b→d=1
abbrev GE (p:Nat→Prop) : Prop := (∀ n:Nat,p n→False)→False
abbrev EMin := GE (fun a=>GE (fun b=>GE (fun c=>GM a b c)))
abbrev EOddMin := GE (fun a=>GE (fun b=>GE (fun c=>nPair (GM a b c) (GO a))))
abbrev EPosOddMin := GE (fun a=>GE (fun b=>GE (fun c=>nPair (GM a b c) (nPair (GO a) (nle 1 c)))))
theorem rawMag (a b c:Int) : RF a b c↔MF a.natAbs b.natAbs c.natAbs := by
  constructor
  · intro ⟨ha,hb,e⟩
    exact ⟨absNonzero a ha,absNonzero b hb,signedEqTranslate a b c e⟩
  · intro ⟨ha,hb,e⟩
    have E : Int.add (Int.pow a 4) (Int.pow b 4) = Int.ofNat (nq a.natAbs+nq b.natAbs) :=
      (congrArg (fun x=>Int.add x (Int.pow b 4)) (intFourth a)).trans (congrArg (Int.add (Int.ofNat (nq a.natAbs))) (intFourth b))
    exact ⟨fun z=>ha (congrArg Int.natAbs z),fun z=>hb (congrArg Int.natAbs z),E.trans ((congrArg Int.ofNat e).trans (intSquare c).symm)⟩
theorem graphMag (a b c:Nat) : GF a b c↔MF a b c :=
  nAndIff Iff.rfl (nAndIff Iff.rfl Iff.rfl)
theorem graphMin (a b c:Nat) : GM a b c↔MM a b c :=
  nAndIff (graphMag a b c) (forall_congr' fun x=>forall_congr' fun y=>forall_congr' fun z=>imp_congr (graphMag x y z) (nleIff c z))
theorem rawMinMag (a b c:Int) : RM a b c↔MM a.natAbs b.natAbs c.natAbs := by
  constructor
  · intro ⟨h,H⟩
    exact ⟨(rawMag a b c).mp h,fun x y z e=>H (Int.ofNat x) (Int.ofNat y) (Int.ofNat z) ((rawMag _ _ _).mpr e)⟩
  · intro ⟨h,H⟩
    exact ⟨(rawMag a b c).mpr h,fun x y z e=>H x.natAbs y.natAbs z.natAbs ((rawMag x y z).mp e)⟩
theorem rawGraph (a b c:Int) : RF a b c↔GF a.natAbs b.natAbs c.natAbs :=
  (rawMag _ _ _).trans (graphMag _ _ _).symm
theorem rawMinGraph (a b c:Int) : RM a b c↔GM a.natAbs b.natAbs c.natAbs :=
  (rawMinMag _ _ _).trans (graphMin _ _ _).symm
theorem oddGraph (a:Int) : RO a↔GO a.natAbs :=
  (oddIffCF a).symm.trans ((oddAbsCF Replay_parity_auto_b08834f2b77d044a.exportedNegative a).symm.trans (Peanlib.ENatPowCompare.nOddIff a.natAbs).symm)
theorem coGraph (a b:Int) : GC a.natAbs b.natAbs↔RC a b := by
  constructor
  · intro h
    have hg : Int.gcd a b=1 := (nCoprimeIff _ _).mp h
    have hd : Int.gcd a b∣1 := ⟨1,hg.symm.trans (Nat.mul_one _).symm⟩
    obtain ⟨x,y,E⟩ := (gcdDvdLinearCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative).mp hd
    refine ⟨x,y,?_⟩
    exact ((congrArg (fun z:Int=>z+y*b) (intMulCommXCF x a)).trans ((congrArg (fun z:Int=>a*x+z) (intMulCommXCF y b)).trans E.symm))
  · rintro ⟨x,y,E⟩
    have eq : Int.ofNat 1=a*x+b*y :=
      E.symm.trans ((congrArg (fun z:Int=>z+y*b) (intMulCommXCF x a)).trans (congrArg (fun z:Int=>a*x+z) (intMulCommXCF y b)))
    have hd : Int.gcd a b∣1 := (gcdDvdLinearCF Replay_zxgcd_auto_458331cfd9516096.exportedNegative).mpr ⟨x,y,eq⟩
    have ge : Int.gcd a b=1 := dvdEqual hd ⟨Int.gcd a b,(Nat.one_mul _).symm⟩
    exact (nCoprimeIff _ _).mpr ge
theorem absScale (k a b c:Int) :
    RF (Int.mul k a) (Int.mul k b) (Int.mul (Int.pow k 2) c)↔
    GF (k.natAbs*a.natAbs) (k.natAbs*b.natAbs) (nsq k.natAbs*c.natAbs) := by
  have ha:=absMul k a
  have hb:=absMul k b
  have hc := (absMul (Int.pow k 2) c).trans (congrArg (·*c.natAbs) (congrArg Int.natAbs (intSquare k)))
  exact ha ▸ hb ▸ hc ▸ rawGraph (Int.mul k a) (Int.mul k b) (Int.mul (Int.pow k 2) c)
abbrev MO (a:Nat) := ∃ k:Nat,a=2*k+1
abbrev MinWitness := ∃ a b c:Nat, MM a b c
abbrev OddMinWitness := ∃ a b c:Nat, MM a b c ∧ MO a
abbrev PosOddMinWitness := ∃ a b c:Nat, MM a b c ∧ MO a ∧ 0<c
theorem minWitnessMag : (∃ a b c:Int,RM a b c)↔MinWitness := by
  constructor
  · rintro ⟨a,b,c,h⟩
    exact ⟨a.natAbs,b.natAbs,c.natAbs,(rawMinMag _ _ _).mp h⟩
  · rintro ⟨a,b,c,h⟩
    exact ⟨Int.ofNat a,Int.ofNat b,Int.ofNat c,(rawMinMag _ _ _).mpr h⟩
theorem oddWitnessMag : (∃ a b c:Int,RM a b c∧RO a)↔OddMinWitness := by
  constructor
  · rintro ⟨a,b,c,h,ho⟩
    exact ⟨a.natAbs,b.natAbs,c.natAbs,(rawMinMag _ _ _).mp h,
      (Peanlib.ENatPowCompare.nOddIff _).mp ((oddGraph _).mp ho)⟩
  · rintro ⟨a,b,c,h,ho⟩
    exact ⟨Int.ofNat a,Int.ofNat b,Int.ofNat c,(rawMinMag _ _ _).mpr h,
      (oddGraph (Int.ofNat a)).mpr ((Peanlib.ENatPowCompare.nOddIff _).mpr ho)⟩
theorem nonzeroOfPos (c:Int) (h:0<c) : c≠0 := by
  intro e
  subst c
  change Int.NonNeg (Int.negSucc 0) at h
  cases h
theorem ofNatPos (c:Nat) (h:0<c) : 0<Int.ofNat c := by
  change Int.ofNat 1≤Int.ofNat c
  exact (intNatLeCF 1 c).mpr h
theorem posWitnessMag : (∃ a b c:Int,RM a b c∧RO a∧0<c)↔PosOddMinWitness := by
  constructor
  · rintro ⟨a,b,c,h,ho,hc⟩
    have ne : c≠0 := nonzeroOfPos c hc
    exact ⟨a.natAbs,b.natAbs,c.natAbs,(rawMinMag _ _ _).mp h,
      (Peanlib.ENatPowCompare.nOddIff _).mp ((oddGraph _).mp ho),Nat.pos_of_ne_zero (absNonzero c ne)⟩
  · rintro ⟨a,b,c,h,ho,hc⟩
    exact ⟨Int.ofNat a,Int.ofNat b,Int.ofNat c,(rawMinMag _ _ _).mpr h,
      (oddGraph (Int.ofNat a)).mpr ((Peanlib.ENatPowCompare.nOddIff _).mpr ho),ofNatPos c hc⟩
end Peanlib.Fermat42Aux
#print axioms Peanlib.Fermat42Aux.rawMag
#print axioms Peanlib.Fermat42Aux.graphMag
#print axioms Peanlib.Fermat42Aux.graphMin
#print axioms Peanlib.Fermat42Aux.rawMinMag
#print axioms Peanlib.Fermat42Aux.rawGraph
#print axioms Peanlib.Fermat42Aux.rawMinGraph
#print axioms Peanlib.Fermat42Aux.oddGraph
#print axioms Peanlib.Fermat42Aux.coGraph
#print axioms Peanlib.Fermat42Aux.absScale
#print axioms Peanlib.Fermat42Aux.minWitnessMag
#print axioms Peanlib.Fermat42Aux.oddWitnessMag
#print axioms Peanlib.Fermat42Aux.posWitnessMag
