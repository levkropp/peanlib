import JacobiSignedFormal
import LegendreSignedNative
namespace Peanlib.JacobiSignedNative
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.ZModBridge Peanlib.ZModExtBridge Peanlib.QuadraticHost Peanlib.QRNative Peanlib.LegendreGateway Peanlib.JacobiNative Peanlib.LegendreSignedNative
set_option maxRecDepth 16384
set_option maxHeartbeats 128000000
set_option linter.style.haveILetI false
abbrev SignedRow (p a A z:Nat) := NPair (p=0→z=0) ((p≠0)→NEx fun r=>NPair (CongPA p a (A+r)) (LGraph p r z))
abbrev JRowSigned (a A c d i z:Nat) := NEx fun p=>NPair (Cell c d i p) (SignedRow p a A z)
abbrev JGraphSigned (a A c d n z:Nat) := ProductGraph (JRowSigned a A c d) n z
abbrev GoodSigned (c d n:Nat) := ∀ i p, NLt i n→Cell c d i p→PrimePA p
abbrev MulLaw := ∀ a A b B c d n x y z:Nat, GoodSigned c d n→JGraphSigned a A c d n x→JGraphSigned b B c d n y→
    JGraphSigned (a*b+A*B) (a*B+A*b) c d n z→CongPA 3 z (x*y)
theorem checked : MulLaw := Peanlib.JacobiSignedLinks.exportedNegative

def signedJacobiCode (a:Int) (n:Nat) : Nat := prodNat ((cleanPrimeFactorsList n).map (fun p=>code p a))

theorem signedRow (p:Nat) (hp:factorPrime p) (a:Int) : SignedRow p (posPart a) (negPart a) (code p a) := by
  have pp:0<p := Nat.lt_trans (Nat.zero_lt_succ _) (factorPrimeLower _ hp)
  intro reject
  apply reject (fun e=>False.elim (Nat.ne_of_gt pp e))
  intro _
  intro no
  apply no (residue p a)
  intro deny
  exact deny (residueBalance p pp a) (signedCodeGraph p pp a)

theorem goodFromSignedTable (n c d : Nat)
    (tbl : Table c d (cleanPrimeFactorsList n).length (readNat (cleanPrimeFactorsList n))) :
    GoodSigned c d (cleanPrimeFactorsList n).length := by
  intro i p hi cell
  have live:i<(cleanPrimeFactorsList n).length := (nLtIff _ _).mp hi
  have hEq:p=readNat (cleanPrimeFactorsList n) i := cellUnique cell (tbl i hi)
  have mem:p∈cleanPrimeFactorsList n := hEq.symm ▸ readNatMem _ i live
  exact primePAFromValue p (factorMemberPrime mem)

theorem signedJacobiFromTable (a:Int) (n c d : Nat)
    (tbl : Table c d (cleanPrimeFactorsList n).length (readNat (cleanPrimeFactorsList n))) :
    JGraphSigned (posPart a) (negPart a) c d (cleanPrimeFactorsList n).length (signedJacobiCode a n) := by
  let l := cleanPrimeFactorsList n
  have rowSound : ∀ i, i<(l.map (fun p=>code p a)).length → JRowSigned (posPart a) (negPart a) c d i (readNat (l.map (fun p=>code p a)) i) := by
    intro i hi
    have live:i<l.length := mapLen _ l ▸ hi
    let p := readNat l i
    have hp : factorPrime p := factorMemberPrime (readNatMem l i live)
    intro no
    apply no p
    intro deny
    apply deny (tbl i ((nLtIff _ _).mpr live))
    exact (readMap _ l i live).symm ▸ signedRow p hp a
  exact mapLen _ l ▸ productFromRows (l.map (fun p=>code p a)) (JRowSigned (posPart a) (negPart a) c d) rowSound

theorem codedMul (a b:Int) (n:Nat) :
    decode3 (signedJacobiCode (Int.mul a b) n)=Int.mul (decode3 (signedJacobiCode a n)) (decode3 (signedJacobiCode b n)) := by
  apply Decidable.byContradiction
  intro bad
  let l := cleanPrimeFactorsList n
  apply tableExists appendLaw (readNat l) l.length
  intro c hc;apply hc
  intro d tbl
  have jmul := signedJacobiFromTable (Int.mul a b) n c d tbl
  rw [mulPos,mulNeg] at jmul
  have h := checked (posPart a) (negPart a) (posPart b) (negPart b) c d l.length
    (signedJacobiCode a n) (signedJacobiCode b n) (signedJacobiCode (Int.mul a b) n)
    (goodFromSignedTable n c d tbl) (signedJacobiFromTable a n c d tbl)
    (signedJacobiFromTable b n c d tbl) jmul
  exact bad ((residueDecode h).trans (decodeMul _ _))

def codedTarget : Prop := ∀ a b:Int, ∀ n:Nat, decode3 (signedJacobiCode (Int.mul a b) n)=
  Int.mul (decode3 (signedJacobiCode a n)) (decode3 (signedJacobiCode b n))
theorem codedProof : codedTarget := codedMul
end Peanlib.JacobiSignedNative
#print axioms Peanlib.JacobiSignedNative.checked
#print axioms Peanlib.JacobiSignedNative.signedRow
#print axioms Peanlib.JacobiSignedNative.goodFromSignedTable
#print axioms Peanlib.JacobiSignedNative.signedJacobiFromTable
#print axioms Peanlib.JacobiSignedNative.codedMul
#print axioms Peanlib.JacobiSignedNative.codedProof
