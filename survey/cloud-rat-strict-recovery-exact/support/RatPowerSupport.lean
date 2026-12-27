import RatPowerGraph
import NNRatInverseSupport
import NNRatSignedNormalizeSupport
namespace Peanlib.RatPowerSupport
open Peanlib.RatPowerCompare Peanlib.RatCoreBridge Peanlib.RatSignedNormalizeBridge Peanlib.NNRatInverseSupport

abbrev PowG (a n z : Nat) := nTrace (fun _ x => x*a) n z
abbrev NCoprime (a b : Nat) := ∀ d, nDvd d a → nDvd d b → d=1
abbrev Total := ∀ a n, nEx (PowG a n)
abbrev PowCert := nPair Total (∀ a b n x y : Nat, NCoprime a b → PowG a n x → PowG b n y → NCoprime x y)

theorem graphTotal (cert : PowCert) : Total :=
  fun a n no => cert (fun h _ => h a n no)

theorem coprimePow (cert : PowCert) (a b n : Nat) (h : Nat.Coprime a b) : Nat.Coprime (Nat.pow a n) (Nat.pow b n) := by
  apply (nCoprimeIff _ _).mp
  intro d da db
  apply Decidable.byContradiction
  intro ne
  apply cert
  intro _ co
  have pa := (nPowerIff (graphTotal cert) a n _).mpr rfl
  have pb := (nPowerIff (graphTotal cert) b n _).mpr rfl
  exact ne (co a b n _ _ ((nCoprimeIff _ _).mpr h) pa pb d da db)

theorem absPow (z : Int) (n : Nat) : (Int.pow z n).natAbs=Nat.pow z.natAbs n := by
  cases z with
  | ofNat k => rfl
  | negSucc k =>
    change (if n % 2 = 0 then Int.ofNat (Nat.pow (k+1) n) else Int.neg (Int.ofNat (Nat.pow (k+1) n))).natAbs = Nat.pow (k+1) n
    split
    · rfl
    · exact absNeg (Int.ofNat (Nat.pow (k+1) n))

theorem denPowPos (d n : Nat) (hd : 0<d) : 0<Nat.pow d n := by
  induction n with
  | zero => exact Nat.succ_pos 0
  | succ n ih => exact Nat.mul_pos ih hd

def rpow (cert : PowCert) (q : Rat) (n : Nat) : Rat :=
  ⟨Int.pow q.num n, Nat.pow q.den n,
   fun e => Nat.not_lt_zero 0 (Eq.mp (congrArg (fun d : Nat => 0<d) e) (denPowPos q.den n (denPos q))),
   Eq.mpr (congrArg (fun x : Nat => Nat.Coprime x (Nat.pow q.den n)) (absPow q.num n)) (coprimePow cert q.num.natAbs q.den n q.reduced)⟩

theorem powNorm (cert : PowCert) (q : Rat) (n : Nat) :
    rpow cert q n=normSigned (Int.pow q.num n) (Nat.pow q.den n) :=
  (normSignedCoprime _ _ (rpow cert q n).den_nz (rpow cert q n).reduced).symm

def nnPow (cert : PowCert) (q : NNQ) (n : Nat) : NNQ :=
  ⟨rpow cert q.val n, nonnegNatNum _ (Nat.pow (nnnum q) n)
    (congrArg (fun z : Int => Int.pow z n) (nnNumInt q).symm)⟩

def rzpow (cert : PowCert) (q : Rat) (i : Int) : Rat :=
  match i with | .ofNat n => rpow cert q n | .negSucc n => rinv (rpow cert q (n+1))

def nnzpow (cert : PowCert) (q : NNQ) (i : Int) : NNQ :=
  ⟨rzpow cert q.val i, by
    cases i with
    | ofNat n => exact (nnPow cert q n).property
    | negSucc n => exact (nninv (nnPow cert q (n+1))).property⟩

theorem coeZPow (cert : PowCert) (q : NNQ) (i : Int) :
    (nnzpow cert q i).val=rzpow cert q.val i := by cases i <;> rfl
end Peanlib.RatPowerSupport
#print axioms Peanlib.RatPowerSupport.graphTotal
#print axioms Peanlib.RatPowerSupport.coprimePow
#print axioms Peanlib.RatPowerSupport.absPow
#print axioms Peanlib.RatPowerSupport.denPowPos
#print axioms Peanlib.RatPowerSupport.rpow
#print axioms Peanlib.RatPowerSupport.powNorm
#print axioms Peanlib.RatPowerSupport.nnPow
#print axioms Peanlib.RatPowerSupport.rzpow
#print axioms Peanlib.RatPowerSupport.nnzpow
#print axioms Peanlib.RatPowerSupport.coeZPow
