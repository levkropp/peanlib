import MapIntPilot
namespace Peanlib.EDSRec
open Peanlib.Compare Lean Elab Command

private theorem remCases (n:Nat):n%2=0∨n%2=1 := by
  have hlt : n%2<2 := Nat.mod_lt n (by decide)
  cases h:n%2 with
  | zero=>exact Or.inl rfl
  | succ k=>
    have h' : k+1<2 := by rw [←h];exact hlt
    have h0:k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_of_lt_succ h'))
    exact Or.inr (congrArg Nat.succ h0)

theorem evenIntMod (z:Int):z%2=0 ↔ Even z := by
  cases z with
  | ofNat n =>
    constructor
    · intro h
      have hm:n%2=0 := Int.ofNat.inj h
      obtain ⟨k,hk⟩:= (evenModClean n).mp hm
      exact ⟨Int.ofNat k,congrArg Int.ofNat hk⟩
    · rintro ⟨a,ha⟩
      cases a with
      | ofNat k=>
        have he:n=k+k := Int.ofNat.inj ha
        exact congrArg Int.ofNat ((evenModClean n).mpr ⟨k,he⟩)
      | negSucc k=>exact False.elim (Int.noConfusion ha)
  | negSucc n =>
    constructor
    · intro h
      change Int.subNatNat 2 (Nat.succ (n%2))=0 at h
      have hm:n%2=1 := (remCases n).elim (fun hz=>False.elim (by
        rw [hz] at h
        exact Nat.noConfusion (Int.ofNat.inj h))) id
      have e:2*(n/2)+1=n := (congrArg (fun t:Nat=>2*(n/2)+t) hm.symm).trans (splitNat (by decide) n)
      exact ⟨Int.negSucc (n/2),congrArg Int.negSucc (e.symm.trans (congrArg (·+1) (Nat.two_mul (n/2))))⟩
    · rintro ⟨a,ha⟩
      cases a with
      | ofNat k=>exact False.elim (Int.noConfusion ha)
      | negSucc k=>
        have hn:n=k+k+1 := Int.negSucc.inj ha
        have he:n=2*k+1 := hn.trans (congrArg (·+1) (Nat.two_mul k).symm)
        have hnot:¬Even n := fun e=>notEvenOddPA k (he ▸ e)
        have hm:n%2=1 := (remCases n).elim (fun hz=>False.elim (hnot ((evenModClean n).mp hz))) id
        change Int.subNatNat 2 (Nat.succ (n%2))=0
        rw [hm]
        rfl

def cleanIntDec (n:Int):Decidable (Even n) := decidable_of_iff (n%2=0) (evenIntMod n)
local instance (priority:=10000) intEvenInst : DecidablePred (fun n:Int=>Even n) := cleanIntDec

variable {R S:Type*} [CommRing R] [CommRing S] {F:Type*} [FunLike F R S] [RingHomClass F R S]
def complTwoCF (b c d:R) (k:Int):R :=
  (preNormIntCF (b^4) c d (k-1)^2 * preNormIntCF (b^4) c d (k+2) -
    preNormIntCF (b^4) c d (k-2) * preNormIntCF (b^4) c d (k+1)^2) * if Even k then 1 else b

def normCF (b c d:R)(n:Int):R := preNormIntCF (b^4) c d n * if Even n then b else 1

theorem exactMapComplTwo (f:F) (b c d:R)(n:Int) :
    f (complTwoCF b c d n)=complTwoCF (f b) (f c) (f d) n := by
  unfold complTwoCF
  by_cases he:Even n
  · repeat rw [if_pos he]
    repeat first | rw [map_mul] | rw [cleanMapSub] | rw [map_pow] | rw [exactMapPreInt] | rw [map_one]
  · repeat rw [if_neg he]
    repeat first | rw [map_mul] | rw [cleanMapSub] | rw [map_pow] | rw [exactMapPreInt] | rw [map_one]

theorem exactMapNorm (f:F) (b c d:R)(n:Int) :
    f (normCF b c d n)=normCF (f b) (f c) (f d) n := by
  unfold normCF
  by_cases he:Even n
  · repeat rw [if_pos he]
    repeat first | rw [map_mul] | rw [cleanMapSub] | rw [map_pow] | rw [exactMapPreInt] | rw [map_one]
  · repeat rw [if_neg he]
    repeat first | rw [map_mul] | rw [cleanMapSub] | rw [map_pow] | rw [exactMapPreInt] | rw [map_one]

#print axioms remCases
#print axioms evenIntMod
#print axioms cleanIntDec
#print axioms complTwoCF
#print axioms normCF
#print axioms exactMapComplTwo
#print axioms exactMapNorm
run_cmd do
 let e←getEnv
 let .ok true := Kernel.isDefEq e {} (mkConst `Int.instDecidablePredEven) (mkConst `Peanlib.EDSRec.cleanIntDec) | throwError "native Int deciter not equal"
 for (a,b) in [(`complEDS₂,`Peanlib.EDSRec.complTwoCF),(`normEDS,`Peanlib.EDSRec.normCF)] do
  let .ok true := Kernel.isDefEq e {} (mkConst a [Level.param `u]) (mkConst b [Level.param `u]) | throwError "native definition not equal {a}"
 IO.println "literal signed parity and normalized EDS definitions kernel equal"
end Peanlib.EDSRec
