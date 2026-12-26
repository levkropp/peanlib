import NatCRTSupport
import CRTProductReplay
namespace RootExtract.CRT
open RootExtract.Compare
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem crtBoundGeneral : ∀ {m n a b:Nat} (h:Nat.ModEq (Nat.gcd n m) a b), n≠0 → m≠0 → (cleanCRT n m a b h).val < Nat.lcm n m := by
  intro m n a b h hn hm
  unfold cleanCRT
  rw [dif_neg hn,dif_neg hm]
  change (match Nat.xgcd n m with | (c,d) => Int.toNat ((Int.ofNat n*c*Int.ofNat b+Int.ofNat m*d*Int.ofNat a)/Int.ofNat (Nat.gcd n m)%Int.ofNat (Nat.lcm n m))) < Nat.lcm n m
  rw [xgcdPairClean]
  change Int.toNat (crtInt n m a b%Int.ofNat (Nat.lcm n m))<Nat.lcm n m
  obtain ⟨r,e,hr,_,_⟩ := crtRemRep n m a b hn hm h
  rw [e]
  exact hr
theorem coprimeCompat (n m a b:Nat) (co:Nat.gcd n m=1) : Nat.ModEq (Nat.gcd n m) a b := by
  change a%Nat.gcd n m=b%Nat.gcd n m
  rw [co]
  exact ((dvdMod 1 a).mp ⟨a,(Nat.one_mul a).symm⟩).trans ((dvdMod 1 b).mp ⟨b,(Nat.one_mul b).symm⟩).symm
def cleanCoprimeCRT (n m:Nat) (co:Nat.gcd n m=1) (a b:Nat) : {k // Nat.ModEq n k a ∧ Nat.ModEq m k b} :=
  cleanCRT n m a b (coprimeCompat n m a b co)
theorem crtBoundCoprime : ∀ {m n:Nat} (co:Nat.gcd n m=1) (a b:Nat), n≠0 → m≠0 → (cleanCoprimeCRT n m co a b).val < n*m := by
  intro m n co a b hn hm
  have e:=lcmIdentity n m
  rw [co,Nat.one_mul] at e
  change (cleanCRT n m a b (coprimeCompat n m a b co)).val<n*m
  rw [←e]
  exact crtBoundGeneral _ hn hm
theorem crtUnique : ∀ {m n:Nat} (co:Nat.gcd n m=1) {a b z:Nat}, Nat.ModEq n z a → Nat.ModEq m z b → Nat.ModEq (n*m) z (cleanCoprimeCRT n m co a b).val := by
  intro m n co a b z hzn hzm
  let r:=cleanCoprimeCRT n m co a b
  have hn: Nat.ModEq n z r.val := hzn.trans (r.property.1).symm
  have hm: Nat.ModEq m z r.val := hzm.trans (r.property.2).symm
  have cp : Nat.Coprime n m := co
  have HH := CRTProductReplay.exportedNegative z r.val n m ((nCoprimeIff n m).mpr cp)
  exact ((nBiIff (nAndIff (nModEqIff n z r.val) (nModEqIff m z r.val)) (nModEqIff (n*m) z r.val)).mp HH).mp ⟨hn,hm⟩
end RootExtract.CRT
#print axioms RootExtract.CRT.crtBoundGeneral
#print axioms RootExtract.CRT.crtBoundCoprime
#print axioms RootExtract.CRT.crtUnique
