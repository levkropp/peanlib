import BertrandConclusionBase
import BertrandMainBase
import KummerChooseShared
namespace Peanlib.BertrandUpperExact
open KummerVal.Compare Peanlib.BertrandExact Peanlib.BertrandMainExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev cleanChoose := KummerChoose.Compare.chooseNat
abbrev CGraph (n k c:Nat) := KummerChoose.Compare.nChoose n k c
abbrev NoPrimeGraph (n:Nat) := ∀ p:Nat, NPr p → nle n.succ p → nle (2*n).succ p
abbrev UpperLaw := ∀ n r q x u v:Nat,
  nle 3 n → NoPrimeGraph n → RootGraph (2*n) r → nQuot (2*n) 3 q →
  CGraph (2*n) n x → PGraph (2*n) r u → PGraph 4 q v → nle x (u*v)
theorem chooseGraph (n k:Nat):CGraph n k (cleanChoose n k) :=
  (KummerChoose.Compare.nChooseIff KummerChoose.Checked.factorial_total.exportedNegative n k _).mpr rfl
theorem upperGraph (claim:UpperLaw) (n:Nat) (hn:2<n) (no : ∀ p:Nat, cleanPrime p → n<p → 2*n<p) :
    cleanChoose (2*n) n ≤ Nat.pow (2*n) (Nat.sqrt (2*n)) * Nat.pow 4 (2*n/3) := by
  have np : NoPrimeGraph n := fun p hp hl =>
    (nltIff _ _).mpr (no p ((KummerVal.MathlibView.primeIff _).mp ((nPrimeIff _).mp hp)) ((nltIff _ _).mp hl))
  exact (nleIff _ _).mp (claim n (Nat.sqrt (2*n)) (2*n/3) (cleanChoose (2*n) n)
    (Nat.pow (2*n) (Nat.sqrt (2*n))) (Nat.pow 4 (2*n/3))
    ((nltIff _ _).mpr hn) np (rootGraph _) ((ndivIff _ _ _).mpr rfl) (chooseGraph _ _) (powAt _ _) (powAt _ _))
end Peanlib.BertrandUpperExact
#print axioms Peanlib.BertrandUpperExact.chooseGraph
#print axioms Peanlib.BertrandUpperExact.upperGraph
