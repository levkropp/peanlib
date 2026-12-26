import KummerGraphBridgeBase
namespace Peanlib.FactorizationCardGraphExact
open Peanlib.ScopeListSum Peanlib.DigitTelescopeExact Peanlib.LegendreExact Peanlib.FactorialFactorizationExact Peanlib.KummerGraphExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev CardStep (p n l a b:Nat) := ∀ i x:Nat, NLt i l → Cell a b i x →
  NEx fun d => NPair (PGraph p (i+1) d)
    (NPair (KummerVal.Compare.nDvd d n → Cell a b (i+1) x.succ)
      ((KummerVal.Compare.nDvd d n → False) → Cell a b (i+1) x))
abbrev CardGraph (p n l c:Nat) := NEx fun a => NEx fun b => NPair (Cell a b 0 0)
  (NPair (Cell a b l c) (CardStep p n l a b))
abbrev CardLaw := NPair
  (∀ p n e l c:Nat, NPr p → (n=0→False) → l.succ=n → NFac n p e → CardGraph p n l c → c=e)
  (∀ p n e l c d:Nat, NPr p → (n=0→False) → NFac n p e → PGraph p (l+1) d → NLt n d → CardGraph p n l c → c=e)

local instance cleanCardDvd (a n:Nat) : Decidable (a∣n) := ValMulPA.ValuationView.cleanDvd a n

def dvdAt (p n i:Nat):Bool := decide (Nat.pow p i∣n)
def cardScan (p n:Nat):Nat→Nat
  | 0=>0
  | i+1=>if Nat.pow p (i+1)∣n then (cardScan p n i).succ else cardScan p n i

def cleanCard (p n l:Nat):Nat := ((List.range' 1 l).filter (dvdAt p n)).length

theorem cardRange (p n i:Nat):cardScan p n i=cleanCard p n i := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    change (if Nat.pow p (i+1)∣n then (cardScan p n i).succ else cardScan p n i) = ((List.range' 1 (i+1)).filter (dvdAt p n)).length
    rw [ih,rangeSnocCF 1 i,filterAppendCF,appendLen,Nat.add_comm 1 i]
    by_cases h:Nat.pow p (i+1)∣n
    · have hf:dvdAt p n (i+1)=true := decide_eq_true h
      rw [if_pos h,filterConsTrue _ _ [] hf];rfl
    · have hf:dvdAt p n (i+1)=false := decide_eq_false h
      rw [if_neg h,filterConsFalse _ _ [] hf];rfl

theorem cardStepLaw (p n l a b:Nat) (tab:Table a b (l+1) (cardScan p n)) : CardStep p n l a b := by
  intro i x hi hx reject
  have live := (nLtIff _ _).mp hi
  have old := (nLtIff _ _).mpr (Nat.lt_trans live (Nat.lt_succ_self _))
  have next := (nLtIff _ _).mpr (Nat.succ_lt_succ live)
  have eqx := cellUnique hx (tab i old)
  cases eqx
  apply reject (Nat.pow p (i+1)); intro r
  apply r (powAt p (i+1)); intro t
  apply t
  · intro holds
    have h:Nat.pow p (i+1)∣n := (KummerVal.Compare.nDvdIff _ _).mp holds
    exact Eq.mp (congrArg (Cell a b (i+1)) (if_pos h)) (tab (i+1) next)
  · intro no
    have h:¬Nat.pow p (i+1)∣n:=fun yes=>no ((KummerVal.Compare.nDvdIff _ _).mpr yes)
    exact Eq.mp (congrArg (Cell a b (i+1)) (if_neg h)) (tab (i+1) next)

theorem cardTotal (p n l:Nat):CardGraph p n l (cardScan p n l) := by
  intro reject
  apply tableExists appendLaw (cardScan p n) (l+1)
  intro a ha; apply ha; intro b tab
  apply reject a; intro r1; apply r1 b; intro r2
  apply r2 (firstCell tab); intro r3
  exact r3 (lastCell tab) (cardStepLaw p n l a b tab)

theorem cardN (claim:CardLaw) (p n:Nat) (hp:cleanPrime p): scalarFactor n p=cleanCard p n (n-1) := by
  cases n with
  | zero =>
    have zeroVal:cleanVal p 0=0 := (valUnified p 0).trans ((KummerVal.ValuationView.wholeSpec p 0).2.1 rfl)
    exact (scalarFactorEq _ _ hp).trans zeroVal
  | succ n=>
    apply Decidable.byContradiction
    intro bad
    apply claim; intro nLaw _
    have e:=nLaw p (n+1) (cleanVal p (n+1)) n (cardScan p (n+1) n) (primeGraph p hp)
      (fun e=>Nat.not_lt_zero 0 (Eq.mp (congrArg (fun t:Nat=>0<t) e) (Nat.succ_pos n))) rfl (facGraph p _ hp) (cardTotal p (n+1) n)
    exact bad ((scalarFactorEq _ _ hp).trans (e.symm.trans (cardRange p (n+1) n)))

theorem cardBound (claim:CardLaw) (p n b:Nat) (hp:cleanPrime p) (hn:0<n) (hb:n<Nat.pow p b) :
    scalarFactor n p=cleanCard p n (b-1) := by
  cases b with
  | zero=>exact False.elim (Nat.not_lt_of_ge hn hb)
  | succ b=>
    apply Decidable.byContradiction
    intro bad
    apply claim; intro _ boundLaw
    have e:=boundLaw p n (cleanVal p n) b (cardScan p n b) (Nat.pow p (b+1))
      (primeGraph p hp) (Nat.ne_of_gt hn) (facGraph p _ hp) (powAt p (b+1)) ((nLtIff _ _).mpr hb) (cardTotal p n b)
    exact bad ((scalarFactorEq _ _ hp).trans (e.symm.trans (cardRange p n b)))
end Peanlib.FactorizationCardGraphExact
#print axioms Peanlib.FactorizationCardGraphExact.cardRange
#print axioms Peanlib.FactorizationCardGraphExact.cardStepLaw
#print axioms Peanlib.FactorizationCardGraphExact.cardTotal
#print axioms Peanlib.FactorizationCardGraphExact.cardN
#print axioms Peanlib.FactorizationCardGraphExact.cardBound
