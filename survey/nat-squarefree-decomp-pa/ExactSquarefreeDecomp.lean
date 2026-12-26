import SquarefreeCheckedReplay
import RootFactorSupport
import Mathlib.Data.Nat.Squarefree
namespace RootExtract.SquareDecomp
open RootExtract.Compare RootExtract.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
def boundExists (P:Nat→Prop) (dec:∀ x,Decidable (P x)) : (n:Nat) → Decidable (∃ x:Nat,x≤n ∧ P x)
  | 0 =>
    match dec 0 with
    | .isTrue h=>.isTrue ⟨0,Nat.le_refl 0,h⟩
    | .isFalse h=>.isFalse (fun ⟨x,hx,q⟩=>h (Nat.eq_zero_of_le_zero hx ▸ q))
  | n+1 =>
    match dec (n+1) with
    | .isTrue h=>.isTrue ⟨n+1,Nat.le_refl _,h⟩
    | .isFalse h=>
      match boundExists P dec n with
      | .isTrue h=>.isTrue (by obtain ⟨x,l,q⟩:=h; exact ⟨x,Nat.le.step l,q⟩)
      | .isFalse g=>.isFalse (fun ⟨x,l,q⟩=>by
          by_cases e:x=n+1
          · exact h (e ▸ q)
          · exact g ⟨x,Nat.le_of_lt_succ (Nat.lt_of_le_of_ne l e),q⟩)
def dvdDecisionCF (a b:Nat) : Decidable (a∣b) :=
  @decidable_of_iff' _ _ (dvdMod a b) (Nat.decEq (b%a) 0)
def squareBad (a x:Nat) := x*x∣a ∧ x≠1
def squareBadDecision (a x:Nat) : Decidable (squareBad a x) := by
  unfold squareBad
  let : Decidable (x*x∣a) := dvdDecisionCF _ _
  infer_instance
theorem nonzeroNat (a:Nat) (h:0<a) : a≠0 := fun e=>Nat.not_lt_zero 0 (Eq.mp (congrArg (fun x:Nat=>0<x) e) h)
theorem squareDvdBound (a x:Nat) (ha:a≠0) (h:x*x∣a) : x≤a :=
  dvdSmaller (dvdComposes ⟨x,rfl⟩ h) ha
def cleanSquarefreeDecision (a:Nat) : Decidable (cleanSquarefree a) := by
  by_cases ha : a=0
  · subst a
    exact .isFalse (fun h=>cleanSquarefreeNonzero h rfl)
  let d := boundExists (squareBad a) (squareBadDecision a) a
  exact match d with
  | .isTrue h=>.isFalse (by obtain ⟨x,_,hd,ne⟩:=h; exact fun sf=>ne ((factorUnitOne x).mp (sf x hd)))
  | .isFalse no=>.isTrue (fun x hd=>(factorUnitOne x).mpr (Decidable.byContradiction (fun ne=>no ⟨x,squareDvdBound a x ha hd,hd,ne⟩)))
def decompBody (n a b:Nat) : Prop := 0<a ∧ 0<b ∧ b*b*a=n ∧ cleanSquarefree a
def decompBodyDecision (n a b:Nat) : Decidable (decompBody n a b) := by
  unfold decompBody
  let : Decidable (cleanSquarefree a) := cleanSquarefreeDecision a
  infer_instance
def boundedDecomp (n:Nat) := ∃ a:Nat,a≤n ∧ ∃ b:Nat,b≤n ∧ decompBody n a b
def boundedDecompDecision (n:Nat) : Decidable (boundedDecomp n) :=
  boundExists (fun a=>∃ b:Nat,b≤n ∧ decompBody n a b) (fun a=>boundExists (decompBody n a) (decompBodyDecision n a) n) n
theorem positiveDecompPA (n:Nat) (hn:0<n) : ∃ a b:Nat, decompBody n a b := by
  let : Decidable (boundedDecomp n) := boundedDecompDecision n
  have h : boundedDecomp n := by
    apply Decidable.byContradiction
    intro bad
    apply SquarefreeCheckedReplay.exportedNegative n ((nltIff 0 n).mpr hn)
    intro a hA
    apply hA
    intro b hB
    apply hB
    intro ha rest
    apply rest
    intro hb rest2
    apply rest2
    intro e sf
    have pa := (nltIff 0 a).mp ha
    have pb := (nltIff 0 b).mp hb
    have sf' : cleanSquarefree a := fun x hd=>(factorUnitOne x).mpr (sf x ((nDvdIff (x*x) a).mpr hd))
    have da : a∣n := ⟨b*b,e.symm.trans (Nat.mul_comm (b*b) a)⟩
    have db : b∣n := ⟨b*a,e.symm.trans (RootExtract.Compare.mulAssoc _ _ _)⟩
    exact bad ⟨a,dvdSmaller da (nonzeroNat n hn),b,dvdSmaller db (nonzeroNat n hn),pa,pb,e,sf'⟩
  obtain ⟨a,_,b,_,body⟩:=h
  exact ⟨a,b,body⟩
theorem powSquareCF (n:Nat) : Nat.pow n 2=n*n := congrArg (·*n) (Nat.one_mul n)
theorem sqMulSquarefreePosExact : ∀ {n:Nat}, 0<n → ∃ a b:Nat, 0<a ∧ 0<b ∧ Nat.pow b 2*a=n ∧ cleanSquarefree a := by
  intro n hn
  obtain ⟨a,b,ha,hb,e,sf⟩:= positiveDecompPA n hn
  exact ⟨a,b,ha,hb,(congrArg (·*a) (powSquareCF b)).trans e,sf⟩
theorem sqMulSquarefreePosSuccExact : ∀ {n:Nat}, 0<n → ∃ a b:Nat, Nat.pow (b+1) 2*(a+1)=n ∧ cleanSquarefree (a+1) := by
  intro n hn
  obtain ⟨a,b,ha,hb,e,sf⟩:=sqMulSquarefreePosExact hn
  cases a with
  | zero=>exact False.elim (Nat.not_lt_zero _ ha)
  | succ a=>
    cases b with
    | zero=>exact False.elim (Nat.not_lt_zero _ hb)
    | succ b=>exact ⟨a,b,e,sf⟩
theorem squarefreeOneCF : cleanSquarefree 1 := by
  intro x d
  have H : x∣1 := dvdComposes ⟨x,rfl⟩ d
  exact (factorUnitOne x).mpr (dvdEqual H ⟨x,(Nat.one_mul _).symm⟩)
theorem sqMulSquarefreeExact : ∀ (n:Nat), ∃ a b:Nat, Nat.pow b 2*a=n ∧ cleanSquarefree a := by
  intro n
  cases n with
  | zero=>exact ⟨1,0,rfl,squarefreeOneCF⟩
  | succ n=>
    obtain ⟨a,b,_,_,e,sf⟩:=sqMulSquarefreePosExact (Nat.succ_pos n)
    exact ⟨a,b,e,sf⟩
end RootExtract.SquareDecomp
#print axioms RootExtract.SquareDecomp.positiveDecompPA
#print axioms RootExtract.SquareDecomp.sqMulSquarefreePosExact
#print axioms RootExtract.SquareDecomp.sqMulSquarefreePosSuccExact
#print axioms RootExtract.SquareDecomp.sqMulSquarefreeExact
