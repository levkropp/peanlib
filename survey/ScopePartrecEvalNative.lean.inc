namespace Peanlib.PartrecEval
open Nat.Partrec.Code
set_option linter.auxLemma false
abbrev P := PSigma (fun _ : Nat => Nat.Partrec.Code)
def pairPS (p:P) : Nat×Nat.Partrec.Code := PSigma.casesOn p fun a b=>(a,b)
abbrev Rel := (invImage pairPS (Prod.instWellFoundedRelation (α:=Nat) (β:=Nat.Partrec.Code))).1
abbrev Rec (p:P) := ∀ q:P,Rel q p→Nat→Option Nat

theorem sizeLeftPair (a b:Nat.Partrec.Code) : sizeOf a<sizeOf (Nat.Partrec.Code.pair a b) := by
  change sizeOf a<1+sizeOf a+sizeOf b
  exact Nat.lt_of_lt_of_le ((Nat.add_comm 1 (sizeOf a)).symm ▸ Nat.lt_succ_self (sizeOf a)) (Nat.le_add_right _ _)
theorem sizeRightPair (a b:Nat.Partrec.Code) : sizeOf b<sizeOf (Nat.Partrec.Code.pair a b) := by
  change sizeOf b<1+sizeOf a+sizeOf b
  calc
    sizeOf b = 0+sizeOf b := (Nat.zero_add _).symm
    _ < (1+sizeOf a)+sizeOf b := Nat.add_lt_add_right (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 (sizeOf a))) _
theorem sizeLeftComp (a b:Nat.Partrec.Code) : sizeOf a<sizeOf (Nat.Partrec.Code.comp a b) := sizeLeftPair a b
theorem sizeRightComp (a b:Nat.Partrec.Code) : sizeOf b<sizeOf (Nat.Partrec.Code.comp a b) := sizeRightPair a b
theorem sizeLeftPrec (a b:Nat.Partrec.Code) : sizeOf a<sizeOf (Nat.Partrec.Code.prec a b) := sizeLeftPair a b
theorem sizeRightPrec (a b:Nat.Partrec.Code) : sizeOf b<sizeOf (Nat.Partrec.Code.prec a b) := sizeRightPair a b
theorem sizeRfind (a:Nat.Partrec.Code) : sizeOf a<sizeOf (Nat.Partrec.Code.rfind' a) := by
  change sizeOf a<1+sizeOf a
  exact (Nat.add_comm 1 (sizeOf a)).symm ▸ Nat.lt_succ_self (sizeOf a)

theorem pairL (k:Nat) (a b:Nat.Partrec.Code) : Rel ⟨k+1,a⟩ ⟨k+1,.pair a b⟩ := Prod.Lex.right _ (sizeLeftPair a b)
theorem pairR (k:Nat) (a b:Nat.Partrec.Code) : Rel ⟨k+1,b⟩ ⟨k+1,.pair a b⟩ := Prod.Lex.right _ (sizeRightPair a b)
theorem compL (k:Nat) (a b:Nat.Partrec.Code) : Rel ⟨k+1,a⟩ ⟨k+1,.comp a b⟩ := Prod.Lex.right _ (sizeLeftComp a b)
theorem compR (k:Nat) (a b:Nat.Partrec.Code) : Rel ⟨k+1,b⟩ ⟨k+1,.comp a b⟩ := Prod.Lex.right _ (sizeRightComp a b)
theorem precL (k:Nat) (a b:Nat.Partrec.Code) : Rel ⟨k+1,a⟩ ⟨k+1,.prec a b⟩ := Prod.Lex.right _ (sizeLeftPrec a b)
theorem precR (k:Nat) (a b:Nat.Partrec.Code) : Rel ⟨k+1,b⟩ ⟨k+1,.prec a b⟩ := Prod.Lex.right _ (sizeRightPrec a b)
theorem rfindL (k:Nat) (a:Nat.Partrec.Code) : Rel ⟨k+1,a⟩ ⟨k+1,.rfind' a⟩ := Prod.Lex.right _ (sizeRfind a)
theorem prevFuel (k:Nat) (a:Nat.Partrec.Code) : Rel ⟨k,a⟩ ⟨k+1,a⟩ := Prod.Lex.left _ _ (Nat.lt_succ_self k)

def evalStepCF (p:P) (rr:Rec p) : Nat→Option Nat :=
  PSigma.casesOn (motive:=fun p=>Rec p→Nat→Option Nat) p
    (fun k c r=>
      (match (motive:=(k:Nat)→(c:Nat.Partrec.Code)→Rec ⟨k,c⟩→Nat→Option Nat) k,c with
      | 0,_ => fun _ _=>none
      | k+1,.zero=>fun _ n=>do guard (n≤k); pure 0
      | k+1,.succ=>fun _ n=>do guard (n≤k); pure n.succ
      | k+1,.left=>fun _ n=>do guard (n≤k); pure (Nat.unpair n).1
      | k+1,.right=>fun _ n=>do guard (n≤k); pure (Nat.unpair n).2
      | k+1,.pair a b=>fun x n=>do
         guard (n≤k)
         Nat.pair <$> x ⟨k+1,a⟩ (pairL k a b) n <*> x ⟨k+1,b⟩ (pairR k a b) n
      | k+1,.comp a b=>fun x n=>do
         guard (n≤k)
         let y←x ⟨k+1,b⟩ (compR k a b) n
         x ⟨k+1,a⟩ (compL k a b) y
      | k+1,.prec a b=>fun x n=>do
         guard (n≤k)
         Nat.unpaired (fun u m=>Nat.casesOn m (x ⟨k+1,a⟩ (precL k a b) u) (fun y=>do
          let i←x ⟨k,.prec a b⟩ (prevFuel k (.prec a b)) (Nat.pair u y)
          x ⟨k+1,b⟩ (precR k a b) (Nat.pair u (Nat.pair y i)))) n
      | k+1,.rfind' a=>fun x n=>do
         guard (n≤k)
         Nat.unpaired (fun u m=>do
           let y←x ⟨k+1,a⟩ (rfindL k a) (Nat.pair u m)
           if h:y=0 then pure m else x ⟨k,.rfind' a⟩ (prevFuel k (.rfind' a)) (Nat.pair u (m+1))) n) r)
    rr

noncomputable def evalCF (k:Nat) (c:Nat.Partrec.Code) : Nat→Option Nat :=
  Nat.Partrec.Code.evaln._unary._proof_1.fix evalStepCF ⟨k,c⟩

theorem evalStepEq (k:Nat) (c:Nat.Partrec.Code) :
    evalCF k c=evalStepCF ⟨k,c⟩ (fun p _=>evalCF p.1 p.2) := by
  exact WellFounded.fix_eq _ _ _
end Peanlib.PartrecEval
