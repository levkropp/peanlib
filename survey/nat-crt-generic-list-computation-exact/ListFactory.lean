import CRTGenSupport
import ExactNatCRT
namespace Peanlib.CRTListFactory
open CRTListPA.CRTGenericList CRTListPA.ScopeListSum CRTArithPA
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
def cleanListCRT {α:Type u} (a s:α → Nat) : (l:List α)  →  l.Pairwise (fun i j=>Nat.Coprime (s i) (s j))  → 
    {k:Nat // ∀ i∈l,Nat.ModEq (s i) k (a i)}
  | [],_ => ⟨0,fun _ h=>nomatch h⟩
  | i::l,co =>
    let ih:=cleanListCRT a s l (tailCo co)
    let k:=RootExtract.CRT.cleanCoprimeCRT (s i) (prodMap s l) (copProduct (s i) s l (headCo co)) (a i) ih.val
    ⟨k.val,fun j hj=>by
      cases memSplit hj with
      | inl e=>exact e.symm ▸ k.property.1
      | inr h=>exact ((modEqMap (tailCo co)).mp k.property.2 j h).trans (ih.property j h)⟩

theorem listBound {α:Type u} (a s:α → Nat) (l:List α) (co:l.Pairwise (fun i j=>Nat.Coprime (s i) (s j)))
    (hs:∀ i∈l,s i≠0) : (cleanListCRT a s l co).val<prodMap s l := by
  cases l with
  | nil=>exact Nat.succ_pos 0
  | cons i l=>
    exact RootExtract.CRT.crtBoundCoprime (copProduct (s i) s l (headCo co)) (a i) (cleanListCRT a s l (tailCo co)).val
      (hs i (.head l)) (prodNonzero s l (fun j hj=>hs j (.tail i hj)))

theorem listUnique {α:Type u} (a s:α → Nat) (l:List α) (co:l.Pairwise (fun i j=>Nat.Coprime (s i) (s j)))
    {z:Nat} (hz:∀ i∈l,Nat.ModEq (s i) z (a i)) : Nat.ModEq (prodMap s l) z (cleanListCRT a s l co).val := by
  apply (modEqMap co).mpr
  intro i hi
  exact (hz i hi).trans ((cleanListCRT a s l co).property i hi).symm

theorem listPerm {α:Type u} (a s:α → Nat) {l r:List α} (hl:l.Perm r)
    (hs:∀ i∈l,s i≠0) (co:l.Pairwise (fun i j=>Nat.Coprime (s i) (s j))) :
    (cleanListCRT a s l co).val=(cleanListCRT a s r (coPerm s hl co)).val := by
  let co':=coPerm s hl co
  have hs':∀ i∈r,s i≠0:=fun i hi=>hs i ((memberPerm hl i).mpr hi)
  have ltL := listBound a s l co hs
  have ltR := listBound a s r co' hs'
  have e := prodPerm s hl
  have ltR' : (cleanListCRT a s r co').val<prodMap s l := e.symm ▸ ltR
  have h := listUnique a s l co (z:=(cleanListCRT a s r co').val)
    (fun i hi=>(cleanListCRT a s r co').property i ((memberPerm hl i).mp hi))
  exact (eqBound h ltR' ltL).symm
end Peanlib.CRTListFactory
#print axioms Peanlib.CRTListFactory.cleanListCRT
#print axioms Peanlib.CRTListFactory.listBound
#print axioms Peanlib.CRTListFactory.listUnique
#print axioms Peanlib.CRTListFactory.listPerm
