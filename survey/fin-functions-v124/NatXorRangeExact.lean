import FinXorExact
import Mathlib.Data.Nat.Bitwise
namespace Peanlib.NatXorRangeExact
open Peanlib.Compare Peanlib.ScopeListSum Peanlib.FinXorExact
set_option linter.unusedVariables false
abbrev EvenOneLaw:=∀ n k z u:Nat,n=2*k→XGraph n 1 z→XGraph k 0 u→z=n+1
abbrev Cyc0:=∀ n q r:Nat,4*q+0=n→nRem (n+1) 4 r→r=1
abbrev Cyc1:=∀ n q r:Nat,4*q+1=n→nRem (n+1) 4 r→r=2
abbrev Cyc2:=∀ n q r:Nat,4*q+2=n→nRem (n+1) 4 r→r=3
abbrev Cyc3:=∀ n q r:Nat,4*q+3=n→nRem (n+1) 4 r→r=0
abbrev Even0:=∀ n q:Nat,4*q+0=n→n=2*(2*q)
abbrev Even1:=∀ n q:Nat,4*q+1=n→n+1=2*(2*q+1)
abbrev RangeCert:=NPair Cert (NPair EvenOneLaw (NPair Cyc0 (NPair Cyc1 (NPair Cyc2 (NPair Cyc3 (NPair Even0 Even1))))))
theorem withRangeLaws (c:RangeCert) (h:Cert→EvenOneLaw→Cyc0→Cyc1→Cyc2→Cyc3→Even0→Even1→False):False:=c (fun x q=>q (fun e q=>q (fun c0 q=>q (fun c1 q=>q (fun c2 q=>q (fun c3 q=>q (fun e0 e1=>h x e c0 c1 c2 c3 e0 e1)))))))
theorem xorCert (c:RangeCert):Cert:=fun no=>c (fun x _=>x no)
theorem xorEvenOne (c:RangeCert) {n k:Nat} (h:n=2*k):cleanXor n 1=n+1:=Decidable.byContradiction (fun no=>withRangeLaws c (fun x law _ _ _ _ _ _=>no (law n k _ _ h (graphXor x n 1) (graphXor x k 0))))
theorem adjacentEven (c:RangeCert) {n k:Nat} (h:n=2*k):cleanXor n (n+1)=1:=by
 let x:=xorCert c
 have h1:cleanXor n 1=n+1:=xorEvenOne c h
 exact (congrArg (cleanXor n) h1.symm).trans ((xorAssoc x n n 1).symm.trans ((congrArg (fun y=>cleanXor y 1) (xorSelf x n)).trans ((xorComm x 0 1).trans (xorZero x 1))))
theorem step0 (c:RangeCert) {n q:Nat} (h:4*q+0=n):(n+1)%4=1:=Decidable.byContradiction (fun no=>withRangeLaws c (fun _ _ law _ _ _ _ _=>no (law n q _ h ((nmodIff _ _ _).mpr rfl))))
theorem step1 (c:RangeCert) {n q:Nat} (h:4*q+1=n):(n+1)%4=2:=Decidable.byContradiction (fun no=>withRangeLaws c (fun _ _ _ law _ _ _ _=>no (law n q _ h ((nmodIff _ _ _).mpr rfl))))
theorem step2 (c:RangeCert) {n q:Nat} (h:4*q+2=n):(n+1)%4=3:=Decidable.byContradiction (fun no=>withRangeLaws c (fun _ _ _ _ law _ _ _=>no (law n q _ h ((nmodIff _ _ _).mpr rfl))))
theorem step3 (c:RangeCert) {n q:Nat} (h:4*q+3=n):(n+1)%4=0:=Decidable.byContradiction (fun no=>withRangeLaws c (fun _ _ _ _ _ law _ _=>no (law n q _ h ((nmodIff _ _ _).mpr rfl))))
theorem evenStart0 (c:RangeCert) {n q:Nat} (h:4*q+0=n):n=2*(2*q):=Decidable.byContradiction (fun no=>withRangeLaws c (fun _ _ _ _ _ _ law _=>no (law n q h)))
theorem evenStart1 (c:RangeCert) {n q:Nat} (h:4*q+1=n):n+1=2*(2*q+1):=Decidable.byContradiction (fun no=>withRangeLaws c (fun _ _ _ _ _ _ _ law=>no (law n q h)))

def match4CF (n:Nat) (x:Fin 4):Nat:=Fin.casesOn x (fun val isLt=>
 Nat.casesOn (motive:=fun x=>x<4→Nat) val (fun _=>n)
 (fun j hj=>Nat.casesOn (motive:=fun x=>x.succ<4→Nat) j (fun _=>1)
 (fun j hj=>Nat.casesOn (motive:=fun x=>x.succ.succ<4→Nat) j (fun _=>n+1)
 (fun j hj=>Nat.casesOn (motive:=fun x=>x.succ.succ.succ<4→Nat) j (fun _=>0)
 (fun j hj=>False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 j) hj)) hj) hj) hj) isLt)

def expectedCF (n:Nat):Nat:=match4CF n (@Fin.ofNat 4 ⟨by decide⟩ n)

theorem expected0 (n:Nat) (h:n%4=0):expectedCF n=n:=congrArg (match4CF n) (show (@Fin.ofNat 4 ⟨by decide⟩ n:Fin 4)=⟨0,by decide⟩ from Fin.eq_of_val_eq h)
theorem expected1 (n:Nat) (h:n%4=1):expectedCF n=1:=congrArg (match4CF n) (show (@Fin.ofNat 4 ⟨by decide⟩ n:Fin 4)=⟨1,by decide⟩ from Fin.eq_of_val_eq h)
theorem expected2 (n:Nat) (h:n%4=2):expectedCF n=n+1:=congrArg (match4CF n) (show (@Fin.ofNat 4 ⟨by decide⟩ n:Fin 4)=⟨2,by decide⟩ from Fin.eq_of_val_eq h)
theorem expected3 (n:Nat) (h:n%4=3):expectedCF n=0:=congrArg (match4CF n) (show (@Fin.ofNat 4 ⟨by decide⟩ n:Fin 4)=⟨3,by decide⟩ from Fin.eq_of_val_eq h)

theorem rangeLoopAppend (n:Nat) (a b:List Nat):List.range.loop n (a++b)=List.range.loop n a++b := by
 induction n generalizing a with
 | zero=>rfl
 | succ n ih=>exact ih (n::a)
theorem rangeSucc (n:Nat):List.range (n+1)=List.range n++[n] := rangeLoopAppend n [] [n]

theorem foldAppend (f:Nat→Nat→Nat) (a b:List Nat) (z:Nat):List.foldl f z (a++b)=List.foldl f (List.foldl f z a) b := by
 induction a generalizing z with
 | nil=>rfl
 | cons a l ih=>exact ih (f z a)

theorem foldStep (n:Nat):List.foldl cleanXor 0 (List.range (n+1))=cleanXor (List.foldl cleanXor 0 (List.range n)) n := by
 rw [rangeSucc,foldAppend];rfl

theorem splitFour (n:Nat):n%4=0∨n%4=1∨n%4=2∨n%4=3 := by
 have h:=Nat.mod_lt n (by decide:0<4)
 generalize e:n%4=k at h ⊢
 cases k with
 | zero=>exact Or.inl rfl
 | succ k=>cases k with
   | zero=>exact Or.inr (Or.inl rfl)
   | succ k=>cases k with
     | zero=>exact Or.inr (Or.inr (Or.inl rfl))
     | succ k=>cases k with
       | zero=>exact Or.inr (Or.inr (Or.inr rfl))
       | succ k=>exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left 4 k) h)

theorem splitAt (n r:Nat) (e:n%4=r):4*(n/4)+r=n := (congrArg (fun x=>4*(n/4)+x) e.symm).trans (Peanlib.Compare.splitNat (by decide:0<4) n)

theorem xorRange (c:RangeCert) (n:Nat):List.foldl cleanXor 0 (List.range (n+1))=expectedCF n := by
 induction n with
 | zero=>exact (foldStep 0).trans (xorSelf (xorCert c) 0)
 | succ n ih=>
   rw [foldStep,ih]
   rcases splitFour n with h|h|h|h
   · have e:=splitAt n 0 h
     rw [expected0 n h,expected1 (n+1) (step0 c e)]
     exact adjacentEven c (evenStart0 c e)
   · have e:=splitAt n 1 h
     rw [expected1 n h,expected2 (n+1) (step1 c e)]
     exact (xorComm (xorCert c) 1 (n+1)).trans (xorEvenOne c (evenStart1 c e))
   · have e:=splitAt n 2 h
     rw [expected2 n h,expected3 (n+1) (step2 c e)]
     exact xorSelf (xorCert c) (n+1)
   · have e:=splitAt n 3 h
     rw [expected3 n h,expected0 (n+1) (step3 c e)]
     exact (xorComm (xorCert c) 0 (n+1)).trans (xorZero (xorCert c) (n+1))
end Peanlib.NatXorRangeExact
#print axioms Peanlib.NatXorRangeExact.withRangeLaws
#print axioms Peanlib.NatXorRangeExact.xorCert
#print axioms Peanlib.NatXorRangeExact.xorEvenOne
#print axioms Peanlib.NatXorRangeExact.adjacentEven
#print axioms Peanlib.NatXorRangeExact.step0
#print axioms Peanlib.NatXorRangeExact.step1
#print axioms Peanlib.NatXorRangeExact.step2
#print axioms Peanlib.NatXorRangeExact.step3
#print axioms Peanlib.NatXorRangeExact.evenStart0
#print axioms Peanlib.NatXorRangeExact.evenStart1
#print axioms Peanlib.NatXorRangeExact.match4CF
#print axioms Peanlib.NatXorRangeExact.expectedCF
#print axioms Peanlib.NatXorRangeExact.expected0
#print axioms Peanlib.NatXorRangeExact.expected1
#print axioms Peanlib.NatXorRangeExact.expected2
#print axioms Peanlib.NatXorRangeExact.expected3
#print axioms Peanlib.NatXorRangeExact.rangeLoopAppend
#print axioms Peanlib.NatXorRangeExact.rangeSucc
#print axioms Peanlib.NatXorRangeExact.foldAppend
#print axioms Peanlib.NatXorRangeExact.foldStep
#print axioms Peanlib.NatXorRangeExact.splitFour
#print axioms Peanlib.NatXorRangeExact.splitAt
#print axioms Peanlib.NatXorRangeExact.xorRange