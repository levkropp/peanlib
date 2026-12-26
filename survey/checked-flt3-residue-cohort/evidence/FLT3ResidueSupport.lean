import Mathlib.NumberTheory.FLT.Three
import GraphHost
import SignedEncoding
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.FLT3ResidueSupport
open Peanlib.Compare Peanlib.SignedEncoding
def f3 (n:Nat):Fin 3 := ⟨n%3,Nat.mod_lt _ (by decide)⟩
def f9 (n:Nat):Fin 9 := ⟨n%9,Nat.mod_lt _ (by decide)⟩
def fneg9 (n:Fin 9):Fin 9 := ⟨(9-n.val)%9,Nat.mod_lt _ (by decide)⟩
def cleanCast (n:Fin 9):Fin 3 := f3 n.val
def cleanPow (n:Fin 9):Fin 9 := @Fin.mul 9 (@Fin.mul 9 (@Fin.mul 9 (f9 1) n) n) n
def cleanInt (a:Int):Fin 9 := if 0≤a then f9 a.natAbs else fneg9 (f9 a.natAbs)
abbrev cube (a:Nat) := a*a*a
abbrev MX (m a b:Nat) := (∀ u:Nat,((∀ v:Nat,a+m*u=b+m*v→False)→False)→False)→False
abbrev SM (a:Code) (r:Nat) := MX 9 a.pos (a.neg+r)
theorem modSmall {m a:Nat} (h:a<m) : a%m=a := by
  have hm:0<m:=Nat.lt_of_le_of_lt (Nat.zero_le _) h
  have e : m*(a/m)+a%m=m*0+a:= (splitNat hm a).trans ((congrArg (·+a) (Nat.mul_zero m)).trans (Nat.zero_add a)).symm
  exact (splitUnique (Nat.mod_lt a hm) h e).2
theorem addMulCF (a b c:Nat) : (a+b)*c=a*c+b*c :=
  (Nat.mul_comm (a+b) c).trans ((Nat.mul_add c a b).trans (congrArg₂ Nat.add (Nat.mul_comm c a) (Nat.mul_comm c b)))
theorem modMulRight (m a b k:Nat) (h:a%m=b%m) : (a*k)%m=(b*k)%m := by
  have e:=congrArg (·*k) (writeBalanced h)
  rw [addMulCF,addMulCF,mulAssoc,mulAssoc] at e
  exact readBalanced e
theorem cubeVal (n:Fin 9) : (cleanPow n).val=cube n.val%9 := by
  change (((1*n.val)%9*n.val)%9*n.val)%9=_
  rw [Nat.one_mul,modSmall n.isLt]
  exact modMulRight 9 ((n.val*n.val)%9) (n.val*n.val) n.val (modSmall (Nat.mod_lt _ (by decide)))
theorem castNotDvd (n:Fin 9) (h:cleanCast n≠f3 0) : ¬nDvd 3 n.val := by
  intro nd
  apply h
  exact Fin.eq_of_val_eq ((dvdMod 3 n.val).mp ((nDvdIff _ _).mp nd))
theorem signedGraph (a:Int) : SM (encode a) (cleanInt a).val := by
  cases a with
  | ofNat n =>
    apply (nModEqIff _ _ _).mpr
    change n%9=(0+n%9)%9
    rw [Nat.zero_add]
    exact (modSmall (Nat.mod_lt n (by decide))).symm
  | negSucc n =>
    apply (nModEqIff _ _ _).mpr
    let N:=n+1
    let r:=N%9
    let q:=N/9
    change 0%9=(N+(9-r)%9)%9
    have hsplit:9*q+r=N:=splitNat (by decide) N
    by_cases h:r=0
    · have v:(9-r)%9=0:=by rw [h]
      have E:N+(9-r)%9=9*q:=by
        rw [v,Nat.add_zero]
        exact hsplit.symm.trans (by rw [h,Nat.add_zero])
      exact ((dvdMod 9 _).mp ⟨q,E⟩).symm
    · have hp:0<r:=Nat.lt_of_le_of_ne (Nat.zero_le _) (fun e=>h e.symm)
      have hr:r<9:=Nat.mod_lt N (by decide)
      have v:(9-r)%9=9-r:=modSmall (Nat.sub_lt (by decide) hp)
      have E:N+(9-r)%9=9*(q+1):=by
        rw [v]
        calc
          _ = (9*q+r)+(9-r) := congrArg (·+(9-r)) hsplit.symm
          _ = 9*q+(r+(9-r)) := Nat.add_assoc _ _ _
          _ = 9*q+9 := congrArg (9*q+·) (addSub (Nat.le_of_lt hr))
          _ = _ := (Nat.mul_succ _ _).symm
      exact ((dvdMod 9 _).mp ⟨q+1,E⟩).symm
end Peanlib.FLT3ResidueSupport
#print axioms Peanlib.FLT3ResidueSupport.cleanCast
#print axioms Peanlib.FLT3ResidueSupport.cleanPow
#print axioms Peanlib.FLT3ResidueSupport.cleanInt
#print axioms Peanlib.FLT3ResidueSupport.cubeVal
#print axioms Peanlib.FLT3ResidueSupport.modSmall
#print axioms Peanlib.FLT3ResidueSupport.modMulRight
#print axioms Nat.add_mul
#print axioms Nat.mul_assoc
#print axioms Nat.one_mul
#print axioms Peanlib.FLT3ResidueSupport.castNotDvd
#print axioms Peanlib.FLT3ResidueSupport.signedGraph
