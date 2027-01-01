import GroupPowerPort
import Mathlib.Data.Nat.Cast.Defs
namespace Peanlib.CloudBinCast
open Peanlib.CloudNatCastMapPrime Peanlib.Compare
universe u
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
private theorem halfLt (n:Nat): (n+1)/2<n+1 := by
  have h:=splitNat (show 0<2 from Nat.succ_pos _) (n+1)
  have he : (n+1)/2+(n+1)/2+(n+1)%2=n+1 := by
    rw [← Nat.mul_two, Nat.mul_comm ((n+1)/2) 2]; exact h
  cases e : (n+1)/2 with
  | zero => exact Nat.succ_pos n
  | succ k =>
    rw [e] at he
    have t : k+1 < (k+1)+(k+1) := Nat.lt_add_of_pos_right (Nat.succ_pos k)
    exact Nat.lt_of_lt_of_le t (he ▸ Nat.le_add_right ((k+1)+(k+1)) ((n+1)%2))
private def body {R:Type u} [Zero R] [One R] [Add R] (a:Nat)
    (f:(y:Nat)→InvImage (fun x y:Nat=>x<y) (fun x:Nat=>x) y a→R) : R :=
  match a with
  | 0 => 0
  | n+1 => if h : (n+1)%2=0 then
      f ((n+1)/2) (halfLt n) + f ((n+1)/2) (halfLt n)
    else f ((n+1)/2) (halfLt n)+f ((n+1)/2) (halfLt n)+1
private def clean {R:Type u} [Zero R] [One R] [Add R] : Nat→R :=
  WellFounded.Nat.fix (fun x:Nat=>x) body
section
variable {R:Type u} [AddMonoidWithOne R]
private theorem castNatAdd (a:Nat):∀ b:Nat, ((a+b:Nat):R)=(a:R)+(b:R) := by
  intro b
  refine propagate (fun b=>((a+b:Nat):R)=(a:R)+(b:R)) ?_ ?_ b
  · rw [Nat.add_zero,Nat.cast_zero,add_zero]
  · intro k h; rw [Nat.add_succ,Nat.cast_succ,h,Nat.cast_succ,add_assoc]
private theorem goCast (fuel:Nat) :
    ∀ (n:Nat) (hn:n<fuel), WellFounded.Nat.fix.go (motive:=fun _=>R) (fun x:Nat=>x) body fuel n hn = (n:R) := by
  refine propagate (fun fuel=>∀ (n:Nat) (hn:n<fuel), WellFounded.Nat.fix.go (motive:=fun _=>R) (fun x:Nat=>x) body fuel n hn=(n:R)) ?_ ?_ fuel
  · intro n hn; exact False.elim (Nat.not_lt_zero _ hn)
  · intro k ih n hn
    cases n with
    | zero => change (0:R)=(0:Nat); exact (Nat.cast_zero).symm
    | succ n =>
      have hh:(n+1)/2<k := Nat.lt_of_lt_of_le (halfLt n) (Nat.le_of_lt_succ hn)
      have hq:=ih ((n+1)/2) hh
      have sp:=splitNat (show 0<2 from Nat.succ_pos _) (n+1)
      have hb:(n+1)%2<2:=Nat.mod_lt _ (Nat.succ_pos _)
      have he : (n+1)/2+(n+1)/2+(n+1)%2=n+1 := by
        rw [← Nat.mul_two, Nat.mul_comm ((n+1)/2) 2]; exact sp
      change (if h:(n+1)%2=0 then
        WellFounded.Nat.fix.go (motive:=fun _=>R) (fun x:Nat=>x) body k ((n+1)/2) hh +
        WellFounded.Nat.fix.go (motive:=fun _=>R) (fun x:Nat=>x) body k ((n+1)/2) hh
        else WellFounded.Nat.fix.go (motive:=fun _=>R) (fun x:Nat=>x) body k ((n+1)/2) hh +
        WellFounded.Nat.fix.go (motive:=fun _=>R) (fun x:Nat=>x) body k ((n+1)/2) hh + 1) = ((n+1:Nat):R)
      by_cases hr : (n+1)%2=0
      · rw [dif_pos hr]
        rw [hq,←castNatAdd]
        rw [hr,Nat.add_zero] at he
        exact congrArg (fun x:Nat=>(x:R)) he
      · rw [dif_neg hr]
        have hone : (n+1)%2=1 := by
          cases eq : (n+1)%2 with
          | zero => exact False.elim (hr eq)
          | succ r =>
            rw [eq] at hb
            have h1 : r=0 := Nat.le_zero.mp (Nat.le_of_lt_succ (Nat.lt_of_succ_lt_succ hb))
            rw [h1]
        rw [hone] at he
        rw [hq,←castNatAdd,←Nat.cast_succ]
        exact congrArg (fun x:Nat=>(x:R)) he
theorem binCastEq (n:Nat): (clean n:R)=(n:R) := goCast _ n _
end
end Peanlib.CloudBinCast
#print axioms Peanlib.CloudBinCast.binCastEq
