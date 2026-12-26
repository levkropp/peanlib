import KummerCarryArithmetic
import ExactLegendre
import Mathlib.Data.Nat.Choose.Factorization
namespace Peanlib.KummerCarryExact
open Peanlib.LegendreExact Peanlib.ScopeListSum Peanlib.DigitTelescopeExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

def carryAt (p k r i:Nat) : Bool := decide (Nat.pow p i ≤ k%Nat.pow p i + r%Nat.pow p i)
def carryCount (p k r b:Nat) : Nat := ((List.range' 1 (b-1)).filter (carryAt p k r)).length

theorem nativeCarry (d a b:Nat) (hd:0<d) :
    (a+b)/d = a/d+b/d + if d≤a%d+b%d then 1 else 0 := by
  have e := (ValMulPA.Compare.splitNat hd (a+b)).trans
    (congrArg₂ Nat.add (ValMulPA.Compare.splitNat hd a).symm (ValMulPA.Compare.splitNat hd b).symm)
  have cert:=KummerCarryReplay.arithmetic d (a/d) (b/d) (a%d) (b%d) ((a+b)/d) ((a+b)%d)
    e (Nat.mod_lt _ hd) (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)
  by_cases h:d≤a%d+b%d
  · rw [if_pos h];exact cert.2 h
  · rw [if_neg h];exact cert.1 (Nat.lt_of_not_ge h)

theorem regroupManual (a b A B C k:Nat) :
  (a+b+k)+(A+B+C) = (a+A+(b+B))+(C+k) := by
  rw [Nat.add_assoc (a+b) k (A+B+C)]
  rw [Nat.add_comm k (A+B+C)]
  rw [← Nat.add_assoc (a+b) (A+B+C) k]
  rw [← Nat.add_assoc (a+b) (A+B) C]
  rw [Nat.add_assoc a b (A+B)]
  rw [Nat.add_left_comm b A B]
  rw [← Nat.add_assoc a A (b+B)]
  rw [Nat.add_assoc (a+A+(b+B)) C k]

theorem sumSplit (p a b:Nat) (hp:0<p) (l:List Nat) :
    sumNat (l.map (fun i=> (a+b)/Nat.pow p i)) =
      (sumNat (l.map (fun i=>a/Nat.pow p i))+sumNat (l.map (fun i=>b/Nat.pow p i))) +
        (l.filter (carryAt p a b)).length := by
  induction l with
  | nil=>rfl
  | cons i l ih=>
    let x:=Nat.pow p i
    let A:=sumNat (l.map (fun i=>a/Nat.pow p i))
    let B:=sumNat (l.map (fun i=>b/Nat.pow p i))
    let C:=(l.filter (carryAt p a b)).length
    change (a+b)/x+sumNat (l.map (fun i=>(a+b)/Nat.pow p i)) =
      (a/x+A+(b/x+B)) + ((i::l).filter (carryAt p a b)).length
    rw [nativeCarry x a b (powPosCF p hp i),ih]
    change (a/x+b/x+(if x≤a%x+b%x then 1 else 0))+(A+B+C) =
      (a/x+A+(b/x+B)) +
        (match carryAt p a b i with | true=>i::l.filter (carryAt p a b) | false=>l.filter (carryAt p a b)).length
    by_cases h:x≤a%x+b%x
    · have h' : carryAt p a b i=true := decide_eq_true h
      rw [if_pos h,h']
      change (a/x+b/x+1)+(A+B+C) = (a/x+A+(b/x+B))+(C+1)
      exact regroupManual (a/x) (b/x) A B C 1
    · have h' : carryAt p a b i=false := decide_eq_false h
      rw [if_neg h,h']
      change (a/x+b/x+0)+(A+B+C) = (a/x+A+(b/x+B))+C
      exact regroupManual (a/x) (b/x) A B C 0

theorem auxSum (p a b n:Nat) (hp:0<p) :
    cleanIcoSum p (a+b) n = (cleanIcoSum p a n+cleanIcoSum p b n)+carryCount p a b n :=
  sumSplit p a b hp (List.range' 1 (n-1))

theorem multiplicity_choose_aux {p n b k:Nat} (hp:cleanPrime p) (hkn:k≤n) :
    cleanIcoSum p n b =
      (cleanIcoSum p k b+cleanIcoSum p (n-k) b)+carryCount p k (n-k) b := by
  obtain ⟨d,hd⟩:=Nat.le.dest hkn
  have e : k+(n-k)=n := (congrArg (k+·) (ValMulPA.Compare.readSub hd)).symm.trans hd
  have hp0:=Nat.lt_trans (Nat.succ_pos 0) (ValMulPA.MathlibView.lower p hp)
  exact (congrArg (fun m:Nat=>cleanIcoSum p m b) e.symm).trans (auxSum p k (n-k) b hp0)

end Peanlib.KummerCarryExact
#print axioms Peanlib.KummerCarryExact.nativeCarry
#print axioms Peanlib.KummerCarryExact.sumSplit
#print axioms Peanlib.KummerCarryExact.multiplicity_choose_aux
