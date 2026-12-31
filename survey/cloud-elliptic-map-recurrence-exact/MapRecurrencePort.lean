import RecurrencePort
namespace Peanlib.EDSRec
open Peanlib.Compare
local instance (priority:=10000) mapLocalEven : DecidablePred (fun n:Nat=>Even n) := cleanEvenDec

theorem oddHalfFromPA (n:Nat)(hn:¬Even n) : 2*(n/2)+1=n := by
  have hlt : n%2<2 := Nat.mod_lt n (by decide)
  have hr : n%2=1 := by
    cases h : n%2 with
    | zero => exact False.elim (hn ((evenModClean n).mp h))
    | succ k =>
      have h' : k+1<2 := by rw [←h];exact hlt
      have h0 : k=0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (Nat.le_of_lt_succ h'))
      rw [h0]
  have h : 2*(n/2)+1=n := (congrArg (fun t:Nat=>2*(n/2)+t) hr.symm).trans (splitNat (by decide) n)
  exact OddHalfReplay.exportedNegative n (fun no=>no (n/2) h.symm) (n/2) ((ndivIff _ _ _).mpr rfl)

variable {R S:Type*} [CommRing R] [CommRing S] {F:Type*} [FunLike F R S] [RingHomClass F R S]
theorem cleanMapSub (f:F) (x y:R) : f (x-y)=f x-f y := by
  have h1:f (x-y)+f y=f x := (map_add f (x-y) y).symm.trans (congrArg f (sub_add_cancel x y))
  exact add_right_cancel (h1.trans (sub_add_cancel (f x) (f y)).symm)
#print axioms cleanMapSub
theorem exactMapPre (f:F) (b c d:R) (n:Nat) :
    f (preNormCF b c d n) = preNormCF (f b) (f c) (f d) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _|_|_|_|_|k
    · rw [fixStep,fixStep];exact map_zero f
    · rw [fixStep,fixStep];exact map_one f
    · rw [fixStep,fixStep];exact map_one f
    · rw [fixStep,fixStep];rfl
    · rw [fixStep,fixStep];rfl
    · by_cases he : Even k
      · have heq : k+1+1+1+1+1 = 2*(k/2+2)+1 := (congrArg (fun x:Nat=>x+5) (evenHalfPA k he).symm)
        rw [heq,exactOdd,exactOdd]
        by_cases hm : Even (k/2)
        · simp only [if_pos hm,cleanMapSub,map_mul,map_pow,map_one]
          rw [ih _ (halfLift k 4 (by decide)),ih _ (halfLift k 2 (by decide)),ih _ (halfLift k 1 (by decide)),ih _ (halfLift k 3 (by decide))]
        · simp only [if_neg hm,cleanMapSub,map_mul,map_pow,map_one]
          rw [ih _ (halfLift k 4 (by decide)),ih _ (halfLift k 2 (by decide)),ih _ (halfLift k 1 (by decide)),ih _ (halfLift k 3 (by decide))]
      · have heq : k+1+1+1+1+1=2*(k/2+3) := congrArg (fun x:Nat=>x+5) (oddHalfFromPA k he).symm
        rw [heq,exactEven,exactEven]
        simp only [cleanMapSub,map_mul,map_pow]
        have kp:0<k := by cases k with | zero=>exact False.elim (he ⟨0,rfl⟩) | succ k=>exact Nat.succ_pos k
        rw [ih _ (halfLift k 2 (by decide)),ih _ (halfLift k 3 (by decide)),ih _ (Nat.add_lt_add_right (halfLt k kp) 5),ih _ (halfLift k 1 (by decide)),ih _ (halfLift k 4 (by decide))]
#print axioms oddHalfFromPA
#print axioms exactMapPre
end Peanlib.EDSRec
