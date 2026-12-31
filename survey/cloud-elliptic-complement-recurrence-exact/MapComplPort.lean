import ComplRecPort
namespace Peanlib.EDSRec
local instance (priority:=10000) complMapEven : DecidablePred (fun n:Nat=>Even n) := cleanEvenDec
variable {R S:Type*} [CommRing R] [CommRing S] {F:Type*} [FunLike F R S] [RingHomClass F R S]
private theorem halfLiftTwo (n:Nat):n/2+1<n+2 :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_right (halfLe n) 1) (Nat.lt_succ_self (n+1))

theorem exactMapComplRec (f:F)(b c d:R)(k:Int)(n:Nat) :
    f (complRecCF b c d k n)=complRecCF (f b) (f c) (f d) k n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases n with _|_|j
    · rw [complFixStep,complFixStep];exact map_zero f
    · rw [complFixStep,complFixStep];exact map_one f
    · by_cases he:Even j
      · have e:j+1+1=2*(j/2+1) := congrArg (fun x:Nat=>x+2) (evenHalfPA j he).symm
        rw [e,exactComplEven,exactComplEven,map_mul,exactMapComplTwo,ih _ (halfLiftTwo j)]
      · have e:j+1+1=2*(j/2+1)+1 := congrArg (fun x:Nat=>x+2) (oddHalfFromPA j he).symm
        rw [e,exactComplOdd,exactComplOdd]
        repeat first | rw [cleanMapSub] | rw [map_mul] | rw [map_pow] | rw [exactMapNorm]
        have jp:0<j := by cases j with | zero=>exact False.elim (he ⟨0,rfl⟩) | succ j=>exact Nat.succ_pos j
        rw [ih _ (halfLiftTwo j),ih _ (Nat.add_lt_add_right (halfLt j jp) 2)]

def complIntCF (b c d:R)(k n:Int):R := n.sign * complRecCF b c d k n.natAbs

theorem exactMapComplInt (f:F)(b c d:R)(k n:Int) :
    f (complIntCF b c d k n)=complIntCF (f b) (f c) (f d) k n := by
  unfold complIntCF
  rw [map_mul,mapSign,exactMapComplRec]

#print axioms exactMapComplRec
#print axioms complIntCF
#print axioms exactMapComplInt
end Peanlib.EDSRec
