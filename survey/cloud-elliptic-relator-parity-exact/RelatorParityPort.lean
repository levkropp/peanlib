import AtomHost
namespace Peanlib.EDSAtomIndex
open Peanlib.QuadClassRing
variable {R:Type u} [CommRing R]
private abbrev oneI := Int.ofNat 1
private abbrev twoI := Int.ofNat 2
private abbrev zeroI := Int.ofNat 0
private abbrev plusOne (m:Int):Int := Int.add m oneI
private abbrev minusOne (m:Int):Int := Int.add m (Int.neg oneI)
private abbrev plusTwo (m:Int):Int := Int.add m twoI
private abbrev minusTwo (m:Int):Int := Int.add m (Int.neg twoI)
private theorem addZero (x:Int):Int.add x zeroI=x := (q_int_add_comm x zeroI).trans (q_int_zero_add x)
private theorem swapMiddle (x s y t:Int):Int.add (Int.add x s) (Int.add y t)=Int.add (Int.add x y) (Int.add s t) := by
  rw [q_int_add_assoc x s (Int.add y t),←q_int_add_assoc s y t,q_int_add_comm s y,q_int_add_assoc y s t,←q_int_add_assoc x y (Int.add s t)]
private theorem evenSum (m:Int):Int.add (plusOne m) (minusOne m)=Int.mul twoI m := by
  unfold plusOne minusOne
  rw [swapMiddle]
  change Int.add (Int.add m m) zeroI=Int.mul twoI m
  exact (addZero _).trans (eds_double_add m)
private theorem evenDiff (m:Int):Int.add (plusOne m) (Int.neg (minusOne m))=twoI := by
  unfold plusOne minusOne
  rw [q_int_neg_add,swapMiddle]
  change Int.add (Int.add m (Int.neg m)) twoI=twoI
  rw [q_int_sub_self,q_int_zero_add]
private theorem plusPlus (m:Int):Int.add (plusOne m) oneI=plusTwo m := by
  unfold plusOne plusTwo
  rw [q_int_add_assoc]
  rfl
private theorem plusMinus (m:Int):Int.add (plusOne m) (Int.neg oneI)=m := by
  unfold plusOne
  rw [q_int_add_assoc,q_int_sub_self];exact addZero m
private theorem minusPlus (m:Int):Int.add (minusOne m) oneI=m := q_int_sub_add_cancel m oneI
private theorem minusMinus (m:Int):Int.add (minusOne m) (Int.neg oneI)=minusTwo m := by
  unfold minusOne minusTwo
  rw [q_int_add_assoc];rfl
private theorem oddSum (m:Int):Int.add (plusOne m) m=Int.add (Int.mul twoI m) oneI := by
  unfold plusOne
  rw [q_int_add_assoc,q_int_add_comm oneI m,←q_int_add_assoc,eds_double_add]
private theorem oddDiff (m:Int):Int.add (plusOne m) (Int.neg m)=oneI := by
  unfold plusOne
  rw [q_int_add_assoc,q_int_add_comm oneI (Int.neg m),←q_int_add_assoc,q_int_sub_self,q_int_zero_add]
abbrev relCF (W:Int→R)(p q r s:Int):R :=
  W (Int.add (Int.add p q) s)*W (Int.add p (Int.neg q))*W (Int.add r s)*W r
   - W (Int.add (Int.add p r) s)*W (Int.add p (Int.neg r))*W (Int.add q s)*W q
   + W (Int.add (Int.add q r) s)*W (Int.add q (Int.neg r))*W (Int.add p s)*W p
private theorem sq (x:R):x^2=x*x := by rw [pow_succ,pow_one]
private theorem cube (x:R):x^3=x*x*x := by rw [pow_succ,sq]
private theorem turnFour (d m b:R) : d*m*b*b=(b*b)*m*d := by
  calc
    _ = (d*m)*(b*b) := mul_assoc (d*m) b b
    _ = (b*b)*(d*m) := mul_comm _ _
    _ = (b*b)*(m*d) := congrArg (fun x:R=>(b*b)*x) (mul_comm d m)
    _ = _ := (mul_assoc (b*b) m d).symm
private theorem twistFour (m b c:R) : m*b*c*c=(b*m)*(c*c) :=
  (mul_assoc (m*b) c c).trans (congrArg (fun x:R=>x*(c*c)) (mul_comm m b))
private theorem joinTriple (a b:R):a*b*b*b=a*(b*b*b) :=
  (congrArg (fun x:R=>x*b) (mul_assoc a b b)).trans (mul_assoc a (b*b) b)
private theorem turnTriple (a b:R):a*b*a*a=b*(a*a*a) :=
  (congrArg (fun x:R=>x*a*a) (mul_comm a b)).trans (joinTriple b a)
theorem exactRelEven (W:Int→R)(m:Int) :
  relCF W (plusOne m) (minusOne m) oneI zeroI =
    W (Int.mul twoI m)*W twoI*W oneI^2
    - W (minusOne m)^2*W m*W (plusTwo m)
    + W (minusTwo m)*W m*W (plusOne m)^2 := by
  unfold relCF
  repeat rw [addZero]
  rw [evenSum,evenDiff,plusPlus,plusMinus,minusPlus,minusMinus,sq,sq,sq]
  exact congrArg₂ (·+·)
    (congrArg₂ (·-·) (mul_assoc _ _ _) (turnFour _ _ _))
    (twistFour _ _ _)

theorem exactRelOdd (W:Int→R)(m:Int) :
  relCF W (plusOne m) m oneI zeroI =
    W (Int.add (Int.mul twoI m) oneI)*W oneI^3
    - W (plusTwo m)*W m^3 + W (minusOne m)*W (plusOne m)^3 := by
  unfold relCF
  repeat rw [addZero]
  rw [oddSum,oddDiff,plusPlus,plusMinus,cube,cube,cube]
  exact congrArg₂ (·+·)
    (congrArg₂ (·-·) (joinTriple _ _) (joinTriple _ _))
    (turnTriple _ _)
#print axioms evenSum
#print axioms evenDiff
#print axioms oddSum
#print axioms oddDiff
#print axioms exactRelEven
#print axioms exactRelOdd
end Peanlib.EDSAtomIndex
