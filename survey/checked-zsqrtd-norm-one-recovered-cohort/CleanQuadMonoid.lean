import ZsqrtdMulSupport
namespace Peanlib.QuadCleanRingRecovered
open Peanlib.Compare Peanlib.SignedEncoding Peanlib.ZsqrtdMulSupport
set_option maxHeartbeats 0
private theorem shuffleFour (a b c d:Nat) : (a+b)+(c+d)=(a+d)+(b+c) := by
  calc
    _ = ((a+b)+c)+d := (Nat.add_assoc _ _ _).symm
    _ = (a+(b+c))+d := congrArg (fun z=>z+d) (Nat.add_assoc _ _ _)
    _ = (a+d)+(b+c) := Nat.add_right_comm _ _ _

private theorem natAddMul (a b c:Nat) : (a+b)*c=a*c+b*c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ,Nat.mul_succ a,Nat.mul_succ b,ih]
    exact Nat.add_add_add_comm _ _ _ _

private theorem natMulAssoc (a b c:Nat) : (a*b)*c=a*(b*c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Nat.mul_succ,Nat.mul_succ b,Nat.mul_add,ih]

theorem rawMulAssocCF (a b c:Code) :
  rawMul (rawMul a b) c = rawMul a (rawMul b c) := by
  cases a with | mk ap an =>
  cases b with | mk bp bn =>
  cases c with | mk cp cn =>
  change Code.mk (((ap*bp+an*bn)*cp)+((an*bp+ap*bn)*cn))
    (((an*bp+ap*bn)*cp)+((ap*bp+an*bn)*cn)) =
    Code.mk ((ap*(bp*cp+bn*cn))+(an*(bn*cp+bp*cn)))
    ((an*(bp*cp+bn*cn))+(ap*(bn*cp+bp*cn)))
  have p : ((ap*bp+an*bn)*cp)+((an*bp+ap*bn)*cn) =
      (ap*(bp*cp+bn*cn))+(an*(bn*cp+bp*cn)) := by
    rw [natAddMul,natAddMul,Nat.mul_add,Nat.mul_add,natMulAssoc,natMulAssoc,natMulAssoc,natMulAssoc]
    exact shuffleFour _ _ _ _
  have n : ((an*bp+ap*bn)*cp)+((ap*bp+an*bn)*cn) =
      (an*(bp*cp+bn*cn))+(ap*(bn*cp+bp*cn)) := by
    rw [natAddMul,natAddMul,Nat.mul_add,Nat.mul_add,natMulAssoc,natMulAssoc,natMulAssoc,natMulAssoc]
    exact shuffleFour _ _ _ _
  rw [p,n]

theorem intMulAssocCF (a b c:Int) : (a*b)*c=a*(b*c) := by
  have e:=congrArg decode (rawMulAssocCF (encode a) (encode b) (encode c))
  simp only [rawMul_correct,decode_encode] at e
  exact e
theorem intAddAssocCF (a b c:Int) : (a+b)+c=a+(b+c) := by
  have e : rawAdd (rawAdd (encode a) (encode b)) (encode c)=rawAdd (encode a) (rawAdd (encode b) (encode c)) :=
    congrArg₂ Code.mk (Nat.add_assoc _ _ _) (Nat.add_assoc _ _ _)
  have f:=congrArg decode e
  simp only [rawAdd_correct,decode_encode] at f
  exact f
theorem decodePC (d:Nat):decode (pc d)=Int.ofNat d := Peanis.Analysis.Difference.pos d


theorem intAddCommCF (a b:Int):a+b=b+a := by
 have e:rawAdd (encode a) (encode b)=rawAdd (encode b) (encode a) := congrArg₂ Code.mk (Nat.add_comm _ _) (Nat.add_comm _ _)
 have h:=congrArg decode e
 simp only [rawAdd_correct,decode_encode] at h
 exact h
theorem intMulCommXCF (a b:Int):a*b=b*a := by
 let A:=encode a;let B:=encode b
 have re:A.pos*B.pos+A.neg*B.neg=B.pos*A.pos+B.neg*A.neg :=
   congrArg₂ Nat.add (Nat.mul_comm _ _) (Nat.mul_comm _ _)
 have im:A.neg*B.pos+A.pos*B.neg=B.neg*A.pos+B.pos*A.neg :=
   (Nat.add_comm _ _).trans (congrArg₂ Nat.add (Nat.mul_comm _ _) (Nat.mul_comm _ _))
 have h:=congrArg decode (show rawMul A B=rawMul B A from congrArg₂ Code.mk re im)
 simp only [A,B,rawMul_correct,decode_encode] at h
 exact h
theorem intAddMulCF (a b c:Int):(a+b)*c=a*c+b*c := by
 let A:=encode a;let B:=encode b;let C:=encode c
 have e:rawMul (rawAdd A B) C=rawAdd (rawMul A C) (rawMul B C) := by
  apply congrArg₂ Code.mk
  · change (A.pos+B.pos)*C.pos+(A.neg+B.neg)*C.neg=(A.pos*C.pos+A.neg*C.neg)+(B.pos*C.pos+B.neg*C.neg)
    rw [natAddMul,natAddMul];exact Nat.add_add_add_comm _ _ _ _
  · change (A.neg+B.neg)*C.pos+(A.pos+B.pos)*C.neg=(A.neg*C.pos+A.pos*C.neg)+(B.neg*C.pos+B.pos*C.neg)
    rw [natAddMul,natAddMul];exact Nat.add_add_add_comm _ _ _ _
 have h:=congrArg decode e
 simp only [A,B,C,rawMul_correct,rawAdd_correct,decode_encode] at h
 exact h
theorem intMulAddClean (a b c:Int):a*(b+c)=a*b+a*c :=
 (intMulCommXCF _ _).trans ((intAddMulCF _ _ _).trans (congrArg₂ Int.add (intMulCommXCF _ _) (intMulCommXCF _ _)))
theorem intAddAddCommClean (a b c d:Int) : (a+b)+(c+d)=(a+c)+(b+d) := by
  calc
    (a+b)+(c+d) = a+(b+(c+d)) := intAddAssocCF _ _ _
    _ = a+((b+c)+d) := congrArg (a+·) (intAddAssocCF _ _ _).symm
    _ = a+((c+b)+d) := congrArg (fun z:Int=>a+(z+d)) (intAddCommCF b c)
    _ = a+(c+(b+d)) := congrArg (a+·) (intAddAssocCF _ _ _)
    _ = (a+c)+(b+d) := (intAddAssocCF _ _ _).symm
theorem intMulOneCF (a:Int):a*1=a := by
 cases a with
 | ofNat a=>exact congrArg Int.ofNat (Nat.mul_one a)
 | negSucc a=>exact congrArg Int.negOfNat (Nat.mul_one a.succ)
theorem intZeroMul (a:Int):0*a=0 := by
 cases a with
 | ofNat n=>exact congrArg Int.ofNat (Nat.zero_mul n)
 | negSucc n=>exact congrArg Int.negOfNat (Nat.zero_mul n.succ)
theorem addZeroCF (a:Int):a+0=a := by cases a <;> rfl
theorem zeroAdd (a:Int):0+a=a := (intAddCommCF _ _).trans (addZeroCF _)
theorem tripleSwap (d a b:Int):d*a*b=d*b*a := by
 rw [intMulAssocCF d a b,intMulAssocCF d b a,intMulCommXCF a b]
theorem fourReorder (a b c d:Int) : (a+d)+(b+c)=(a+b)+(c+d) :=
  (intAddAddCommClean a d b c).trans (congrArg ((a+b)+·) (intAddCommCF d c))
theorem fourMulSwap (d a b c:Int) : (d*(a*b))*c=a*((d*b)*c) := by
  calc
    _ = ((d*a)*b)*c := congrArg (·*c) (intMulAssocCF d a b).symm
    _ = ((a*d)*b)*c := congrArg (fun x:Int=>(x*b)*c) (intMulCommXCF d a)
    _ = (a*(d*b))*c := congrArg (·*c) (intMulAssocCF a d b)
    _ = _ := intMulAssocCF a (d*b) c
theorem assocRe (d a b c e f g:Int) :
    (a*c+d*b*e)*f+d*(a*e+b*c)*g = a*(c*f+d*e*g)+d*b*(c*g+e*f) := by
  rw [intAddMulCF (a*c) (d*b*e) f,intMulAddClean d (a*e) (b*c),intAddMulCF (d*(a*e)) (d*(b*c)) g,
    intMulAddClean a (c*f) (d*e*g),intMulAddClean (d*b) (c*g) (e*f)]
  rw [intMulAssocCF a c f,intMulAssocCF (d*b) e f,fourMulSwap d a e g,←intMulAssocCF d b c,intMulAssocCF (d*b) c g]
  exact fourReorder _ _ _ _
theorem assocIm (d a b c e f g:Int) :
    (a*c+d*b*e)*g+(a*e+b*c)*f = a*(c*g+e*f)+b*(c*f+d*e*g) := by
  rw [intAddMulCF,intAddMulCF,intMulAddClean,intMulAddClean]
  have h1:(d*b*e)*g=b*(d*e*g) := by
    rw [intMulCommXCF d b,intMulAssocCF b d e,intMulAssocCF b (d*e) g]
  rw [intMulAssocCF a c g,h1,intMulAssocCF a e f,intMulAssocCF b c f]
  exact fourReorder _ _ _ _
theorem qMulAssoc {d:Int} (x y z:Zsqrtd d) : (x*y)*z=x*(y*z) := by
  apply ext
  · exact assocRe d x.re x.im y.re y.im z.re z.im
  · exact assocIm d x.re x.im y.re y.im z.re z.im
theorem qOneMul {d:Int} (x:Zsqrtd d) : (1:Zsqrtd d)*x=x := by
  apply ext
  · change (1:Int)*x.re+d*0*x.im=x.re
    rw [intMulCommXCF 1 x.re,intMulOneCF,Int.mul_zero,intZeroMul]
    exact addZeroCF _
  · change (1:Int)*x.im+0*x.re=x.im
    rw [intMulCommXCF 1 x.im,intMulOneCF,intZeroMul]
    exact addZeroCF _
theorem qMulOne {d:Int} (x:Zsqrtd d) : x*1=x := by
  apply ext
  · change x.re*1+d*x.im*0=x.re
    rw [intMulOneCF,Int.mul_zero]
    exact addZeroCF _
  · change x.re*0+x.im*1=x.im
    rw [Int.mul_zero,intMulOneCF]
    exact zeroAdd _
theorem qMulComm {d:Int} (x y:Zsqrtd d) : x*y=y*x := by
  apply ext
  · change x.re*y.re+d*x.im*y.im=y.re*x.re+d*y.im*x.im
    rw [intMulCommXCF x.re y.re,tripleSwap d x.im y.im]
  · change x.re*y.im+x.im*y.re=y.re*x.im+y.im*x.re
    rw [intMulCommXCF x.re y.im,intMulCommXCF x.im y.re,intAddCommCF]
@[instance_reducible] def qMonoid (d:Int) : Monoid (Zsqrtd d) where
  mul := fun a b=>a*b
  one := 1
  mul_assoc := qMulAssoc
  one_mul := qOneMul
  mul_one := qMulOne
  npow := @npowRec (Zsqrtd d) ⟨1⟩ ⟨(·*·)⟩
  npow_zero := fun _=>rfl
  npow_succ := fun _ _=>rfl
@[instance_reducible] def rawMonoid (d:Int) : Monoid (Zsqrtd d) := (@Zsqrtd.commRing d).toMonoid
abbrev qUnit {d:Int} (x:Zsqrtd d) := @IsUnit (Zsqrtd d) (qMonoid d) x

end Peanlib.QuadCleanRingRecovered
#print axioms Peanlib.QuadCleanRingRecovered.qMonoid
#print axioms Peanlib.QuadCleanRingRecovered.qMulAssoc
#print axioms Peanlib.QuadCleanRingRecovered.qMulComm
#print axioms Peanlib.QuadCleanRingRecovered.intAddAddCommClean
#print axioms Peanlib.QuadCleanRingRecovered.intMulOneCF
#print axioms Peanlib.QuadCleanRingRecovered.intZeroMul
