import Mathlib.Algebra.CharP.Lemmas
import ChooseView
namespace Peanlib.NoncommBinomial
open Peanlib.ScopeListSum Peanlib.PrimorialChooseView
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem appendAssocCF {A:Type}(l r t:List A) : (l++r)++t=l++(r++t) := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (a::·) ih
theorem rangeLoopAppend (n:Nat)(acc:List Nat) : List.range.loop n acc=List.range.loop n []++acc := by
  induction n generalizing acc with
  | zero=>rfl
  | succ n ih=>change List.range.loop n (n::acc)=List.range.loop n [n]++acc;exact (ih (n::acc)).trans ((appendAssocCF (List.range.loop n []) [n] acc).symm.trans (congrArg (·++acc) (ih [n])).symm)
theorem rangeSuccCF (n:Nat) : List.range (n+1)=List.range n++[n] := rangeLoopAppend n [n]
theorem mapAppendCF {A:Type}{B:Type u}(f:A→B)(l r:List A) : (l++r).map f=l.map f++r.map f := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (f a::·) ih
theorem foldSnocCF {R:Type u}[AddMonoid R](l:List R)(x:R) : (l++[x]).foldr (·+·) 0=l.foldr (·+·) 0+x := by
  induction l with | nil=>exact (add_zero _).trans (zero_add _).symm | cons a l ih=>exact (congrArg (a+·) ih).trans (add_assoc _ _ _).symm

theorem congr2 {A B C:Type u}(f:A→B→C){a a' : A}{b b' : B}(h:a=a')(k:b=b') : f a b=f a' b' := by cases h;cases k;rfl
def sr {R:Type u}[AddMonoid R](n:Nat)(f:Nat→R) : R := ((List.range n).map f).foldr (·+·) 0
theorem srLast {R:Type u}[AddMonoid R](n:Nat)(f:Nat→R) : sr (n+1) f=sr n f+f n := by unfold sr;rw [rangeSuccCF,mapAppendCF];exact foldSnocCF _ _
theorem srHead {R:Type u}[AddMonoid R](n:Nat)(f:Nat→R) : sr (n+1) f=f 0+sr n (fun i=>f (i+1)) := by
  induction n with
  | zero=>exact (srLast 0 f).trans ((zero_add _).trans (add_zero _).symm)
  | succ n ih=>exact (srLast (n+1) f).trans ((congrArg (·+f (n+1)) ih).trans ((add_assoc _ _ _).trans (congrArg (f 0+·) (srLast n (fun i=>f (i+1))).symm)))
theorem srCongr {R:Type u}[AddMonoid R](n:Nat)(f g:Nat→R)(h:∀ i,i<n→f i=g i) : sr n f=sr n g := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact (srLast n f).trans ((congr2 (·+·) (ih (fun i hi=>h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))).trans (srLast n g).symm)
theorem srAdd {R:Type u}[AddCommMonoid R](n:Nat)(f g:Nat→R) : sr n (fun i=>f i+g i)=sr n f+sr n g := by
  induction n with
  | zero=>exact (add_zero _).symm
  | succ n ih=>
    rw [srLast,srLast n f,srLast n g,ih]
    exact (add_assoc _ _ _).trans ((congrArg (sr n f+·) ((add_assoc _ _ _).symm.trans ((congrArg (·+g n) (add_comm (sr n g) (f n))).trans (add_assoc _ _ _)))).trans (add_assoc _ _ _).symm)

theorem srMul {R:Type u}[Semiring R](n:Nat)(x:R)(f:Nat→R) : sr n (fun i=>x*f i)=x*sr n f := by
  induction n with
  | zero=>exact (mul_zero _).symm
  | succ n ih=>rw [srLast,srLast n f,ih,mul_add]

theorem castSuccCF {R:Type u}[Semiring R](n:Nat) : ((n+1:Nat):R)=(n:R)+1 := AddMonoidWithOne.natCast_succ n
theorem castAddCF {R:Type u}[Semiring R](a b:Nat) : ((a+b:Nat):R)=(a:R)+(b:R) := by
  induction b with
  | zero=>exact (add_zero (a:R)).symm.trans (congrArg ((a:R)+·) Nat.cast_zero.symm)
  | succ b ih=>exact (castSuccCF (a+b)).trans ((congrArg (·+1) ih).trans ((add_assoc _ _ _).trans (congrArg ((a:R)+·) (castSuccCF b).symm)))
theorem castMulCF {R:Type u}[Semiring R](a b:Nat) : ((a*b:Nat):R)=(a:R)*(b:R) := by
  induction b with
  | zero=>exact (Nat.cast_zero).trans ((mul_zero (a:R)).symm.trans (congrArg ((a:R)*·) Nat.cast_zero.symm))
  | succ b ih=>exact (congrArg (fun z:Nat=>(z:R)) (Nat.mul_succ a b)).trans ((castAddCF (a*b) a).trans ((congrArg (·+(a:R)) ih).trans ((congrArg ((a:R)*(b:R)+·) (mul_one (a:R)).symm).trans ((mul_add _ _ _).symm.trans (congrArg ((a:R)*·) (castSuccCF b).symm)))))

theorem castCommCF {R:Type u}[Semiring R](n:Nat)(x:R) : Commute (n:R) x := by
  induction n with
  | zero=>show ((0:Nat):R)*x=x*((0:Nat):R);rw [Nat.cast_zero,zero_mul,mul_zero]
  | succ n ih=>show ((n+1:Nat):R)*x=x*((n+1:Nat):R);rw [castSuccCF,add_mul,mul_add,ih.eq,one_mul,mul_one]

theorem selfPowComm {R:Type u}[Semiring R](x:R)(n:Nat) : Commute (x^n) x := (Commute.refl x).pow_left n

def term {R:Type u}[Semiring R](n k:Nat)(x y:R) : R := (chooseNat n k:R)*x^k*y^(n-k)
def B {R:Type u}[Semiring R](n:Nat)(x y:R) : R := sr (n+1) (fun k=>term n k x y)
theorem termZero {R:Type u}[Semiring R](n:Nat)(x y:R) : term n 0 x y=y^n := by
  unfold term
  have h:chooseNat n 0=1:=by cases n <;> rfl
  rw [h,Nat.sub_zero,Nat.cast_one,pow_zero,mul_one,one_mul]
theorem termLast {R:Type u}[Semiring R](n:Nat)(x y:R) : term n n x y=x^n := by unfold term;rw [chooseSelf,Nat.cast_one,one_mul];have e:n-n=0:=subZero (Nat.le_refl n);rw [e,pow_zero,mul_one]
theorem subPredCF (n j:Nat)(h:j<n) : n-j=(n-(j+1))+1 := by
  have e:(j+1)+(n-(j+1))=n:=addSub h
  have e' : j+((n-(j+1))+1)=n := (congrArg (j+·) (Nat.add_comm (n-(j+1)) 1)).trans ((Nat.add_assoc j 1 _).symm.trans e)
  exact (readSub e').symm

def secondTerm {R:Type u}[Semiring R](n j:Nat)(x y:R) : R := (chooseNat n (j+1):R)*x^(j+1)*y^(n-j)
theorem termPascal {R:Type u}[Semiring R](n j:Nat)(x y:R) : term (n+1) (j+1) x y=x*term n j x y+secondTerm n j x y := by
  unfold term secondTerm
  rw [chooseNat,castAddCF,Nat.succ_sub_succ_eq_sub,add_mul,add_mul,pow_succ x j]
  apply congrArg (·+ (chooseNat n (j+1):R)*(x^j*x)*y^(n-j))
  exact (congrArg (·*y^(n-j)) ((mul_assoc (chooseNat n j:R) (x^j) x).symm.trans (((castCommCF (chooseNat n j) x).mul_left (selfPowComm x j)).eq))).trans (mul_assoc _ _ _)
theorem secondBelow {R:Type u}[Semiring R](n j:Nat)(h:j<n)(x y:R)(hxy:Commute x y) : secondTerm n j x y=y*term n (j+1) x y := by
  unfold secondTerm term
  rw [subPredCF n j h,pow_succ y (n-(j+1))]
  exact (mul_assoc ((chooseNat n (j+1):R)*x^(j+1)) (y^(n-(j+1))) y).symm.trans ((((castCommCF (chooseNat n (j+1)) y).mul_left (hxy.pow_left (j+1))).mul_left (selfPowComm y (n-(j+1)))).eq)
theorem secondLast {R:Type u}[Semiring R](n:Nat)(x y:R) : secondTerm n n x y=0 := by unfold secondTerm;rw [chooseEmpty (Nat.lt_succ_self _),Nat.cast_zero,zero_mul,zero_mul]

theorem BHead {R:Type u}[Semiring R](n:Nat)(x y:R) : B n x y=y^n+sr n (fun i=>term n (i+1) x y) := by unfold B;exact (srHead n _).trans (congrArg (·+sr n _) (termZero n x y))
theorem BStep {R:Type u}[Semiring R](n:Nat)(x y:R)(hxy:Commute x y) : B (n+1) x y=(x+y)*B n x y := by
  have e1:=BHead (n+1) x y
  have e2:sr (n+1) (fun i=>term (n+1) (i+1) x y)=sr (n+1) (fun i=>x*term n i x y)+sr (n+1) (fun i=>secondTerm n i x y) := (srCongr _ _ _ (fun i _=>termPascal n i x y)).trans (srAdd _ _ _)
  have e3:sr (n+1) (fun i=>secondTerm n i x y)=y*sr n (fun i=>term n (i+1) x y) := by
    rw [srLast,secondLast,add_zero]
    exact (srCongr _ _ _ (fun i hi=>secondBelow n i hi x y hxy)).trans (srMul _ _ _)
  have e4:sr (n+1) (fun i=>x*term n i x y)=x*B n x y:=srMul _ _ _
  calc
    _=y^(n+1)+(x*B n x y+y*sr n (fun i=>term n (i+1) x y)) := e1.trans (congrArg (y^(n+1)+·) (e2.trans (congr2 (·+·) e4 e3)))
    _=x*B n x y+y*(y^n+sr n (fun i=>term n (i+1) x y)) := by
      rw [pow_succ,mul_add,(selfPowComm y n).eq]
      exact (add_assoc _ _ _).symm.trans ((congrArg (·+y*sr n (fun i=>term n (i+1) x y)) (add_comm _ _)).trans (add_assoc _ _ _))
    _=x*B n x y+y*B n x y := congrArg (x*B n x y+·) (congrArg (y*·) (BHead n x y).symm)
    _=_ := (add_mul _ _ _).symm
theorem BValue {R:Type u}[Semiring R](n:Nat)(x y:R)(hxy:Commute x y) : B n x y=(x+y)^n := by
  induction n with
  | zero=>exact (BHead 0 x y).trans ((congrArg (·+0) (pow_zero y)).trans ((add_zero _).trans (pow_zero (x+y)).symm))
  | succ n ih=>exact (BStep n x y hxy).trans ((congrArg ((x+y)*·) ih).trans (((selfPowComm (x+y) n).symm.eq).trans (pow_succ _ _).symm))
end Peanlib.NoncommBinomial
#print axioms Peanlib.NoncommBinomial.BValue
