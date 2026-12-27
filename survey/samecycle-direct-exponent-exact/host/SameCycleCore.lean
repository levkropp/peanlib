-- DRAFT ONLY. Entire native carrier arbitrary, no DecidableEq/Finite assumption.
-- Mathematical reduction: signed finite orbit witness iff two forward finite
-- iterates meet. Construct the canonical signed gap using actual PA addition
-- cancellation/total finite index arithmetic from the immutable modulo receipt.
import SameCycleExponentLink
import Mathlib.GroupTheory.Perm.Cycle.Basic
open Peanlib.FormPermModuloSupport Peanlib.SameCycleExponentLink
namespace Peanlib.SameCycleCore
universe u
set_option maxHeartbeats 0
set_option maxRecDepth 100000
variable {A:Type u}
abbrev MC := ReplayModulo.exportedNegative

-- All original Perm operations normalized by constructor fields.
def invCF (p:Equiv.Perm A):Equiv.Perm A := ⟨p.invFun,p.toFun,p.right_inv,p.left_inv⟩
def mulCF (p q:Equiv.Perm A):Equiv.Perm A :=
  ⟨fun x=>p.toFun (q.toFun x),fun x=>q.invFun (p.invFun x),
   fun x=>(congrArg q.invFun (p.left_inv (q.toFun x))).trans (q.left_inv x),
   fun x=>(congrArg p.toFun (q.right_inv (p.invFun x))).trans (p.right_inv x)⟩
def oneCF : Equiv.Perm A := ⟨id,id,fun _=>rfl,fun _=>rfl⟩

theorem iterEndStep (f:A→A)(n:Nat)(x:A):Nat.iterate f (n+1) x=f (Nat.iterate f n x) := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>exact ih (f x)

theorem iterAdd (f:A→A)(a b:Nat)(x:A):
    Nat.iterate f (a+b) x=Nat.iterate f a (Nat.iterate f b x) := by
  induction b generalizing x with
  | zero=>rfl
  | succ b ih=>exact ih (f x)

theorem iterLeft (p:Equiv.Perm A)(n:Nat)(x:A):
    Nat.iterate p.invFun n (Nat.iterate p.toFun n x)=x := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>
    rw [iterEndStep p.toFun n x]
    change Nat.iterate p.invFun n (p.invFun (p.toFun (Nat.iterate p.toFun n x)))=x
    rw [p.left_inv]
    exact ih x

theorem iterRight (p:Equiv.Perm A)(n:Nat)(x:A):
    Nat.iterate p.toFun n (Nat.iterate p.invFun n x)=x := by
  induction n generalizing x with
  | zero=>rfl
  | succ n ih=>
    rw [iterEndStep p.invFun n x]
    change Nat.iterate p.toFun n (p.toFun (p.invFun (Nat.iterate p.invFun n x)))=x
    rw [p.right_inv]
    exact ih x

def powCF (p:Equiv.Perm A)(n:Nat):Equiv.Perm A :=
  ⟨Nat.iterate p.toFun n,Nat.iterate p.invFun n,iterLeft p n,iterRight p n⟩
def zpowCF (p:Equiv.Perm A):Int→Equiv.Perm A
  | Int.ofNat n=>powCF p n
  | Int.negSucc n=>invCF (powCF p (n+1))

def sameCF (p:Equiv.Perm A)(x y:A):Prop:=∃ k:Int,(zpowCF p k).toFun x=y
def balancedCF (p:Equiv.Perm A)(x y:A):Prop:=
  ∃ a b:Nat,Nat.iterate p.toFun a x=Nat.iterate p.toFun b y

theorem iterCancel (p:Equiv.Perm A)(n:Nat){x y:A}
    (h:Nat.iterate p.toFun n x=Nat.iterate p.toFun n y):x=y :=
  (iterLeft p n x).symm.trans ((congrArg (Nat.iterate p.invFun n) h).trans (iterLeft p n y))

-- Obtain a real gap from a constructive order witness, then use the actual
-- PA additive cancellation law (feUndoPA via fmBase MC) to identify it with
-- the canonical natural subtraction. This arithmetic is used in both signed branches.
theorem canonicalGapPA {a b:Nat}(h:b≤a):b+(a-b)=a := canonicalGapDirectPA h

theorem toBalanced (p:Equiv.Perm A){x y:A}(h:sameCF p x y):balancedCF p x y := by
  obtain ⟨k,e⟩:=h
  cases k with
  | ofNat n=>exact ⟨n,0,e⟩
  | negSucc n=>
    have he:Nat.iterate p.invFun (n+1) x=y:=e
    exact ⟨0,n+1,(iterRight p (n+1) x).symm.trans (congrArg (Nat.iterate p.toFun (n+1)) he)⟩

theorem fromBalanced (p:Equiv.Perm A){x y:A}(h:balancedCF p x y):sameCF p x y := by
  obtain ⟨a,b,e⟩:=h
  by_cases hba:b≤a
  · let d:=a-b
    have hs:b+d=a:=canonicalGapPA hba
    have he:Nat.iterate p.toFun b (Nat.iterate p.toFun d x)=Nat.iterate p.toFun b y :=
      (iterAdd p.toFun b d x).symm.trans ((congrArg (fun k=>Nat.iterate p.toFun k x) hs).trans e)
    exact ⟨Int.ofNat d,iterCancel p b he⟩
  · have hab:a≤b:=Nat.le_of_lt (Nat.lt_of_not_ge hba)
    let d:=b-a
    have hs:a+d=b:=canonicalGapPA hab
    have he:Nat.iterate p.toFun a x=Nat.iterate p.toFun a (Nat.iterate p.toFun d y) :=
      e.trans ((congrArg (fun k=>Nat.iterate p.toFun k y) hs.symm).trans (iterAdd p.toFun a d y))
    have ex:x=Nat.iterate p.toFun d y:=iterCancel p a he
    have hx:Nat.iterate p.invFun d x=y:=(congrArg (Nat.iterate p.invFun d) ex).trans (iterLeft p d y)
    cases hd:d with
    | zero=>exact ⟨Int.ofNat 0,(congrArg (fun k=>Nat.iterate p.invFun k x) hd).symm.trans hx⟩
    | succ k=>exact ⟨Int.negSucc k,(congrArg (fun d=>Nat.iterate p.invFun d x) hd).symm.trans hx⟩

theorem reflCF (p:Equiv.Perm A)(x:A):sameCF p x x :=
  ⟨Int.ofNat 0,rfl⟩

theorem posStepCF (p:Equiv.Perm A)(n:Nat)(x:A):sameCF p x ((powCF p n).toFun x) :=
  ⟨Int.ofNat n,rfl⟩

theorem signedStepCF (p:Equiv.Perm A)(n:Int)(x:A):sameCF p x ((zpowCF p n).toFun x) :=
  ⟨n,rfl⟩

theorem symmCF (p:Equiv.Perm A){x y:A}(h:sameCF p x y):sameCF p y x := by
  obtain ⟨a,b,e⟩:=toBalanced p h
  exact fromBalanced p ⟨b,a,e.symm⟩

theorem transCF (p:Equiv.Perm A){x y z:A}(hx:sameCF p x y)(hy:sameCF p y z):sameCF p x z := by
  obtain ⟨a,b,e⟩:=toBalanced p hx
  obtain ⟨c,d,e'⟩:=toBalanced p hy
  refine fromBalanced p ⟨c+a,b+d,?_⟩
  calc
    _=Nat.iterate p.toFun c (Nat.iterate p.toFun a x):=iterAdd _ _ _ _
    _=Nat.iterate p.toFun c (Nat.iterate p.toFun b y):=congrArg (Nat.iterate p.toFun c) e
    _=Nat.iterate p.toFun (c+b) y:=(iterAdd _ _ _ _).symm
    _=Nat.iterate p.toFun (b+c) y:=congrArg (fun k=>Nat.iterate p.toFun k y) (expCommPA c b)
    _=Nat.iterate p.toFun b (Nat.iterate p.toFun c y):=iterAdd _ _ _ _
    _=Nat.iterate p.toFun b (Nat.iterate p.toFun d z):=congrArg (Nat.iterate p.toFun b) e'
    _=Nat.iterate p.toFun (b+d) z:=(iterAdd _ _ _ _).symm

theorem balancedInvCF (p:Equiv.Perm A){x y:A}(h:balancedCF (invCF p) x y):balancedCF p x y := by
  obtain ⟨a,b,e⟩:=h
  change Nat.iterate p.invFun a x=Nat.iterate p.invFun b y at e
  refine ⟨b,a,?_⟩
  calc
    _=Nat.iterate p.toFun b (Nat.iterate p.toFun a (Nat.iterate p.invFun a x)):=
      congrArg (Nat.iterate p.toFun b) (iterRight p a x).symm
    _=Nat.iterate p.toFun (b+a) (Nat.iterate p.invFun a x):=(iterAdd _ _ _ _).symm
    _=Nat.iterate p.toFun (a+b) (Nat.iterate p.invFun a x):=
      congrArg (fun k=>Nat.iterate p.toFun k (Nat.iterate p.invFun a x)) (expCommPA b a)
    _=Nat.iterate p.toFun (a+b) (Nat.iterate p.invFun b y):=congrArg (Nat.iterate p.toFun (a+b)) e
    _=Nat.iterate p.toFun a (Nat.iterate p.toFun b (Nat.iterate p.invFun b y)):=iterAdd _ _ _ _
    _=Nat.iterate p.toFun a y:=congrArg (Nat.iterate p.toFun a) (iterRight p b y)

theorem invInvCF (p:Equiv.Perm A):invCF (invCF p)=p := by cases p;rfl

theorem invSameCF (p:Equiv.Perm A){x y:A}:sameCF (invCF p) x y↔sameCF p x y := by
  constructor
  · intro h;exact fromBalanced p (balancedInvCF p (toBalanced _ h))
  · intro h
    have e:balancedCF (invCF (invCF p)) x y:=(invInvCF p).symm ▸ toBalanced p h
    exact fromBalanced (invCF p) (balancedInvCF (invCF p) e)

theorem oneStepCF (p:Equiv.Perm A)(x:A):sameCF p x (p.toFun x):=⟨Int.ofNat 1,rfl⟩
theorem invStepCF (p:Equiv.Perm A)(x:A):sameCF p x (p.invFun x):=⟨Int.negSucc 0,rfl⟩

-- Finite orbit witness transport works even when ambient set is infinite:
-- only the finite integer witness is iterated. Nothing asserts a global finite orbit.
theorem changeLeftCF (p:Equiv.Perm A){x y z:A}(h:sameCF p x y):
    sameCF p y z↔sameCF p x z :=
  ⟨transCF p h,transCF p (symmCF p h)⟩
theorem changeRightCF (p:Equiv.Perm A){x y z:A}(h:sameCF p y z):
    sameCF p x z↔sameCF p x y :=
  ⟨fun e=>transCF p e (symmCF p h),fun e=>transCF p e h⟩

theorem iterRelCF (p:Equiv.Perm A)(q:A→A)(h:∀ x,sameCF p x (q x))(n:Nat)(x:A):
    sameCF p x (Nat.iterate q n x) := by
  induction n generalizing x with
  | zero=>exact reflCF p x
  | succ n ih=>exact transCF p (h x) (ih (q x))

theorem liftRelCF (p q:Equiv.Perm A)(h:∀ x,sameCF p x (q.toFun x)){x y:A}
    (e:sameCF q x y):sameCF p x y := by
  obtain ⟨k,e⟩:=e
  cases k with
  | ofNat n=>exact e ▸ iterRelCF p q.toFun h n x
  | negSucc n=>
    have hi:∀ x,sameCF p x (q.invFun x):=fun x=>symmCF p (Eq.mp (congrArg (sameCF p (q.invFun x)) (q.right_inv x)) (h (q.invFun x)))
    exact e ▸ iterRelCF p q.invFun hi (n+1) x

theorem iterFixedCF (f:A→A){x:A}(h:f x=x)(n:Nat):Nat.iterate f n x=x := by
  induction n with
  | zero=>rfl
  | succ n ih=>change Nat.iterate f n (f x)=x;rw [h];exact ih

theorem fixedInvCF (p:Equiv.Perm A){x:A}(h:p.toFun x=x):p.invFun x=x :=
  (congrArg p.invFun h).symm.trans (p.left_inv x)

theorem fixedOrbitCF (p:Equiv.Perm A){x y:A}(h:sameCF p x y)(hx:p.toFun x=x):x=y := by
  obtain ⟨k,e⟩:=h
  cases k with
  | ofNat n=>exact (iterFixedCF p.toFun hx n).symm.trans e
  | negSucc n=>exact (iterFixedCF p.invFun (fixedInvCF p hx) (n+1)).symm.trans e

theorem changeFixedCF (p:Equiv.Perm A){x y:A}(h:sameCF p x y):
    (p.toFun x=x↔p.toFun y=y) :=
  ⟨fun hx=>fixedOrbitCF p h hx ▸ hx,fun hy=>fixedOrbitCF p (symmCF p h) hy ▸ hy⟩

def isCycleCF (p:Equiv.Perm A):Prop:=
  ∃ x:A,p.toFun x≠x∧∀ ⦃y:A⦄,p.toFun y≠y→sameCF p x y

end Peanlib.SameCycleCore
