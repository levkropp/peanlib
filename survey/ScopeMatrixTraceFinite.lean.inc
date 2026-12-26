namespace Peanlib.MatrixTraceFinite
open Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.FinTupleCons
universe u
def traceCF {R:Type u} [AddCommMonoid R] {n:Nat} (A:Matrix (Fin n) (Fin n) R) : R :=
  ((List.finRange n).map (fun i=>A i i)).foldr (·+·) 0
def traceTail {R:Type u} {n:Nat} (A:Matrix (Fin (n+1)) (Fin (n+1)) R) : Matrix (Fin n) (Fin n) R :=
  fun i j=>A i.succ j.succ
theorem traceViaOfFnPA (c:Cert) {R:Type u} [AddCommMonoid R] {n:Nat} (A:Matrix (Fin n) (Fin n) R) :
    traceCF A=(List.ofFn (fun i=>A i i)).foldr (·+·) 0 :=
  congrArg (fun l:List R=>l.foldr (·+·) 0) (finRangeOfFnMapPA (shiftC c) (unshiftC c) (zeroC c) n (fun i=>A i i)).symm
theorem traceSuccPA (c:Cert) {R:Type u} [AddCommMonoid R] {n:Nat} (A:Matrix (Fin (n+1)) (Fin (n+1)) R) :
    traceCF A=A (zeroAt n) (zeroAt n)+traceCF (traceTail A) := by
  calc
    _=(List.ofFn (fun i=>A i i)).foldr (·+·) 0:=traceViaOfFnPA c A
    _=A (zeroAt n) (zeroAt n)+(List.ofFn (fun i:Fin n=>A i.succ i.succ)).foldr (·+·) 0:=
      congrArg (fun l:List R=>l.foldr (·+·) 0) (ofFnSuccCF (fun i=>A i i))
    _=_:=congrArg (fun z=>A (zeroAt n) (zeroAt n)+z) (traceViaOfFnPA c (traceTail A)).symm
theorem traceZeroPA (c:Cert) {R:Type u} [AddCommMonoid R] (A:Matrix (Fin 0) (Fin 0) R) : traceCF A=0 :=
  (traceViaOfFnPA c A).trans rfl
theorem traceOnePA (c:Cert) {R:Type u} [AddCommMonoid R] (A:Matrix (Fin 1) (Fin 1) R) :
    traceCF A=A (zeroAt 0) (zeroAt 0) := (traceSuccPA c A).trans (add_zero _)
theorem traceTwoPA (c:Cert) {R:Type u} [AddCommMonoid R] (A:Matrix (Fin 2) (Fin 2) R) :
    traceCF A=A (zeroAt 1) (zeroAt 1)+A (zeroAt 0).succ (zeroAt 0).succ :=
  (traceSuccPA c A).trans (congrArg (fun z=>A (zeroAt 1) (zeroAt 1)+z) (traceOnePA c (traceTail A)))
theorem traceThreePA (c:Cert) {R:Type u} [AddCommMonoid R] (A:Matrix (Fin 3) (Fin 3) R) :
    traceCF A=A (zeroAt 2) (zeroAt 2)+A (zeroAt 1).succ (zeroAt 1).succ+A (zeroAt 0).succ.succ (zeroAt 0).succ.succ :=
  (traceSuccPA c A).trans ((congrArg (fun z=>A (zeroAt 2) (zeroAt 2)+z) (traceTwoPA c (traceTail A))).trans (add_assoc _ _ _).symm)
def matOneCF {R:Type u} (a:R) : Matrix (Fin 1) (Fin 1) R := vCons (vCons a vEmpty) vEmpty
def matTwoCF {R:Type u} (a b c d:R) : Matrix (Fin 2) (Fin 2) R := vTwo (vTwo a b) (vTwo c d)
def matThreeCF {R:Type u} (a b c d e f g h i:R) : Matrix (Fin 3) (Fin 3) R := vThree (vThree a b c) (vThree d e f) (vThree g h i)
theorem traceOneLiteralPA (c:Cert) {R:Type u} [AddCommMonoid R] (a:R) : traceCF (matOneCF a)=a := traceOnePA c _
theorem traceTwoLiteralPA (c:Cert) {R:Type u} [AddCommMonoid R] (a b d e:R) : traceCF (matTwoCF a b d e)=a+e := traceTwoPA c _
theorem traceThreeLiteralPA (cert:Cert) {R:Type u} [AddCommMonoid R] (a b c d e f g h i:R) : traceCF (matThreeCF a b c d e f g h i)=a+e+i := traceThreePA cert _
end Peanlib.MatrixTraceFinite
