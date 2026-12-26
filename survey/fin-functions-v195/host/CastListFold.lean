import RingRangeFold
open Peanlib.FinBigOps Peanlib.MatrixReflectionFinite Peanlib.MatrixDotFinite Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.RingRangeFold
namespace Peanlib.CastListFold
universe u v
set_option maxHeartbeats 0

theorem foldSnoc {A:Type u}(op:A→A→A)(e:A)(lh:∀ x,op e x=x)(rh:∀ x,op x e=x)(assoc:∀ x y z,op (op x y) z=op x (op y z))(l:List A)(x:A) : (l++[x]).foldr op e=op (l.foldr op e) x := by
  induction l with
  | nil=>exact (rh x).trans (lh x).symm
  | cons a l ih=>exact (congrArg (op a) ih).trans (assoc a _ x).symm

theorem finiteCastFold {A:Type u}{B:Type v}(op:A→A→A)(opB:B→B→B)(e:A)(eB:B)(g:A→B)
    (lh:∀ x,op e x=x)(rh:∀ x,op x e=x)(assoc:∀ x y z,op (op x y) z=op x (op y z))
    (lhB:∀ x,opB eB x=x)(rhB:∀ x,opB x eB=x)(assocB:∀ x y z,opB (opB x y) z=opB x (opB y z))
    (ge:g e=eB)(gh:∀ x y,g (op x y)=opB (g x) (g y))(n:Nat)(f:Fin n→A) : g ((List.ofFn f).foldr op e)=(List.ofFn (fun i=>g (f i))).foldr opB eB := by
  induction n with
  | zero=>exact ge
  | succ n ih=>
    rw [ofFnSnocPA C n f,ofFnSnocPA C n (fun i=>g (f i)),foldSnoc op e lh rh assoc,foldSnoc opB eB lhB rhB assocB,gh,ih (fun i:Fin n=>f i.castSucc)]

theorem listCastFold {A:Type u}{B:Type v}(op:A→A→A)(opB:B→B→B)(e:A)(eB:B)(g:A→B)
    (lh:∀ x,op e x=x)(rh:∀ x,op x e=x)(assoc:∀ x y z,op (op x y) z=op x (op y z))
    (lhB:∀ x,opB eB x=x)(rhB:∀ x,opB x eB=x)(assocB:∀ x y z,opB (opB x y) z=opB x (opB y z))
    (ge:g e=eB)(gh:∀ x y,g (op x y)=opB (g x) (g y))(l:List A) : g (l.foldr op e)=(l.map g).foldr opB eB := by
  have r := ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l
  have m := ofFnMapPA (shiftC C) (unshiftC C) (zeroC C) l.length l.get g
  calc
    _=g ((List.ofFn l.get).foldr op e) := congrArg (fun s=>g (s.foldr op e)) r.symm
    _=_ := finiteCastFold op opB e eB g lh rh assoc lhB rhB assocB ge gh l.length l.get
    _=((List.ofFn l.get).map g).foldr opB eB := congrArg (fun s=>s.foldr opB eB) m
    _=_ := congrArg (fun s=>(s.map g).foldr opB eB) r

theorem natCastAddCF {R:Type u}[AddMonoidWithOne R](a b:Nat) : ((a+b:Nat):R)=(a:R)+(b:R) := by
  induction b with
  | zero=>exact (add_zero (a:R)).symm.trans (congrArg ((a:R)+·) Nat.cast_zero.symm)
  | succ b ih=>exact (AddMonoidWithOne.natCast_succ (a+b)).trans ((congrArg (·+1) ih).trans ((add_assoc _ _ _).trans (congrArg ((a:R)+·) (AddMonoidWithOne.natCast_succ b).symm)))

theorem exact_cast_list_sum {R:Type u}[AddMonoidWithOne R](s:List Nat): ((s.foldr Nat.add 0:Nat):R)=(s.map (fun n:Nat=>(n:R))).foldr (·+·) 0 :=
  listCastFold Nat.add (·+·) 0 0 (fun n:Nat=>(n:R)) Nat.zero_add Nat.add_zero Nat.add_assoc zero_add add_zero add_assoc Nat.cast_zero natCastAddCF s

theorem exact_cast_list_prod {R:Type u}[Semiring R](s:List Nat): ((s.foldr Nat.mul 1:Nat):R)=(s.map (fun n:Nat=>(n:R))).foldr (·*·) 1 :=
  listCastFold Nat.mul (·*·) 1 1 (fun n:Nat=>(n:R)) Nat.one_mul Nat.mul_one natMulAssocCF one_mul mul_one mul_assoc Nat.cast_one castMulCF s
end Peanlib.CastListFold
#print axioms Peanlib.CastListFold.exact_cast_list_sum
#print axioms Peanlib.CastListFold.exact_cast_list_prod