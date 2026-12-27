import ListFormPermNative
open Peanlib.ScopeListSum Peanlib.MatrixDotFinite
namespace Peanlib.ScopeListSum
universe u
theorem ofFnInversePA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) :
    List.ofFn l.get=l := by
  apply basicExtGetPA shift zero _ _ (ofFnLenCF l.length l.get)
  intro i hi hj
  exact ofFnGetPA unshift l.length l.get i hi hj
end Peanlib.ScopeListSum
namespace Peanlib.FormPermAppendSupport
universe u
abbrev C := Replay.exportedNegative
def zeroAt (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
theorem ofFnHeadPA {A:Type u}(n:Nat)(f:Fin (n+1)→A):List.ofFn f=f (zeroAt n)::List.ofFn (fun i:Fin n=>f i.succ) := by
  let r:=List.ofFn (fun i:Fin n=>f i.succ)
  have hr:r.length=n:=ofFnLenCF n _
  have hl:(List.ofFn f).length=n+1:=ofFnLenCF (n+1) f
  have he:(f (zeroAt n)::r).length=n+1:=congrArg Nat.succ hr
  apply basicExtGetPA (shiftC C) (zeroC C) _ _ (hl.trans he.symm)
  intro i hi hj
  have hn:i<n+1:=hl ▸ hi
  cases i with
  | zero=>exact ofFnGetPA (unshiftC C) (n+1) f 0 hi hn
  | succ i=>
    have h0:i<n:=(nLtIff _ _).mp (unshiftC C n i ((nLtIff _ _).mpr hn))
    have h1:i<r.length:=hr.symm ▸ h0
    exact (ofFnGetPA (unshiftC C) (n+1) f (i+1) hi hn).trans (ofFnGetPA (unshiftC C) n (fun i:Fin n=>f i.succ) i h1 h0).symm

end Peanlib.FormPermAppendSupport
