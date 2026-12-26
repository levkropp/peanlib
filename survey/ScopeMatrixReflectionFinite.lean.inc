namespace Peanlib.MatrixReflectionFinite
open Peanlib.ScopeListSum Peanlib.FinTupleCons Peanlib.MatrixDotFinite
universe u v
abbrev Cert := Peanlib.MatrixDotFinite.Cert
def finSumCF {α:Type u} [Add α] [Zero α] : ∀ {m},(Fin m→α)→α
  | 0,_=>0
  | 1,v=>v (zeroAt 0)
  | n+2,v=>finSumCF (fun i=>v i.castSucc)+v (Fin.last (n+1))
def finProdCF {α:Type u} [Mul α] [One α] : ∀ {m},(Fin m→α)→α
  | 0,_=>1
  | 1,v=>v (zeroAt 0)
  | n+2,v=>finProdCF (fun i=>v i.castSucc)*v (Fin.last (n+1))
def seqCF {α:Type u} {β:Type v} : ∀ {m},(Fin m→α→β)→(Fin m→α)→Fin m→β
  | 0,_,_=>vEmpty
  | n+1,f,v=>vCons (f (zeroAt n) (v (zeroAt n))) (seqCF (vTail f) (vTail v))
def mapCF {α:Type u} {β:Type v} (f:α→β) {m:Nat} : (Fin m→α)→Fin m→β :=
  seqCF fun _=>f
def reflectedDotCF {α:Type u} [Mul α] [Add α] [Zero α] {m:Nat} (a b:Fin m→α) : α :=
  finSumCF (seqCF (mapCF (·*·) a) b)
def finiteSumCF {α:Type u} [AddCommMonoid α] {m:Nat} (f:Fin m→α) : α :=
  ((List.finRange m).map f).foldr (·+·) 0
def finiteProdCF {α:Type u} [CommMonoid α] {m:Nat} (f:Fin m→α) : α :=
  ((List.finRange m).map f).foldr (·*·) 1
theorem ofFnSnocPA (c:Cert) {α:Type u} (n:Nat) (f:Fin (n+1)→α) :
    List.ofFn f=List.ofFn (fun i:Fin n=>f i.castSucc)++[f (Fin.last n)] := by
  let l:=List.ofFn (fun i:Fin n=>f i.castSucc)
  have hl:l.length=n:=ofFnLenCF n _
  have he:(l++[f (Fin.last n)]).length=n+1:=(rotAppendLen l _).trans (congrArg (·+1) hl)
  apply basicExtGetPA (shiftC c) (zeroC c) _ _ ((ofFnLenCF (n+1) f).trans he.symm)
  intro i hi hj
  have hib:i<n+1:=Eq.mp (congrArg (fun z=>i<z) (ofFnLenCF (n+1) f)) hi
  by_cases h:i<n
  · have h':i<l.length:=Eq.mpr (congrArg (fun z=>i<z) hl) h
    have eq:(l++[f (Fin.last n)]).get ⟨i,hj⟩=l.get ⟨i,h'⟩:=Option.some.inj ((rotGetSome _ i hj).symm.trans ((rotGetAppendLeft l _ i h').trans (rotGetSome l i h')))
    exact (ofFnGetPA (unshiftC c) (n+1) f i hi hib).trans ((ofFnGetPA (unshiftC c) n (fun i=>f i.castSucc) i h' h).symm.trans eq.symm)
  · have e:i=n:=Nat.le_antisymm (Nat.le_of_lt_succ hib) (Nat.le_of_not_gt h)
    have eat:i=l.length+0:=e.trans hl.symm
    have eo:(l++[f (Fin.last n)]).rotGetOpt i=some (f (Fin.last n)):=(congrArg (l++[f (Fin.last n)]).rotGetOpt eat).trans (rotGetAppendAt l _ 0)
    have ef:(⟨i,hib⟩:Fin (n+1))=Fin.last n:=Fin.eq_of_val_eq e
    exact (ofFnGetPA (unshiftC c) (n+1) f i hi hib).trans ((congrArg f ef).trans (Option.some.inj ((rotGetSome _ i hj).symm.trans eo)).symm)
theorem foldrSnocAddCF {α:Type u} [AddCommMonoid α] (l:List α) (x:α) :
    (l++[x]).foldr (·+·) 0=l.foldr (·+·) 0+x := by
  induction l with
  | nil=>exact (add_zero x).trans (zero_add x).symm
  | cons a l ih=>exact (congrArg (a+·) ih).trans (add_assoc _ _ _).symm
theorem foldrSnocMulCF {α:Type u} [CommMonoid α] (l:List α) (x:α) :
    (l++[x]).foldr (·*·) 1=l.foldr (·*·) 1*x := by
  induction l with
  | nil=>exact (mul_one x).trans (one_mul x).symm
  | cons a l ih=>exact (congrArg (a*·) ih).trans (mul_assoc _ _ _).symm
theorem finSumOfFnPA (c:Cert) {α:Type u} [AddCommMonoid α] (n:Nat) (f:Fin n→α) :
    finSumCF f=(List.ofFn f).foldr (·+·) 0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    cases n with
    | zero=>exact (add_zero _).symm
    | succ n=>
      exact (congrArg (·+f (Fin.last (n+1))) (ih (fun i=>f i.castSucc))).trans
        ((foldrSnocAddCF _ _).symm.trans (congrArg (fun l:List α=>l.foldr (·+·) 0) (ofFnSnocPA c (n+1) f)).symm)
theorem finProdOfFnPA (c:Cert) {α:Type u} [CommMonoid α] (n:Nat) (f:Fin n→α) :
    finProdCF f=(List.ofFn f).foldr (·*·) 1 := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    cases n with
    | zero=>exact (mul_one _).symm
    | succ n=>
      exact (congrArg (·*f (Fin.last (n+1))) (ih (fun i=>f i.castSucc))).trans
        ((foldrSnocMulCF _ _).symm.trans (congrArg (fun l:List α=>l.foldr (·*·) 1) (ofFnSnocPA c (n+1) f)).symm)
theorem finSumNativePA (c:Cert) {α:Type u} [AddCommMonoid α] (n:Nat) (f:Fin n→α) :
    finSumCF f=finiteSumCF f :=
  (finSumOfFnPA c n f).trans (congrArg (fun l:List α=>l.foldr (·+·) 0) (finRangeOfFnMapPA (shiftC c) (unshiftC c) (zeroC c) n f))
theorem finProdNativePA (c:Cert) {α:Type u} [CommMonoid α] (n:Nat) (f:Fin n→α) :
    finProdCF f=finiteProdCF f :=
  (finProdOfFnPA c n f).trans (congrArg (fun l:List α=>l.foldr (·*·) 1) (finRangeOfFnMapPA (shiftC c) (unshiftC c) (zeroC c) n f))
theorem seqReadPA (c:Cert) {α:Type u} {β:Type v} (n:Nat) (f:Fin n→α→β) (v:Fin n→α) (i:Fin n) :
    seqCF f v i=f i (v i) := by
  induction n with
  | zero=>exact False.elim (Nat.not_lt_zero _ i.isLt)
  | succ n ih=>
    cases i with
    | mk i hi=>
      cases i with
      | zero=>exact vConsZeroPA c _ _
      | succ i=>
        let j:Fin n:=⟨i,(nLtIff _ _).mp (unshiftC c n i ((nLtIff _ _).mpr hi))⟩
        exact (vConsSuccPA c _ _ j).trans (ih (vTail f) (vTail v) j)
theorem reflectedDotPA (c:Cert) {α:Type u} [Mul α] [AddCommMonoid α] (n:Nat) (a b:Fin n→α) :
    reflectedDotCF a b=dotCF a b := by
  exact (finSumOfFnPA c n _).trans ((congrArg (fun l:List α=>l.foldr (·+·) 0)
    (ofFnPointwisePA (shiftC c) (unshiftC c) (zeroC c) n _ _ (fun i=>
      (seqReadPA c n (mapCF (·*·) a) b i).trans (congrArg (fun f=>f (b i)) (seqReadPA c n (fun _=> (·*·)) a i))))).trans (dotViaOfFnPA c a b).symm)
end Peanlib.MatrixReflectionFinite
