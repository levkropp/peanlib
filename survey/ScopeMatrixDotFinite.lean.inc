namespace Peanlib.MatrixDotFinite
open Peanlib.ScopeListSum Peanlib.FinTupleCons
universe u v
abbrev Cert := type_of% Replay.exportedNegative
theorem shiftC (c:Cert) : VecShift := by
  intro n i h bad;apply c
  intro _ r;apply r;intro _ r;apply r;intro law _;exact law n i h bad
theorem unshiftC (c:Cert) : VecUnshift := by
  intro n i h bad;apply c
  intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro law _;exact law n i h bad
theorem zeroC (c:Cert) : VecZero := by
  intro n bad;apply c
  intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro _ r;apply r;intro law _;exact law n bad
def vHead {α:Type u} {n:Nat} (f:Fin (n+1)→α) : α := f (zeroAt n)
def vTail {α:Type u} {n:Nat} (f:Fin (n+1)→α) : Fin n→α := fun i=>f i.succ
def vCons {α:Type u} {n:Nat} (x:α) (v:Fin n→α) : Fin (n+1)→α := consCF (α:=fun _=>α) x v
theorem vConsZeroPA (c:Cert) {α:Type u} {n:Nat} (x:α) (v:Fin n→α) : vCons x v (zeroAt n)=x := by
  let j:Fin (n+1):=⟨0,(nLtIff _ _).mp (zeroC c n)⟩
  change vCons x v j=x
  rfl
theorem vConsSuccPA (c:Cert) {α:Type u} {n:Nat} (x:α) (v:Fin n→α) (i:Fin n) : vCons x v i.succ=v i := by
  let j:Fin (n+1):=⟨i.val+1,(nLtIff _ _).mp (shiftC c n i.val ((nLtIff _ _).mpr i.isLt))⟩
  change vCons x v j=v i
  rfl
theorem rowConsReadPA (c:Cert) {α:Type u} {n:Nat} {ι:Type v} (v:ι→α) (B:Fin n→ι→α) (i:Fin (n+1)) (j:ι) :
    vCons v B i j=vCons (v j) (fun i=>B i j) i := by
  cases i with
  | mk i hi=>
    cases i with
    | zero=>exact (congrArg (fun f=>f j) (vConsZeroPA c v B)).trans (vConsZeroPA c (v j) (fun i=>B i j)).symm
    | succ i=>
      let k:Fin n:=⟨i,(nLtIff _ _).mp (unshiftC c n i ((nLtIff _ _).mpr hi))⟩
      exact (congrArg (fun f=>f j) (vConsSuccPA c v B k)).trans (vConsSuccPA c (v j) (fun i=>B i j) k).symm
def dotCF {α:Type u} [AddCommMonoid α] [Mul α] {n:Nat} (v w:Fin n→α) : α :=
  ((List.finRange n).map (fun i=>v i*w i)).foldr (·+·) 0
theorem dotViaOfFnPA (c:Cert) {α:Type u} [AddCommMonoid α] [Mul α] {n:Nat} (v w:Fin n→α) :
    dotCF v w=(List.ofFn (fun i=>v i*w i)).foldr (·+·) 0 :=
  congrArg (fun l:List α=>l.foldr (·+·) 0) (finRangeOfFnMapPA (shiftC c) (unshiftC c) (zeroC c) n (fun i=>v i*w i)).symm
theorem dotSuccPA (c:Cert) {α:Type u} [AddCommMonoid α] [Mul α] {n:Nat} (v w:Fin (n+1)→α) :
    dotCF v w=vHead v*vHead w+dotCF (vTail v) (vTail w) := by
  calc
    _=(List.ofFn (fun i=>v i*w i)).foldr (·+·) 0:=dotViaOfFnPA c v w
    _=vHead v*vHead w+(List.ofFn (fun i:Fin n=>v i.succ*w i.succ)).foldr (·+·) 0:=
      congrArg (fun l:List α=>l.foldr (·+·) 0) (ofFnSuccCF (fun i=>v i*w i))
    _=_:=congrArg (fun z=>vHead v*vHead w+z) (dotViaOfFnPA c (vTail v) (vTail w)).symm
theorem dotCongrPA (c:Cert) {α:Type u} [AddCommMonoid α] [Mul α] {n:Nat} (v v' w w':Fin n→α)
    (hv:∀ i,v i=v' i) (hw:∀ i,w i=w' i) : dotCF v w=dotCF v' w' :=
  (dotViaOfFnPA c v w).trans ((congrArg (fun l:List α=>l.foldr (·+·) 0)
    (ofFnPointwisePA (shiftC c) (unshiftC c) (zeroC c) n (fun i=>v i*w i) (fun i=>v' i*w' i) (fun i=>congrArg₂ (·*·) (hv i) (hw i)))).trans (dotViaOfFnPA c v' w').symm)
theorem consDotLeftPA (c:Cert) {α:Type u} [AddCommMonoid α] [Mul α] {n:Nat} (x:α) (v:Fin n→α) (w:Fin (n+1)→α) :
    dotCF (vCons x v) w=x*vHead w+dotCF v (vTail w) :=
  (dotSuccPA c (vCons x v) w).trans (congrArg₂ (·+·) (congrArg (·*vHead w) (vConsZeroPA c x v))
    (dotCongrPA c (vTail (vCons x v)) v (vTail w) (vTail w) (vConsSuccPA c x v) (fun _=>rfl)))
theorem consDotRightPA (c:Cert) {α:Type u} [AddCommMonoid α] [Mul α] {n:Nat} (v:Fin (n+1)→α) (x:α) (w:Fin n→α) :
    dotCF v (vCons x w)=vHead v*x+dotCF (vTail v) w :=
  (dotSuccPA c v (vCons x w)).trans (congrArg₂ (·+·) (congrArg (vHead v*·) (vConsZeroPA c x w))
    (dotCongrPA c (vTail v) (vTail v) (vTail (vCons x w)) w (fun _=>rfl) (vConsSuccPA c x w)))
theorem consDotBothPA (c:Cert) {α:Type u} [AddCommMonoid α] [Mul α] {n:Nat} (x:α) (v:Fin n→α) (y:α) (w:Fin n→α) :
    dotCF (vCons x v) (vCons y w)=x*y+dotCF v w :=
  (consDotLeftPA c x v (vCons y w)).trans (congrArg₂ (·+·) (congrArg (x*·) (vConsZeroPA c y w))
    (dotCongrPA c v v (vTail (vCons y w)) w (fun _=>rfl) (vConsSuccPA c y w)))
theorem dotOnePA (c:Cert) {α:Type u} [AddCommMonoid α] [Mul α] (v w:Fin 1→α) : dotCF v w=v (zeroAt 0)*w (zeroAt 0) :=
  (dotSuccPA c v w).trans (add_zero _)
theorem dotTwoPA (c:Cert) {α:Type u} [AddCommMonoid α] [Mul α] (v w:Fin 2→α) :
    dotCF v w=v (zeroAt 1)*w (zeroAt 1)+v (zeroAt 0).succ*w (zeroAt 0).succ :=
  (dotSuccPA c v w).trans (congrArg (fun z=>vHead v*vHead w+z) (dotOnePA c (vTail v) (vTail w)))
theorem dotThreePA (c:Cert) {α:Type u} [AddCommMonoid α] [Mul α] (v w:Fin 3→α) :
    dotCF v w=v (zeroAt 2)*w (zeroAt 2)+v (zeroAt 1).succ*w (zeroAt 1).succ+v (zeroAt 0).succ.succ*w (zeroAt 0).succ.succ :=
  (dotSuccPA c v w).trans ((congrArg (fun z=>vHead v*vHead w+z) (dotTwoPA c (vTail v) (vTail w))).trans (add_assoc _ _ _).symm)
def vEmpty {α:Type u} : Fin 0→α := fun i=>False.elim (Nat.not_lt_zero _ i.isLt)
def vTwo {α:Type u} (a b:α) : Fin 2→α := vCons a (vCons b vEmpty)
def vThree {α:Type u} (a b d:α) : Fin 3→α := vCons a (vCons b (vCons d vEmpty))
theorem dotTwoLiteralPA (c:Cert) {α:Type u} [AddCommMonoid α] [Mul α] (a b d e:α) :
    dotCF (vTwo a b) (vTwo d e)=a*d+b*e:=dotTwoPA c _ _
theorem dotThreeLiteralPA (c:Cert) {α:Type u} [AddCommMonoid α] [Mul α] (a b d e f g:α) :
    dotCF (vThree a b d) (vThree e f g)=a*e+b*f+d*g:=dotThreePA c _ _
theorem finTwoCasesPA (c:Cert) (i:Fin 2) : i=zeroAt 1∨i=(zeroAt 0).succ := by
  cases i with
  | mk i h=>
    cases i with
    | zero=>exact Or.inl rfl
    | succ i=>
      cases i with
      | zero=>exact Or.inr rfl
      | succ i=>
        have h1:NLt (i+1) 1:=unshiftC c 1 (i+1) ((nLtIff _ _).mpr h)
        have h2:NLt i 0:=unshiftC c 0 i h1
        exact False.elim (Nat.not_lt_zero i ((nLtIff _ _).mp h2))
theorem pairInjPA (c:Cert) {α:Type u} (x y:α) : Function.Injective (vTwo x y)↔x≠y := by
  constructor
  · intro h e
    have he:zeroAt 1=(zeroAt 0).succ:=h (show vTwo x y (zeroAt 1)=vTwo x y (zeroAt 0).succ from e)
    exact Nat.noConfusion (congrArg Fin.val he)
  · intro h i j e
    cases finTwoCasesPA c i with
    | inl hi=>
      cases finTwoCasesPA c j with
      | inl hj=>exact hi.trans hj.symm
      | inr hj=>cases hi;cases hj;exact False.elim (h e)
    | inr hi=>
      cases finTwoCasesPA c j with
      | inl hj=>cases hi;cases hj;exact False.elim (h e.symm)
      | inr hj=>exact hi.trans hj.symm
end Peanlib.MatrixDotFinite
