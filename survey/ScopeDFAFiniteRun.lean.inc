namespace Peanlib.DFAFiniteRun
open Peanlib.ScopeListSum Peanlib.SeqPrefix
universe u v w z
theorem evalConcatPA (c:Cert) {α:Type u} {σ:Type v} (M:DFA α σ) (s:σ) (x:List α) (a:α) :
    M.evalFrom s (x++[a])=M.step (M.evalFrom s x) a :=
  basicFoldlConcatPA (sUnshift c) M.step s a x
theorem appendAssocCF {α:Type u} (x y z:List α) : (x++y)++z=x++(y++z) := by
  induction x with
  | nil=>rfl
  | cons a x ih=>exact congrArg (List.cons a) ih
theorem appendNilCF {α:Type u} (x:List α) : x++[]=x := by
  induction x with
  | nil=>rfl
  | cons a x ih=>exact congrArg (List.cons a) ih
theorem evalAppendPA (c:Cert) {α:Type u} {σ:Type v} (M:DFA α σ) (s:σ) (x y:List α) :
    M.evalFrom s (x++y)=M.evalFrom (M.evalFrom s x) y := by
  have h:∀ i:Nat,i≤y.length→M.evalFrom s (x++y.take i)=M.evalFrom (M.evalFrom s x) (y.take i):=by
    intro i
    induction i with
    | zero=>intro _;change M.evalFrom s (x++[])=M.evalFrom s x;rw [appendNilCF]
    | succ i ih=>
      intro hi
      have hi':i<y.length:=hi
      rw [basicTakeStepPA (sUnshift c) y i hi',←appendAssocCF,evalConcatPA c,evalConcatPA c,ih (Nat.le_of_lt hi')]
  have e:=h y.length (Nat.le_refl _)
  rw [basicTakeAllCF] at e
  exact e
theorem evalStarPA (c:Cert) {α:Type u} {σ:Type v} (M:DFA α σ) {s:σ} {x y:List α}
    (hx:M.evalFrom s x=s) (hy:∃ S:List (List α),y=S.flatten∧∀ a∈S,a=x) : M.evalFrom s y=s := by
  obtain ⟨S,e,h⟩:=hy
  subst y
  induction S with
  | nil=>rfl
  | cons a S ih=>
    change M.evalFrom s (a++S.flatten)=s
    rw [evalAppendPA c,h a (List.Mem.head _),hx]
    exact ih (fun a hA=>h a (List.Mem.tail _ hA))
theorem mapAppendCF {α:Type u} {β:Type v} (f:α→β) (x y:List α) : (x++y).map f=x.map f++y.map f := by
  induction x with
  | nil=>rfl
  | cons a x ih=>exact congrArg (List.cons (f a)) ih
theorem evalComapPA (c:Cert) {α:Type u} {σ:Type v} {β:Type w} (M:DFA α σ) (f:β→α) (s:σ) (x:List β) :
    (M.comap f).evalFrom s x=M.evalFrom s (x.map f) := by
  have h:∀ i:Nat,i≤x.length→(M.comap f).evalFrom s (x.take i)=M.evalFrom s ((x.take i).map f):=by
    intro i
    induction i with
    | zero=>intro _;rfl
    | succ i ih=>
      intro hi
      have hi':i<x.length:=hi
      rw [basicTakeStepPA (sUnshift c) x i hi',mapAppendCF,evalConcatPA c]
      change (M.comap f).step ((M.comap f).evalFrom s (x.take i)) (x.get ⟨i,hi'⟩)=M.evalFrom s ((x.take i).map f++[f (x.get ⟨i,hi'⟩)])
      rw [evalConcatPA c,ih (Nat.le_of_lt hi')];rfl
  have e:=h x.length (Nat.le_refl _)
  rw [basicTakeAllCF] at e
  exact e
def reindexCF {α:Type u} {σ:Type v} {τ:Type z} (g:σ≃τ) (M:DFA α σ) : DFA α τ :=
  ⟨fun s a=>g.toFun (M.step (g.invFun s) a),g.toFun M.start,fun s=>M.accept (g.invFun s)⟩
theorem evalReindexPA (c:Cert) {α:Type u} {σ:Type v} {τ:Type z} (M:DFA α σ) (g:σ≃τ) (s:τ) (x:List α) :
    (reindexCF g M).evalFrom s x=g.toFun (M.evalFrom (g.invFun s) x) := by
  have h:∀ i:Nat,i≤x.length→(reindexCF g M).evalFrom s (x.take i)=g.toFun (M.evalFrom (g.invFun s) (x.take i)):=by
    intro i
    induction i with
    | zero=>intro _;exact (g.right_inv s).symm
    | succ i ih=>
      intro hi
      have hi':i<x.length:=hi
      rw [basicTakeStepPA (sUnshift c) x i hi',evalConcatPA c,evalConcatPA c,ih (Nat.le_of_lt hi')]
      change g.toFun (M.step (g.invFun (g.toFun (M.evalFrom (g.invFun s) (x.take i)))) (x.get ⟨i,hi'⟩))=g.toFun (M.step (M.evalFrom (g.invFun s) (x.take i)) (x.get ⟨i,hi'⟩))
      rw [g.left_inv]
  have e:=h x.length (Nat.le_refl _)
  rw [basicTakeAllCF] at e
  exact e
theorem evalReindexStartPA (c:Cert) {α:Type u} {σ:Type v} {τ:Type z} (M:DFA α σ) (g:σ≃τ) (x:List α) :
    (reindexCF g M).eval x=g.toFun (M.eval x) := by
  change (reindexCF g M).evalFrom (g.toFun M.start) x=g.toFun (M.evalFrom M.start x)
  rw [evalReindexPA c,g.left_inv]
end Peanlib.DFAFiniteRun
