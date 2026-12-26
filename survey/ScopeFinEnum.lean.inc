namespace Peanlib.FinEnumExact
open FinEnum Peanlib.FinTable
universe u v
theorem finInjEqPA (c:FiniteCert) {m n:Nat} (f:Fin m→Fin n) (g:Fin n→Fin m)
    (hf:Function.Injective f) (hg:Function.Injective g) : m=n :=
  Nat.le_antisymm (leOfInjective c f hf) (leOfInjective c g hg)
theorem finEquivEqPA (c:FiniteCert) {m n:Nat} (e:Fin m≃Fin n) : m=n :=
  finInjEqPA c e.toFun e.invFun (fun {i j} h=>(e.left_inv i).symm.trans ((congrArg e.invFun h).trans (e.left_inv j))) (fun {i j} h=>(e.right_inv i).symm.trans ((congrArg e.toFun h).trans (e.right_inv j)))
theorem cardUniquePA (c:FiniteCert) {α:Type u} (e1 e2:FinEnum α) : e1.card=e2.card :=
  finInjEqPA c (fun i=>e2.equiv.toFun (e1.equiv.invFun i)) (fun i=>e1.equiv.toFun (e2.equiv.invFun i))
    (fun {i j} h=>by
      have eq: e2.equiv.invFun (e2.equiv.toFun (e1.equiv.invFun i))=e2.equiv.invFun (e2.equiv.toFun (e1.equiv.invFun j)):=congrArg e2.equiv.invFun h
      rw [e2.equiv.left_inv,e2.equiv.left_inv] at eq
      exact (e1.equiv.right_inv i).symm.trans ((congrArg e1.equiv.toFun eq).trans (e1.equiv.right_inv j)))
    (fun {i j} h=>by
      have eq: e1.equiv.invFun (e1.equiv.toFun (e2.equiv.invFun i))=e1.equiv.invFun (e1.equiv.toFun (e2.equiv.invFun j)):=congrArg e1.equiv.invFun h
      rw [e1.equiv.left_inv,e1.equiv.left_inv] at eq
      exact (e2.equiv.right_inv i).symm.trans ((congrArg e2.equiv.toFun eq).trans (e2.equiv.right_inv j)))
theorem cardFinPA (c:FiniteCert) (n:Nat) (e:FinEnum (Fin n)) : e.card=n :=
  finEquivEqPA c e.equiv.symm
theorem cardULiftPA (c:FiniteCert) {α:Type u} [e1:FinEnum (ULift.{v} α)] [e2:FinEnum α] : e1.card=e2.card := by
  let f:Fin e1.card→Fin e2.card := fun i=>e2.equiv.toFun (e1.equiv.invFun i).down
  let g:Fin e2.card→Fin e1.card := fun i=>e1.equiv.toFun (ULift.up (e2.equiv.invFun i))
  have hf:Function.Injective f:=by
    intro i j h
    have eq:=congrArg e2.equiv.invFun h
    change e2.equiv.invFun (e2.equiv.toFun (e1.equiv.invFun i).down)=e2.equiv.invFun (e2.equiv.toFun (e1.equiv.invFun j).down) at eq
    rw [e2.equiv.left_inv,e2.equiv.left_inv] at eq
    have e:=congrArg (fun x:α=>e1.equiv.toFun (ULift.up x)) eq
    exact (e1.equiv.right_inv i).symm.trans (e.trans (e1.equiv.right_inv j))
  have hg:Function.Injective g:=by
    intro i j h
    have eq:=congrArg e1.equiv.invFun h
    change e1.equiv.invFun (e1.equiv.toFun (ULift.up (e2.equiv.invFun i)))=e1.equiv.invFun (e1.equiv.toFun (ULift.up (e2.equiv.invFun j))) at eq
    rw [e1.equiv.left_inv,e1.equiv.left_inv] at eq
    have e:=congrArg (fun x:ULift.{v} α=>e2.equiv.toFun x.down) eq
    exact (e2.equiv.right_inv i).symm.trans (e.trans (e2.equiv.right_inv j))
  exact finInjEqPA c f g hf hg
theorem cardZeroIffPA (c:FiniteCert) {α:Type u} [e:FinEnum α] : e.card=0↔IsEmpty α := by
  refine ⟨?_,?_⟩
  · intro h
    exact ⟨fun x=>Nat.not_lt_zero _ (Eq.mp (congrArg (fun k=>(e.equiv.toFun x).val<k) h) (e.equiv.toFun x).isLt)⟩
  · intro h
    let f:Fin e.card→Fin 0:=fun i=>False.elim (h.false (e.equiv.invFun i))
    exact Nat.eq_zero_of_le_zero (leOfInjective c f (fun {i}=>False.elim (h.false (e.equiv.invFun i))))
theorem cardPosIffPA (c:FiniteCert) {α:Type u} [e:FinEnum α] : 0<e.card↔Nonempty α := by
  refine ⟨fun h=>⟨e.equiv.invFun ⟨0,h⟩⟩,?_⟩
  intro h
  obtain ⟨x⟩:=h
  let f:Fin 1→Fin e.card:=fun _=>e.equiv.toFun x
  have hf:Function.Injective f:=by
    intro i j _
    exact Fin.ext ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).trans (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)).symm)
  exact leOfInjective c f hf
theorem cardOnePA (c:FiniteCert) (α:Type u) [e:FinEnum α] [uq:Unique α] : e.card=1 := by
  let f:Fin e.card→Fin 1:=fun _=>⟨0,Nat.one_pos⟩
  have hf:Function.Injective f:=by
    intro i j _
    have h: e.equiv.invFun i=e.equiv.invFun j := (uq.uniq _).trans (uq.uniq _).symm
    exact (e.equiv.right_inv i).symm.trans ((congrArg e.equiv.toFun h).trans (e.equiv.right_inv j))
  exact Nat.le_antisymm (leOfInjective c f hf) ((cardPosIffPA c).mpr ⟨uq.default⟩)
end Peanlib.FinEnumExact
