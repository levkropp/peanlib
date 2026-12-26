namespace Peanlib.ScopeListSum
universe u
theorem sortOfFnLengthPA {α:Type u} (len:VecLenUnique) (n:Nat) (f:Fin n→α) : (List.ofFn f).length=n :=
  (congrArg List.length (vecOfFnList n f)).symm.trans (vecLenValue len (vecOfFn f))
theorem sortOfFnGetPA {α:Type u} (unshift:VecUnshift) (n:Nat) (f:Fin n→α) (i:Nat) (h1:i<(List.ofFn f).length) (h2:i<n) :
    (List.ofFn f).get ⟨i,h1⟩=f ⟨i,h2⟩ :=
  Option.some.inj ((rotGetSome _ i h1).symm.trans (vecListOfFnGet unshift n f i h2))
theorem sortOfFnIndexPA {α:Type u} (len:VecLenUnique) (unshift:VecUnshift) (n:Nat) (f:Fin n→α) (q:Nat→Nat→Prop) (r:α→α→Prop) :
    (∀ i j:Fin (List.ofFn f).length,q i.val j.val→r ((List.ofFn f).get i) ((List.ofFn f).get j))↔
      (∀ i j:Fin n,q i.val j.val→r (f i) (f j)) := by
  have hlen:=sortOfFnLengthPA len n f
  constructor
  · intro h i j hij
    have hi:i.val<(List.ofFn f).length:=Eq.mp (congrArg (fun z=>i.val<z) hlen.symm) i.isLt
    have hj:j.val<(List.ofFn f).length:=Eq.mp (congrArg (fun z=>j.val<z) hlen.symm) j.isLt
    have h':=h ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij
    have ei:=sortOfFnGetPA unshift n f i.val hi i.isLt
    have ej:=sortOfFnGetPA unshift n f j.val hj j.isLt
    exact ei ▸ ej ▸ h'
  · intro h i j hij
    have hi:i.val<n:=Eq.mp (congrArg (fun z=>i.val<z) hlen) i.isLt
    have hj:j.val<n:=Eq.mp (congrArg (fun z=>j.val<z) hlen) j.isLt
    have h':=h ⟨i.val,hi⟩ ⟨j.val,hj⟩ hij
    have ei:=sortOfFnGetPA unshift n f i.val i.isLt hi
    have ej:=sortOfFnGetPA unshift n f j.val j.isLt hj
    exact ei.symm ▸ ej.symm ▸ h'
end Peanlib.ScopeListSum
