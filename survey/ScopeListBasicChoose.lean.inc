namespace Peanlib.ScopeListSum
universe u
def basicChooseXCF {α:Type u} (p:α→Prop) [DecidablePred p] : (l:List α)→(∃ a,a∈l ∧ p a)→{a // a∈l ∧ p a}
  | [],h=>False.elim (by obtain ⟨a,hm,_⟩:=h;exact nomatch hm)
  | a::l,h=>if ha:p a then ⟨a,⟨List.Mem.head _,ha⟩⟩ else
    match basicChooseXCF p l (by
      obtain ⟨x,hx,hp⟩:=h
      cases hx with
      | head=>exact False.elim (ha hp)
      | tail _ hx=>exact ⟨x,hx,hp⟩) with
    | ⟨b,hb⟩=>⟨b,⟨List.Mem.tail _ hb.1,hb.2⟩⟩
def basicChooseCF {α:Type u} (p:α→Prop) [DecidablePred p] (l:List α) (h:∃ a,a∈l ∧ p a) : α := (basicChooseXCF p l h).val
theorem basicChooseIndexPA {α:Type u} (shift:VecShift) (zero:VecZero) (p:α→Prop) [DecidablePred p] (l:List α) (h:∃ a,a∈l ∧ p a) :
    ∃ i:Fin l.length,l.get i=basicChooseCF p l h ∧ p (l.get i) := by
  have hp:basicChooseCF p l h∈l ∧ p (basicChooseCF p l h):=(basicChooseXCF p l h).property
  obtain ⟨i,e⟩:=basicMemGetPA shift zero hp.1
  exact ⟨i,e,e.symm ▸ hp.2⟩
theorem basicChooseSpecPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (p:α→Prop) [DecidablePred p] (l:List α) (h:∃ a,a∈l ∧ p a) :
    basicChooseCF p l h∈l ∧ p (basicChooseCF p l h) := by
  obtain ⟨i,e,hp⟩:=basicChooseIndexPA shift zero p l h
  exact ⟨e ▸ basicGetMemPA unshift l i,e ▸ hp⟩
end Peanlib.ScopeListSum
