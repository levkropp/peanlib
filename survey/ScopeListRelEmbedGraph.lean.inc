
namespace Peanlib.ScopeListSum
universe u
def relEmbeddingCF {α:Type u} (R:α→α→Prop) (l t:List α) : Prop :=
  ∃ f:Fin l.length→Fin t.length,(∀ i j,i.val<j.val→(f i).val<(f j).val)∧∀ i,R (l.get i) (t.get (f i))
def relEmbKeepMapPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l t:List α} (a b:α)
    (f:Fin l.length→Fin t.length) (i:Fin (a::l).length) : Fin (b::t).length :=
  match i with
  | ⟨0,_⟩=>basicZeroFinPA zero _
  | ⟨k+1,h⟩=>basicUpFinPA shift (f ⟨k,(nLtIff _ _).mp (unshift l.length k ((nLtIff _ _).mpr h))⟩)
theorem relEmbeddingSkipPA {α:Type u} (shift:VecShift) (R:α→α→Prop) (l t:List α) (b:α)
    (h:relEmbeddingCF R l t) : relEmbeddingCF R l (b::t) := by
  obtain ⟨f,hf,hr⟩:=h
  exact ⟨fun i=>basicUpFinPA shift (f i),fun i j hij=>(nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr (hf i j hij))),hr⟩
theorem relEmbeddingKeepPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α→α→Prop) (a b:α) (l t:List α) (hab:R a b)
    (h:relEmbeddingCF R l t) : relEmbeddingCF R (a::l) (b::t) := by
  obtain ⟨f,hf,hr⟩:=h
  refine ⟨relEmbKeepMapPA shift unshift zero a b f,?_,?_⟩
  · intro i j hij
    obtain ⟨i,hi⟩:=i;obtain ⟨j,hj⟩:=j
    cases i with
    | zero=>cases j with
      | zero=>exact False.elim (Nat.lt_irrefl _ hij)
      | succ j=>exact (nLtIff _ _).mp (zero _)
    | succ i=>cases j with
      | zero=>exact False.elim (Nat.not_lt_zero _ hij)
      | succ j=>
        have hi':i<l.length:=(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))
        have hj':j<l.length:=(nLtIff _ _).mp (unshift l.length j ((nLtIff _ _).mpr hj))
        have h':i<j:=(nLtIff _ _).mp (unshift j i ((nLtIff _ _).mpr hij))
        exact (nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr (hf ⟨i,hi'⟩ ⟨j,hj'⟩ h')))
  · intro i
    obtain ⟨i,hi⟩:=i
    cases i with
    | zero=>exact hab
    | succ i=>exact hr ⟨i,(nLtIff _ _).mp (unshift l.length i ((nLtIff _ _).mpr hi))⟩
theorem relSubToEmbedPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α→α→Prop)
    {l t:List α} (h:List.SublistForall₂ R l t) : relEmbeddingCF R l t := by
  induction h with
  | nil=>exact ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i⟩
  | @cons a b l t hab h ih=>exact relEmbeddingKeepPA shift unshift zero R a b l t hab ih
  | @cons_right b l t h ih=>exact relEmbeddingSkipPA shift R l t b ih
theorem relEmbedTailDecompPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α→α→Prop)
    (a b:α) (l t:List α) (h:relEmbeddingCF R (a::l) (b::t)) :
    relEmbeddingCF R (a::l) t ∨ R a b ∧ relEmbeddingCF R l t := by
  obtain ⟨f,hf,hr⟩:=h
  let i0:Fin (a::l).length:=basicZeroFinPA zero l.length
  have e0:=hr i0
  cases e:(f i0).val with
  | zero=>
    have hfe:f i0=basicZeroFinPA zero t.length:=Fin.eq_of_val_eq e
    have hab:R a b:=by rw [hfe] at e0;exact e0
    right
    refine ⟨hab,?_⟩
    have hpos:∀ i:Fin l.length,0<(f (basicUpFinPA shift i)).val:=fun i=>by
      have h':=hf i0 (basicUpFinPA shift i) ((nLtIff _ _).mp (zero i.val))
      exact e ▸ h'
    refine ⟨fun i=>basicDownFinPA unshift (f (basicUpFinPA shift i)) (hpos i),?_,?_⟩
    · intro i j hij
      exact basicDownFinOrderPA unshift _ _ (hpos i) (hpos j) (hf _ _ ((nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hij))))
    · intro i
      rw [basicDownReadPA unshift b t _ (hpos i)]
      exact hr (basicUpFinPA shift i)
  | succ k=>
    left
    have hpos:∀ i:Fin (a::l).length,0<(f i).val:=fun i=>by
      by_cases hi:i.val=0
      · have eq:i=i0:=Fin.eq_of_val_eq hi
        rw [eq,e];exact (nLtIff _ _).mp (zero k)
      · have hp:0<i.val:=Nat.pos_of_ne_zero hi
        have hh:=hf i0 i hp
        exact Nat.lt_trans (e.symm ▸ (nLtIff _ _).mp (zero k)) hh
    refine ⟨fun i=>basicDownFinPA unshift (f i) (hpos i),?_,?_⟩
    · intro i j hij;exact basicDownFinOrderPA unshift _ _ (hpos i) (hpos j) (hf i j hij)
    · intro i
      rw [basicDownReadPA unshift b t _ (hpos i)]
      exact hr i
theorem relEmbedToSubPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α→α→Prop)
    (l t:List α) (h:relEmbeddingCF R l t) : List.SublistForall₂ R l t := by
  induction t generalizing l with
  | nil=>cases l with
    | nil=>exact .nil
    | cons a l=>
      obtain ⟨f,_,_⟩:=h
      exact False.elim (Nat.not_lt_zero _ (f (basicZeroFinPA zero l.length)).isLt)
  | cons b t ih=>cases l with
    | nil=>exact .nil
    | cons a l=>
      cases relEmbedTailDecompPA shift unshift zero R a b l t h with
      | inl h=>exact .cons_right (ih _ h)
      | inr h=>exact .cons h.1 (ih _ h.2)
theorem relEmbedReflPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α→α→Prop) [Std.Refl R] :
    Std.Refl (List.SublistForall₂ R) :=
  ⟨fun l=>relEmbedToSubPA shift unshift zero R l l ⟨id,fun _i _j hij=>hij,fun i=>Std.Refl.refl (l.get i)⟩⟩
theorem relEmbedTransPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α→α→Prop) [IsTrans α R] :
    IsTrans (List α) (List.SublistForall₂ R) := by
  constructor
  intro l t s h g
  obtain ⟨f,hf,hr⟩:=relSubToEmbedPA shift unshift zero R h
  obtain ⟨p,hp,hs⟩:=relSubToEmbedPA shift unshift zero R g
  exact relEmbedToSubPA shift unshift zero R l s ⟨fun i=>p (f i),fun i j hij=>hp _ _ (hf i j hij),fun i=>IsTrans.trans _ _ _ (hr i) (hs (f i))⟩
end Peanlib.ScopeListSum
