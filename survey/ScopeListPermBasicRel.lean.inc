namespace Peanlib.ScopeListSum
universe u v
theorem permRelLenCF {α:Type u} {β:Type v} {R:α→β→Prop} {l:List α} {r:List β} (h:List.Forall₂ R l r) : l.length=r.length := by
  induction h with | nil=>rfl | cons _ _ ih=>exact congrArg Nat.succ ih
theorem permRelReadPA {α:Type u} {β:Type v} (unshift:VecUnshift) {R:α→β→Prop} {l:List α} {r:List β} (h:List.Forall₂ R l r) (i:Nat) (hi:i<l.length) (hj:i<r.length) : R (l.get ⟨i,hi⟩) (r.get ⟨i,hj⟩) := by
  induction h generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ hi)
  | cons hr h ih=>
    cases i with
    | zero=>exact hr
    | succ i=>exact ih i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj)))
theorem permRelBuildPA {α:Type u} {β:Type v} (shift:VecShift) (zero:VecZero) (R:α→β→Prop) (l:List α) (r:List β) (e:l.length=r.length)
    (h:∀ (i:Nat) (hi:i<l.length) (hj:i<r.length),R (l.get ⟨i,hi⟩) (r.get ⟨i,hj⟩)) : List.Forall₂ R l r := by
  induction l generalizing r with
  | nil=>cases r with | nil=>exact List.Forall₂.nil | cons b r=>nomatch e
  | cons a l ih=>
    cases r with
    | nil=>nomatch e
    | cons b r=>
      apply List.Forall₂.cons
      · exact h 0 ((nLtIff _ _).mp (zero _)) ((nLtIff _ _).mp (zero _))
      · apply ih r (Nat.succ.inj e)
        intro i hi hj
        exact h (i+1) ((nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hi))) ((nLtIff _ _).mp (shift _ _ ((nLtIff _ _).mpr hj)))
theorem permRelConsPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {R:α→β→Prop} {a:α} {b:β} {l:List α} {r:List β}
    (h:R a b) (ht:List.Forall₂ R l r) : List.Forall₂ R (a::l) (b::r) := by
  apply permRelBuildPA shift zero R (a::l) (b::r) (congrArg Nat.succ (permRelLenCF ht))
  intro i hi hj
  cases i with
  | zero=>exact h
  | succ i=>exact permRelReadPA unshift ht i ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hi))) ((nLtIff _ _).mp (unshift _ _ ((nLtIff _ _).mpr hj)))
theorem permRelTransportPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {R:α→β→Prop} {l u:List α} {v:List β}
    (p:l.Perm u) (h:List.Forall₂ R u v) : ∃ w:List β,List.Forall₂ R l w ∧ w.Perm v := by
  induction p generalizing v with
  | nil=>cases h;exact ⟨[],List.Forall₂.nil,List.Perm.nil⟩
  | cons a p ih=>
    cases h with
    | cons hab hu=>
      obtain ⟨w,hw,hp⟩:=ih hu
      exact ⟨_,permRelConsPA shift unshift zero hab hw,hp.cons _⟩
  | swap a b l=>
    cases h with
    | cons h1 h2=>
      cases h2 with
      | cons h2 h3=>exact ⟨_,permRelConsPA shift unshift zero h2 (permRelConsPA shift unshift zero h1 h3),List.Perm.swap _ _ _⟩
  | trans p1 p2 ih1 ih2=>
    obtain ⟨r,hr,hp⟩:=ih2 h
    obtain ⟨w,hw,hp2⟩:=ih1 hr
    exact ⟨w,hw,hp2.trans hp⟩
theorem permRelUniquePA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α→β→Prop)
    (ur:∀ a b c,R a b→R a c→b=c) {l:List α} {r t:List β} (hr:List.Forall₂ R l r) (ht:List.Forall₂ R l t) : r=t := by
  apply basicExtGetPA shift zero r t ((permRelLenCF hr).symm.trans (permRelLenCF ht))
  intro i hi hj
  have hl:i<l.length:=(permRelLenCF hr).symm ▸ hi
  exact ur _ _ _ (permRelReadPA unshift hr i hl hi) (permRelReadPA unshift ht i hl hj)
theorem permRelImpPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (R:α→β→Prop)
    (ur:∀ a b c,R a b→R a c→b=c) {l t:List α} {r s:List β} (hr:List.Forall₂ R l r) (hs:List.Forall₂ R t s) (p:l.Perm t) : r.Perm s := by
  obtain ⟨w,hw,hp⟩:=permRelTransportPA shift unshift zero p hs
  exact (permRelUniquePA shift unshift zero R ur hr hw).symm ▸ hp
theorem permRelFlipPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {R:α→β→Prop} {l:List α} {r:List β} (h:List.Forall₂ R l r) : List.Forall₂ (fun b a=>R a b) r l := by
  apply permRelBuildPA shift zero _ _ _ (permRelLenCF h).symm
  intro i hi hj
  exact permRelReadPA unshift h i hj hi
theorem permRelMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (l:List α) :
    List.Forall₂ (fun a b=>f a=b) l (l.map f) := by
  apply permRelBuildPA shift zero _ _ _ (basicMapLengthCF f l).symm
  intro i hi hj
  exact basicMapReadPA unshift f l i hi hj
theorem permMapIffPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l r:List α) (f:α→β) (hf:Function.Injective f) :
    (l.map f).Perm (r.map f) ↔ l.Perm r := by
  constructor
  · intro p
    exact permRelImpPA shift unshift zero (fun b a=>f a=b) (fun _ a b ha hb=>hf (ha.trans hb.symm))
      (permRelFlipPA shift unshift zero (permRelMapPA shift unshift zero f l))
      (permRelFlipPA shift unshift zero (permRelMapPA shift unshift zero f r)) p
  · intro p
    exact permRelImpPA shift unshift zero (fun a b=>f a=b) (fun _ a b ha hb=>ha.symm.trans hb)
      (permRelMapPA shift unshift zero f l)
      (permRelMapPA shift unshift zero f r) p
end Peanlib.ScopeListSum
