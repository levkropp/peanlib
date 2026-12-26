namespace Peanlib.ScopeListSum
universe u
theorem basicFilterMemForwardCF {α:Type u} (p:α→Bool) (a:α) (l:List α) : a∈l.filter p → a∈l := by
  induction l with
  | nil=>intro h;nomatch h
  | cons b l ih=>
    intro h
    change a∈(match p b with | true=>b::l.filter p | false=>l.filter p) at h
    cases e:p b <;> rw [e] at h
    case false=>exact List.Mem.tail b (ih h)
    case true=>
      change a∈b::l.filter p at h
      cases h with
      | head=>exact List.Mem.head _
      | tail _ h=>exact List.Mem.tail b (ih h)
theorem basicAttachMapValPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) : l.attach.map Subtype.val=l := by
  apply basicExtGetPA shift zero _ _ ((basicMapLengthCF Subtype.val l.attach).trans (basicAttachLenCF l))
  intro i hi hj
  have h:i<l.attach.length:=basicMapLengthCF Subtype.val l.attach ▸ hi
  exact (basicMapReadPA unshift Subtype.val l.attach i h hi).symm.trans (basicAttachReadPA unshift l ⟨i,h⟩)
def basicAttachLift {α:Type u} (l:List α) (q:α→Bool) : {a // a∈l.filter q}→{a // a∈l} :=
 fun x=>⟨x.val,basicFilterMemForwardCF q x.val l x.property⟩
theorem basicFilterAttachPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (l:List α) (p:{a // a∈l}→Bool) (q:α→Bool) (h:∀ a,p a=q a.val) :
    l.attach.filter p = (l.filter q).attach.map (basicAttachLift l q) := by
  apply basicMapInjPA shift unshift zero Subtype.val (fun _ _ e=>Subtype.ext e)
  calc
    (l.attach.filter p).map Subtype.val = (l.attach.map Subtype.val).filter q := basicMapFilterOnPA shift unshift zero Subtype.val p q l.attach (fun a _=>h a)
    _ = l.filter q := congrArg (List.filter q) (basicAttachMapValPA shift unshift zero l)
    _ = (l.filter q).attach.map Subtype.val := (basicAttachMapValPA shift unshift zero (l.filter q)).symm
    _ = ((l.filter q).attach.map (basicAttachLift l q)).map Subtype.val := basicMapComposePA shift unshift zero Subtype.val (basicAttachLift l q) _
def basicMemDecCF {α:Type u} [BEq α] [LawfulBEq α] (x:α) (l:List α) : Decidable (x∈l) :=
  decidable_of_iff (List.elem x l=true) (basicElemIffCF x l)
def basicAttachPredCF {α:Type u} [DecidableEq α] (l:List α) (p:{a // a∈l}→Bool) (x:α) : Bool :=
  @decide (∃ h:x∈l,p ⟨x,h⟩=true) (@exists_prop_decidable _ _ (basicMemDecCF x l) (fun _=>instDecidableEqBool _ _))
theorem basicAttachPredEqCF {α:Type u} [DecidableEq α] (l:List α) (p:{a // a∈l}→Bool) (a:{a // a∈l}) : p a=basicAttachPredCF l p a.val := by
  unfold basicAttachPredCF
  cases e:p a with
  | false=>
    symm;apply decide_eq_false
    intro h;obtain ⟨hw,he⟩:=h
    exact Bool.noConfusion (e.symm.trans he)
  | true=>
    symm;apply decide_eq_true
    exact ⟨a.property,e⟩
end Peanlib.ScopeListSum
