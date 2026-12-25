import NatCountExtra
import Mathlib.Data.List.Count
namespace Peanlib.ListBoolCount
set_option linter.unusedVariables false
open Peanlib.FinTableBase
open Peanlib.FinCountClean hiding Cert
def bit {α:Type u} (p:α→Bool) (a:α) : Nat := if p a=true then 1 else 0
def readBool {α:Type u} (p:α→Bool) : List α→Nat→Nat
  | [],_=>0
  | a::_,0=>bit p a
  | _::l,i+1=>readBool p l i
theorem readOrigin {α:Type u} (p:α→Bool) (l:List α) (i:Nat) (hi:i<l.length) :
    ∃ a∈l,readBool p l i=bit p a := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih =>
    cases i with
    | zero => exact ⟨a,.head _,rfl⟩
    | succ i =>
      obtain ⟨b,hb,e⟩ := ih i (Nat.lt_of_succ_lt_succ hi)
      exact ⟨b,.tail a hb,e⟩
theorem originRead {α:Type u} (p:α→Bool) (l:List α) (a:α) (ha:a∈l) :
    ∃ i, i<l.length ∧ readBool p l i=bit p a := by
  induction ha with
  | head l => exact ⟨0,Nat.succ_pos _,rfl⟩
  | tail b h ih =>
    obtain ⟨i,hi,e⟩ := ih
    exact ⟨i+1,Nat.succ_lt_succ hi,e⟩
theorem readComplement {α:Type u} (p:α→Bool) (l:List α) (i:Nat) (hi:i<l.length) :
    readBool p l i+readBool (fun a=>!p a) l i=1 := by
  induction l generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a l ih =>
    cases i with
    | zero =>
      change bit p a+bit (fun a=>!p a) a=1
      change (if p a=true then 1 else 0)+(if (!p a)=true then 1 else 0)=1
      cases h:p a <;> rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)
theorem tallyCons {α:Type u} (p:α→Bool) (a:α) (l:List α) (k:Nat) :
    tally (readBool p (a::l)) (k+1)=bit p a+tally (readBool p l) k := by
  induction k with
  | zero => exact (Nat.zero_add _).trans (Nat.add_zero _).symm
  | succ k ih =>
    exact (congrArg (fun z=>z+readBool p l k) ih).trans (Nat.add_assoc _ _ _)
theorem filterStep {α:Type u} (p:α→Bool) (a:α) (l:List α) :
    ((a::l).filter p).length=bit p a+(l.filter p).length := by
  change (match p a with | true=>a::l.filter p | false=>l.filter p).length=_
  unfold bit
  cases h:p a with
  | false => exact (Nat.zero_add _).symm
  | true => exact (Nat.one_add _).symm
theorem filterTally {α:Type u} (p:α→Bool) (l:List α) :
    (l.filter p).length=tally (readBool p l) l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (filterStep p a l).trans ((congrArg (Nat.add (bit p a)) ih).trans (tallyCons p a l l.length).symm)
theorem goCount {α:Type u} (p:α→Bool) (l:List α) (k:Nat) :
    List.countP.go p l k=(l.filter p).length+k := by
  induction l generalizing k with
  | nil => exact (Nat.zero_add k).symm
  | cons a l ih =>
    rw [filterStep]
    change (bif p a then List.countP.go p l (k+1) else List.countP.go p l k)=_
    unfold bit
    cases h:p a with
    | false =>
      change List.countP.go p l k=(0+(l.filter p).length)+k
      exact (ih k).trans (congrArg (fun z=>z+k) (Nat.zero_add _).symm)
    | true =>
      change List.countP.go p l (k+1)=(1+(l.filter p).length)+k
      exact (ih (k+1)).trans ((Nat.add_assoc _ _ _).symm.trans ((Nat.add_right_comm _ _ _).trans (congrArg (fun z=>z+k) (Nat.add_comm _ _))))
theorem countTally {α:Type u} (p:α→Bool) (l:List α) : l.countP p=tally (readBool p l) l.length :=
  (goCount p l 0).trans ((Nat.add_zero _).trans (filterTally p l))
abbrev PartitionInputs (a b e f n:Nat) := ∀ i x y,NLt i n→Cell a b i x→Cell e f i y→x+y=1
abbrev PartitionLaw := ∀ a b c d e f g h n,Steps a b c d n→Steps e f g h n→Cell c d 0 0→Cell g h 0 0→PartitionInputs a b e f n→
  ∀ k y z,NLe k n→Cell c d k y→Cell g h k z→y+z=k
abbrev Cert := NPair AppendLaw (NPair Peanlib.NatCountPA.BoundLaw (NPair Peanlib.NatCountExtra.ExtremeLaw PartitionLaw))
theorem append (cert:Cert) : AppendLaw := fun a b n y no=>cert (fun h _=>h a b n y no)
theorem boundLaw (cert:Cert) : Peanlib.NatCountPA.BoundLaw := fun a b c d n st ini bits k y hk hy no=>
  cert (fun _ q=>q (fun h _=>h a b c d n st ini bits k y hk hy no))
theorem extremeLaw (cert:Cert) : Peanlib.NatCountExtra.ExtremeLaw := fun a b c d n st ini bits bits2 k y hk hy no=>
  cert (fun _ q=>q (fun _ q=>q (fun h _=>h a b c d n st ini bits bits2 k y hk hy no)))
theorem partitionLaw (cert:Cert) : PartitionLaw :=
  fun a b c d e f g h n st1 st2 ini1 ini2 inp k y z hk hy hz=>Decidable.byContradiction fun no=>
    cert (fun _ q=>q (fun _ q=>q (fun _ law=>no (law a b c d e f g h n st1 st2 ini1 ini2 inp k y z hk hy hz))))
theorem bitsCode {α:Type u} (p:α→Bool) (l:List α) {a b:Nat} (t:Table a b l.length (readBool p l)) :
    Peanlib.NatCountPA.Bits a b l.length := by
  intro i x hi hx
  have ex := cellUnique hx (t i hi)
  obtain ⟨a',ha,e⟩ := readOrigin p l i ((nLtIff _ _).mp hi)
  apply (nLeIff _ _).mpr
  apply Eq.mpr (congrArg (fun z=>z≤1) (ex.trans e))
  unfold bit
  cases hp:p a'
  · exact Nat.zero_le _
  · exact Nat.le_refl _
theorem bits2Code {α:Type u} (p:α→Bool) (l:List α) {a b:Nat} (t:Table a b l.length (readBool p l)) :
    Peanlib.NatCountExtra.Bits₂ a b l.length := by
  intro i hi hn
  obtain ⟨a',ha,e⟩ := readOrigin p l i ((nLtIff _ _).mp hi)
  cases hp:p a'
  · exact Eq.mp (congrArg (Cell a b i) (e.trans (if_neg (fun h=>Bool.noConfusion (hp.symm.trans h))))) (t i hi)
  · exact False.elim (hn (Eq.mp (congrArg (Cell a b i) (e.trans (if_pos hp))) (t i hi)))
theorem realizeExtreme {α:Type u} (cert:Cert) (p:α→Bool) (l:List α)
    (no:∀ a b, Table a b l.length (readBool p l)→Peanlib.NatCountExtra.Extreme a b l.length (l.countP p)→False) : False := by
  apply tableExists (append cert) (readBool p l) l.length
  intro a ha
  apply ha
  intro b t
  apply tableExists (append cert) (tally (readBool p l)) (l.length+1)
  intro c hc
  apply hc
  intro d u
  have ex := extremeLaw cert a b c d l.length (stepsCode (readBool p l) t u) (u 0 ((nLtIff _ _).mpr (Nat.succ_pos _)))
    (bitsCode p l t) (bits2Code p l t) l.length (tally (readBool p l) l.length) ((nLeIff _ _).mpr (Nat.le_refl _)) (u l.length ((nLtIff _ _).mpr (Nat.lt_succ_self _)))
  exact no a b t (Eq.mpr (congrArg (Peanlib.NatCountExtra.Extreme a b l.length) (countTally p l)) ex)
theorem countBound {α:Type u} (cert:Cert) (p:α→Bool) (l:List α) : l.countP p≤l.length := by
  rw [countTally]
  apply Decidable.byContradiction
  intro no
  exact tableExists (append cert) (readBool p l) l.length fun a ha=>ha fun b t=>
    tableExists (append cert) (tally (readBool p l)) (l.length+1) fun c hc=>hc fun d u=>
    no ((nLeIff _ _).mp (boundLaw cert a b c d l.length (stepsCode (readBool p l) t u)
      (u 0 ((nLtIff _ _).mpr (Nat.succ_pos _))) (bitsCode p l t) l.length _ ((nLeIff _ _).mpr (Nat.le_refl _)) (u _ ((nLtIff _ _).mpr (Nat.lt_succ_self _)))))
theorem fullEq {α:Type u} (cert:Cert) (p:α→Bool) (l:List α) (h:∀ a∈l,p a=true) : l.countP p=l.length := by
  apply Decidable.byContradiction
  intro no
  exact realizeExtreme cert p l fun a b t ex=>ex (fun fx _=>fx (fun _ law=>no (law (fun i hi=>by
    obtain ⟨x,hx,e⟩ := readOrigin p l i ((nLtIff _ _).mp hi)
    exact Eq.mp (congrArg (Cell a b i) (e.trans (if_pos (h x hx)))) (t i hi)))))
theorem allOrMiss {α:Type u} (p:α→Bool) (l:List α) : (∀ a∈l,p a=true) ∨ (∃ a∈l,p a=false) := by
  induction l with
  | nil => exact Or.inl (fun _ h=>nomatch h)
  | cons a l ih =>
    cases hp:p a with
    | false => exact Or.inr ⟨a,.head _,hp⟩
    | true =>
      cases ih with
      | inl h =>
        apply Or.inl
        intro x hx
        cases hx with
        | head => exact hp
        | tail _ hx=>exact h x hx
      | inr h => obtain ⟨x,hx,hp⟩ := h; exact Or.inr ⟨x,.tail a hx,hp⟩
theorem ltLength {α:Type u} (cert:Cert) (l:List α) (p:α→Bool) :
    l.countP p<l.length↔∃ a∈l,p a=false := by
  constructor
  · intro h
    cases allOrMiss p l with
    | inr hm => exact hm
    | inl hh => exact False.elim (Nat.ne_of_lt h (fullEq cert p l hh))
  · intro ⟨x,hx,hp⟩
    apply Nat.lt_of_le_of_ne (countBound cert p l)
    intro h
    exact realizeExtreme cert p l fun a b t ex=>ex (fun fx _=>fx (fun law _=>by
      obtain ⟨i,hi,e⟩ := originRead p l x hx
      have h1:=law h i ((nLtIff _ _).mpr hi)
      have h0:=Eq.mp (congrArg (Cell a b i) (e.trans (if_neg (fun h=>Bool.noConfusion (hp.symm.trans h))))) (t i ((nLtIff _ _).mpr hi))
      exact Nat.noConfusion (cellUnique h0 h1)))
theorem partInputs {α:Type u} (p:α→Bool) (l:List α) {a b e f:Nat}
    (t:Table a b l.length (readBool p l)) (u:Table e f l.length (readBool (fun x=>!p x) l)) :
    PartitionInputs a b e f l.length :=
  fun i x y hi hx hy=> (congrArg₂ Nat.add (cellUnique hx (t i hi)) (cellUnique hy (u i hi))).trans (readComplement p l i ((nLtIff _ _).mp hi))
theorem partition {α:Type u} (cert:Cert) (l:List α) (p:α→Bool) :
    l.length=(l.filter p).length+(l.filter (fun x=>!p x)).length := by
  rw [filterTally,filterTally]
  apply Decidable.byContradiction
  intro no
  let F := readBool p l
  let G := readBool (fun x=>!p x) l
  apply tableExists (append cert) F l.length
  intro a ha
  apply ha
  intro b t
  apply tableExists (append cert) (tally F) (l.length+1)
  intro c hc
  apply hc
  intro d u
  apply tableExists (append cert) G l.length
  intro e he
  apply he
  intro f v
  apply tableExists (append cert) (tally G) (l.length+1)
  intro g hg
  apply hg
  intro h w
  exact no (partitionLaw cert a b c d e f g h l.length (stepsCode F t u) (stepsCode G v w)
    (u 0 ((nLtIff _ _).mpr (Nat.succ_pos _))) (w 0 ((nLtIff _ _).mpr (Nat.succ_pos _)))
    (partInputs p l t v) l.length _ _ ((nLeIff _ _).mpr (Nat.le_refl _))
    (u _ ((nLtIff _ _).mpr (Nat.lt_succ_self _))) (w _ ((nLtIff _ _).mpr (Nat.lt_succ_self _)))).symm
theorem countLtLength {α:Type u} [BEq α] [LawfulBEq α] (cert:Cert) (l:List α) (a:α) :
    l.count a<l.length↔∃ b∈l,b≠a := by
  change l.countP (fun b=>b==a)<l.length↔_
  constructor
  · intro h
    obtain ⟨b,hb,he⟩ := (ltLength cert l (fun b=>b==a)).mp h
    refine ⟨b,hb,?_⟩
    intro e
    subst b
    exact Bool.noConfusion (he.symm.trans (LawfulBEq.rfl : (a==a)=true))
  · intro ⟨b,hb,he⟩
    apply (ltLength cert l (fun b=>b==a)).mpr
    refine ⟨b,hb,?_⟩
    cases h:b==a with
    | false=>rfl
    | true=>exact False.elim (he (LawfulBEq.eq_of_beq h))
end Peanlib.ListBoolCount
#print axioms Peanlib.ListBoolCount.readOrigin
#print axioms Peanlib.ListBoolCount.originRead
#print axioms Peanlib.ListBoolCount.readComplement
#print axioms Peanlib.ListBoolCount.tallyCons
#print axioms Peanlib.ListBoolCount.filterStep
#print axioms Peanlib.ListBoolCount.filterTally
#print axioms Peanlib.ListBoolCount.goCount
#print axioms Peanlib.ListBoolCount.countTally
#print axioms Peanlib.ListBoolCount.append
#print axioms Peanlib.ListBoolCount.boundLaw
#print axioms Peanlib.ListBoolCount.extremeLaw
#print axioms Peanlib.ListBoolCount.partitionLaw
#print axioms Peanlib.ListBoolCount.bitsCode
#print axioms Peanlib.ListBoolCount.bits2Code
#print axioms Peanlib.ListBoolCount.realizeExtreme
#print axioms Peanlib.ListBoolCount.countBound
#print axioms Peanlib.ListBoolCount.fullEq
#print axioms Peanlib.ListBoolCount.allOrMiss
#print axioms Peanlib.ListBoolCount.ltLength
#print axioms Peanlib.ListBoolCount.partInputs
#print axioms Peanlib.ListBoolCount.partition
#print axioms Peanlib.ListBoolCount.countLtLength
