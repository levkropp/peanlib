import FinCountClean
import Mathlib.Data.Nat.Count
namespace Peanlib.NatCountPA
open Peanlib.FinTableBase
open Peanlib.FinCountClean
def indicator (p:Nat→Prop) [DecidablePred p] (i:Nat) : Nat := if p i then 1 else 0
theorem goCount (p:Nat→Bool) (l:List Nat) (k:Nat) : List.countP.go p l k=(l.filter p).length+k := by
  induction l generalizing k with
  | nil => exact (Nat.zero_add k).symm
  | cons a l ih =>
    rw [filterStep]
    change (bif p a then List.countP.go p l (k+1) else List.countP.go p l k)=_
    cases h:p a with
    | false =>
      change List.countP.go p l k=(0+(l.filter p).length)+k
      exact (ih k).trans (congrArg (fun z=>z+k) (Nat.zero_add _).symm)
    | true =>
      change List.countP.go p l (k+1)=(1+(l.filter p).length)+k
      exact (ih (k+1)).trans ((Nat.add_assoc _ _ _).symm.trans ((Nat.add_right_comm _ _ _).trans (congrArg (fun z=>z+k) (Nat.add_comm _ _))))
theorem rangeCount (p:Nat→Prop) [DecidablePred p] (n:Nat) (l:List Nat) :
    ((List.range.loop n l).filter (fun i=>decide (p i))).length=tally (indicator p) n+(l.filter (fun i=>decide (p i))).length := by
  induction n generalizing l with
  | zero => exact (Nat.zero_add _).symm
  | succ n ih =>
    change ((List.range.loop n (n::l)).filter (fun i=>decide (p i))).length=_
    rw [ih,filterStep]
    change tally (indicator p) n + ((if decide (p n)=true then 1 else 0)+(l.filter (fun i=>decide (p i))).length) = (tally (indicator p) n+indicator p n)+(l.filter (fun i=>decide (p i))).length
    unfold indicator
    by_cases h:p n
    · rw [if_pos h,if_pos (decide_eq_true h)]
      exact (Nat.add_assoc _ _ _).symm
    · rw [if_neg h,if_neg (fun e=>h (of_decide_eq_true e))]
      exact (Nat.add_assoc _ _ _).symm
theorem countTally (p:Nat→Prop) [DecidablePred p] (n:Nat) : Nat.count p n=tally (indicator p) n :=
  (goCount (fun i=>decide (p i)) (List.range n) 0).trans ((Nat.add_zero _).trans ((rangeCount p n []).trans (Nat.add_zero _)))
abbrev Bits (a b n:Nat) := ∀ i x, NLt i n→Cell a b i x→NLe x 1
abbrev ZeroLaw := ∀ c d y, Cell c d 0 0→Cell c d 0 y→y=0
abbrev StepLaw := ∀ a b c d n k x y z,Steps a b c d n→NLt k n→Cell a b k x→Cell c d k y→Cell c d (k+1) z→z=y+x
abbrev BoundLaw := ∀ a b c d n,Steps a b c d n→Cell c d 0 0→Bits a b n→∀ k y,NLe k n→Cell c d k y→NLe y k
abbrev MonoLaw := ∀ a b c d n,Steps a b c d n→∀ k y,NLe k n→Cell c d k y→∀ i x,NLe i k→Cell c d i x→NLe x y
abbrev Cert := NPair AppendLaw (NPair ZeroLaw (NPair StepLaw (NPair BoundLaw MonoLaw)))
theorem append (cert:Cert) : AppendLaw := fun a b n y no=>cert (fun h _=>h a b n y no)
theorem zeroLaw (cert:Cert) : ZeroLaw := fun c d y h0 hy=>Decidable.byContradiction fun no=>cert (fun _ q=>q (fun h _=>no (h c d y h0 hy)))
theorem stepLaw (cert:Cert) : StepLaw := fun a b c d n k x y z st hk hx hy hz=>Decidable.byContradiction fun no=>
  cert (fun _ q=>q (fun _ q=>q (fun h _=>no (h a b c d n k x y z st hk hx hy hz))))
theorem boundLaw (cert:Cert) : BoundLaw := fun a b c d n st h0 hb k y hk hy no=>
  cert (fun _ q=>q (fun _ q=>q (fun _ q=>q (fun h _=>h a b c d n st h0 hb k y hk hy no))))
theorem monoLaw (cert:Cert) : MonoLaw := fun a b c d n st k y hk hy i x hi hx no=>
  cert (fun _ q=>q (fun _ q=>q (fun _ q=>q (fun _ h=>h a b c d n st k y hk hy i x hi hx no))))
theorem bitsCode (p:Nat→Prop) [DecidablePred p] {n a b:Nat} (t:Table a b n (indicator p)) : Bits a b n := by
  intro i x hi hx
  have ex := cellUnique hx (t i hi)
  have h : indicator p i≤1 := by
    unfold indicator
    by_cases hp:p i
    · exact Eq.mpr (congrArg (fun z=>z≤1) (if_pos hp)) (Nat.le_refl _)
    · exact Eq.mpr (congrArg (fun z=>z≤1) (if_neg hp)) (Nat.zero_le _)
  exact (nLeIff _ _).mpr (Eq.mpr (congrArg (fun z=>z≤1) ex) h)
theorem zero (cert:Cert) (p:Nat→Prop) [DecidablePred p] : Nat.count p 0=0 := by
  rw [countTally p 0]
  apply Decidable.byContradiction
  intro no
  exact tableExists (append cert) (tally (indicator p)) 1 fun c hc=>hc fun d tc=>
    no (zeroLaw cert c d _ (tc 0 ((nLtIff _ _).mpr (Nat.succ_pos 0))) (tc 0 ((nLtIff _ _).mpr (Nat.succ_pos 0))))
theorem succ (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) :
    Nat.count p (n+1)=Nat.count p n+(if p n then 1 else 0) := by
  rw [countTally p (n+1),countTally p n]
  apply Decidable.byContradiction
  intro no
  let f := indicator p
  apply tableExists (append cert) f (n+1)
  intro a ha
  apply ha
  intro b ta
  apply tableExists (append cert) (tally f) (n+2)
  intro c hc
  apply hc
  intro d tc
  exact no (stepLaw cert a b c d (n+1) n (f n) (tally f n) (tally f (n+1)) (stepsCode f ta tc)
    ((nLtIff _ _).mpr (Nat.lt_succ_self _)) (ta n ((nLtIff _ _).mpr (Nat.lt_succ_self _)))
    (tc n ((nLtIff _ _).mpr (Nat.lt_trans (Nat.lt_succ_self n) (Nat.lt_succ_self (n+1)))))
    (tc (n+1) ((nLtIff _ _).mpr (Nat.lt_succ_self _))))
theorem le (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) : Nat.count p n≤n := by
  rw [countTally p n]
  apply Decidable.byContradiction
  intro no
  let f := indicator p
  exact tableExists (append cert) f n fun a ha=>ha fun b ta=>
    tableExists (append cert) (tally f) (n+1) fun c hc=>hc fun d tc=>
      no ((nLeIff _ _).mp (boundLaw cert a b c d n (stepsCode f ta tc) (tc 0 ((nLtIff _ _).mpr (Nat.succ_pos n)))
        (bitsCode p ta) n _ ((nLeIff _ _).mpr (Nat.le_refl n)) (tc n ((nLtIff _ _).mpr (Nat.lt_succ_self n)))))
theorem mono (cert:Cert) (p:Nat→Prop) [DecidablePred p] (a b:Nat) (h:a≤b) : Nat.count p a≤Nat.count p b := by
  rw [countTally p a,countTally p b]
  apply Decidable.byContradiction
  intro no
  let f := indicator p
  exact tableExists (append cert) f b fun c hc=>hc fun d td=>
    tableExists (append cert) (tally f) (b+1) fun e he=>he fun g tg=>
      no ((nLeIff _ _).mp (monoLaw cert c d e g b (stepsCode f td tg) b _ ((nLeIff _ _).mpr (Nat.le_refl b))
        (tg b ((nLtIff _ _).mpr (Nat.lt_succ_self b))) a _ ((nLeIff _ _).mpr h) (tg a ((nLtIff _ _).mpr (Nat.lt_succ_of_le h)))))
theorem one (cert:Cert) (p:Nat→Prop) [DecidablePred p] : Nat.count p 1=(if p 0 then 1 else 0) :=
  (succ cert p 0).trans ((congrArg (fun z=>z+(if p 0 then 1 else 0)) (zero cert p)).trans (Nat.zero_add _))
theorem succEq (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) (h:p n) : Nat.count p (n+1)=Nat.count p n+1 :=
  (succ cert p n).trans (congrArg (Nat.add (Nat.count p n)) (if_pos h))
theorem succZero (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) (h:¬p n) : Nat.count p (n+1)=Nat.count p n :=
  (succ cert p n).trans ((congrArg (Nat.add (Nat.count p n)) (if_neg h)).trans (Nat.add_zero _))
theorem ltSuccIff (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) : Nat.count p n<Nat.count p (n+1) ↔ p n := by
  constructor
  · intro h
    by_cases hp:p n
    · exact hp
    · exact False.elim (Nat.lt_irrefl _ (Eq.mp (congrArg (fun z=>Nat.count p n<z) (succZero cert p n hp)) h))
  · exact fun h=>Eq.mpr (congrArg (fun z=>Nat.count p n<z) (succEq cert p n h)) (Nat.lt_succ_self _)
theorem succEqIff (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) :
    Nat.count p (n+1)=Nat.count p n+1 ↔ p n :=
  ⟨fun h=>(ltSuccIff cert p n).mp (Eq.mpr (congrArg (fun z=>Nat.count p n<z) h) (Nat.lt_succ_self _)),succEq cert p n⟩
theorem succZeroIff (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) :
    Nat.count p (n+1)=Nat.count p n ↔ ¬p n :=
  ⟨fun h hp=>Nat.lt_irrefl _ (Eq.mp (congrArg (fun z=>Nat.count p n<z) h) ((ltSuccIff cert p n).mpr hp)),succZero cert p n⟩
theorem reflectLt (cert:Cert) (p:Nat→Prop) [DecidablePred p] (a b:Nat) (h:Nat.count p a<Nat.count p b) : a<b :=
  Nat.lt_of_not_ge (fun hh=>Nat.not_lt_of_ge (mono cert p b a hh) h)
theorem strictMono (cert:Cert) (p:Nat→Prop) [DecidablePred p] (m n:Nat) (hm:p m) (hmn:m<n) : Nat.count p m<Nat.count p n :=
  Nat.lt_of_lt_of_le ((ltSuccIff cert p m).mpr hm) (mono cert p (m+1) n hmn)
theorem inj (cert:Cert) (p:Nat→Prop) [DecidablePred p] (m n:Nat) (hm:p m) (hn:p n) (h:Nat.count p m=Nat.count p n) : m=n := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun hl=>Nat.ne_of_lt (strictMono cert p n m hn hl) h.symm)
  · exact Nat.le_of_not_gt (fun hl=>Nat.ne_of_lt (strictMono cert p m n hm hl) h)
end Peanlib.NatCountPA
#print axioms Peanlib.NatCountPA.goCount
#print axioms Peanlib.NatCountPA.rangeCount
#print axioms Peanlib.NatCountPA.countTally
#print axioms Peanlib.NatCountPA.append
#print axioms Peanlib.NatCountPA.zeroLaw
#print axioms Peanlib.NatCountPA.stepLaw
#print axioms Peanlib.NatCountPA.boundLaw
#print axioms Peanlib.NatCountPA.monoLaw
#print axioms Peanlib.NatCountPA.bitsCode
#print axioms Peanlib.NatCountPA.zero
#print axioms Peanlib.NatCountPA.succ
#print axioms Peanlib.NatCountPA.le
#print axioms Peanlib.NatCountPA.mono
#print axioms Peanlib.NatCountPA.one
#print axioms Peanlib.NatCountPA.succEq
#print axioms Peanlib.NatCountPA.succZero
#print axioms Peanlib.NatCountPA.ltSuccIff
#print axioms Peanlib.NatCountPA.succEqIff
#print axioms Peanlib.NatCountPA.succZeroIff
#print axioms Peanlib.NatCountPA.reflectLt
#print axioms Peanlib.NatCountPA.strictMono
#print axioms Peanlib.NatCountPA.inj
