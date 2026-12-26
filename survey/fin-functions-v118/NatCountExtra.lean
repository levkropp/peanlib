import NatCountPA
import FinDecision
namespace Peanlib.NatCountExtra
open Peanlib.FinTableBase
open Peanlib.FinCountClean
open Peanlib.NatCountPA hiding Cert
set_option linter.style.haveILetI false
abbrev Bits₂ (a b n:Nat) := ∀ i, NLt i n→¬Cell a b i 1→Cell a b i 0
abbrev AllMark (a b x k:Nat) := ∀ i, NLt i k→Cell a b i x
abbrev Extreme (a b k y:Nat) :=
  NPair (NPair (y=k→AllMark a b 1 k) (AllMark a b 1 k→y=k))
    (NPair (y=0→AllMark a b 0 k) (AllMark a b 0 k→y=0))
abbrev ExtremeLaw := ∀ a b c d n,Steps a b c d n→Cell c d 0 0→Bits a b n→Bits₂ a b n→
  ∀ k y,NLe k n→Cell c d k y→Extreme a b k y
abbrev CompInputs (a b e f n:Nat) := ∀ i x y,NLt i n→Cell a b i x→Cell e f i y→NLe x y
abbrev CompLaw := ∀ a b c d e f g h n,Steps a b c d n→Steps e f g h n→Cell c d 0 0→Cell g h 0 0→CompInputs a b e f n→
  ∀ k y z,NLe k n→Cell c d k y→Cell g h k z→NLe y z
abbrev Shifted (a b e f offset len:Nat) := ∀ i x, NLt i len→Cell e f i x→Cell a b (offset+i) x
abbrev ShiftLaw := ∀ a b c d e f g h offset len x,Steps a b c d (offset+len)→Steps e f g h len→Cell c d offset x→Cell g h 0 0→Shifted a b e f offset len→
  ∀ k y z,NLe k len→Cell g h k y→Cell c d (offset+k) z→z=x+y
abbrev Cert := NPair AppendLaw (NPair ExtremeLaw (NPair CompLaw ShiftLaw))
theorem append (cert:Cert) : AppendLaw := fun a b n y no=>cert (fun h _=>h a b n y no)
theorem extremeLaw (cert:Cert) : ExtremeLaw := fun a b c d n st ini bits bits2 k y hk hy no=>
  cert (fun _ q=>q (fun h _=>h a b c d n st ini bits bits2 k y hk hy no))
theorem compLaw (cert:Cert) : CompLaw := fun a b c d e f g h n sa se i1 i2 inputs k y z hk hy hz no=>
  cert (fun _ q=>q (fun _ q=>q (fun law _=>law a b c d e f g h n sa se i1 i2 inputs k y z hk hy hz no)))
theorem shiftLaw (cert:Cert) : ShiftLaw :=
  fun a b c d e f g h offset len x s1 s2 ini1 ini2 sh k y z hk hy hz=>Decidable.byContradiction fun no=>
    cert (fun _ q=>q (fun _ q=>q (fun _ law=>no (law a b c d e f g h offset len x s1 s2 ini1 ini2 sh k y z hk hy hz))))
theorem oneIff {n a b:Nat} (p:Nat→Prop) [DecidablePred p] (t:Table a b n (indicator p)) (i:Nat) (hi:i<n) :
    Cell a b i 1↔p i := by
  have hc := t i ((nLtIff _ _).mpr hi)
  constructor
  · intro h
    by_cases hp:p i
    · exact hp
    · exact False.elim (Nat.noConfusion ((cellUnique h hc).trans (if_neg hp)))
  · intro hp
    exact Eq.mp (congrArg (Cell a b i) (if_pos hp)) hc
theorem zeroIff {n a b:Nat} (p:Nat→Prop) [DecidablePred p] (t:Table a b n (indicator p)) (i:Nat) (hi:i<n) :
    Cell a b i 0↔¬p i := by
  have hc := t i ((nLtIff _ _).mpr hi)
  constructor
  · intro h hp
    exact Nat.noConfusion ((cellUnique h hc).trans (if_pos hp))
  · intro hp
    exact Eq.mp (congrArg (Cell a b i) (if_neg hp)) hc
theorem bits2Code {n a b:Nat} (p:Nat→Prop) [DecidablePred p] (t:Table a b n (indicator p)) : Bits₂ a b n :=
  fun i hi hn=>(zeroIff p t i ((nLtIff _ _).mp hi)).mpr (fun hp=>hn ((oneIff p t i ((nLtIff _ _).mp hi)).mpr hp))
theorem realizeExtreme (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat)
    (no:∀ a b, Table a b n (indicator p)→Extreme a b n (Nat.count p n)→False) : False := by
  apply tableExists (append cert) (indicator p) n
  intro a ha
  apply ha
  intro b t
  apply tableExists (append cert) (tally (indicator p)) (n+1)
  intro c hc
  apply hc
  intro d u
  have ex := extremeLaw cert a b c d n (stepsCode (indicator p) t u) (u 0 ((nLtIff _ _).mpr (Nat.succ_pos n)))
    (bitsCode p t) (bits2Code p t) n (tally (indicator p) n) ((nLeIff _ _).mpr (Nat.le_refl n)) (u n ((nLtIff _ _).mpr (Nat.lt_succ_self n)))
  exact no a b t (Eq.mpr (congrArg (Extreme a b n) (NatCountPA.countTally p n)) ex)
theorem full (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) : Nat.count p n=n↔∀ i<n,p i := by
  constructor
  · intro he i hi
    apply Decidable.byContradiction
    intro no
    exact realizeExtreme cert p n fun a b t ex=>ex (fun fx _=>fx (fun law _=>no ((oneIff p t i hi).mp (law he i ((nLtIff _ _).mpr hi)))))
  · intro h
    apply Decidable.byContradiction
    intro no
    exact realizeExtreme cert p n fun a b t ex=>ex (fun fx _=>fx (fun _ law=>no (law (fun i hi=>(oneIff p t i ((nLtIff _ _).mp hi)).mpr (h i ((nLtIff _ _).mp hi))))))
theorem empty (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) : Nat.count p n=0↔∀ i<n,¬p i := by
  constructor
  · intro he i hi hp
    exact realizeExtreme cert p n fun a b t ex=>ex (fun _ fx=>fx (fun law _=>(zeroIff p t i hi).mp (law he i ((nLtIff _ _).mpr hi)) hp))
  · intro h
    apply Decidable.byContradiction
    intro no
    exact realizeExtreme cert p n fun a b t ex=>ex (fun _ fx=>fx (fun _ law=>no (law (fun i hi=>(zeroIff p t i ((nLtIff _ _).mp hi)).mpr (h i ((nLtIff _ _).mp hi))))))
theorem nonzero (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) : Nat.count p n≠0↔∃ i<n,p i := by
  constructor
  · intro h
    letI := FinDecision.existsLT (p:=p) n
    apply Decidable.byContradiction
    intro no
    exact h ((empty cert p n).mpr (fun i hi hp=>no ⟨i,hi,hp⟩))
  · intro ⟨i,hi,hp⟩ h
    exact (empty cert p n).mp h i hi hp
theorem compCode {n a b e f:Nat} (p q:Nat→Prop) [DecidablePred p] [DecidablePred q]
    (t:Table a b n (indicator p)) (u:Table e f n (indicator q)) (hpq:∀ i<n,p i→q i) :
    CompInputs a b e f n := by
  intro i x y hi hx hy
  have ex := cellUnique hx (t i hi)
  have ey := cellUnique hy (u i hi)
  apply (nLeIff _ _).mpr
  apply Eq.mpr (congrArg (fun z=>z≤y) ex)
  apply Eq.mpr (congrArg (fun z=>indicator p i≤z) ey)
  unfold indicator
  by_cases hp:p i
  · have hq := hpq i ((nLtIff _ _).mp hi) hp
    rw [if_pos hp,if_pos hq]
  · rw [if_neg hp]
    exact Nat.zero_le _
theorem compare (cert:Cert) (p q:Nat→Prop) [DecidablePred p] [DecidablePred q] (n:Nat) (hpq:∀ i<n,p i→q i) :
    Nat.count p n≤Nat.count q n := by
  rw [NatCountPA.countTally p n,NatCountPA.countTally q n]
  apply Decidable.byContradiction
  intro no
  let P := indicator p
  let Q := indicator q
  apply tableExists (append cert) P n
  intro a ha
  apply ha
  intro b t
  apply tableExists (append cert) (tally P) (n+1)
  intro c hc
  apply hc
  intro d u
  apply tableExists (append cert) Q n
  intro e he
  apply he
  intro f v
  apply tableExists (append cert) (tally Q) (n+1)
  intro g hg
  apply hg
  intro h w
  exact no ((nLeIff _ _).mp (compLaw cert a b c d e f g h n (stepsCode P t u) (stepsCode Q v w)
    (u 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) (w 0 ((nLtIff _ _).mpr (Nat.succ_pos n))) (compCode p q t v hpq)
    n _ _ ((nLeIff _ _).mpr (Nat.le_refl n)) (u n ((nLtIff _ _).mpr (Nat.lt_succ_self n))) (w n ((nLtIff _ _).mpr (Nat.lt_succ_self n)))))
theorem shiftCode {offset len a b e f:Nat} (p:Nat→Prop) [DecidablePred p]
    (t:Table a b (offset+len) (indicator p)) (u:Table e f len (indicator (fun i=>p (offset+i)))) : Shifted a b e f offset len := by
  intro i x hi hx
  have e1 := cellUnique hx (u i hi)
  exact Eq.mpr (congrArg (Cell a b (offset+i)) e1)
    (t (offset+i) ((nLtIff _ _).mpr (Nat.add_lt_add_left ((nLtIff _ _).mp hi) offset)))
theorem addCount (cert:Cert) (p:Nat→Prop) [DecidablePred p] (a b:Nat) :
    Nat.count p (a+b)=Nat.count p a+Nat.count (fun i=>p (a+i)) b := by
  rw [NatCountPA.countTally p (a+b),NatCountPA.countTally p a,NatCountPA.countTally (fun i=>p (a+i)) b]
  apply Decidable.byContradiction
  intro no
  let P := indicator p
  let Q := indicator (fun i=>p (a+i))
  apply tableExists (append cert) P (a+b)
  intro c hc
  apply hc
  intro d t
  apply tableExists (append cert) (tally P) (a+b+1)
  intro e he
  apply he
  intro f u
  apply tableExists (append cert) Q b
  intro g hg
  apply hg
  intro h v
  apply tableExists (append cert) (tally Q) (b+1)
  intro i hi
  apply hi
  intro j w
  exact no (shiftLaw cert c d e f g h i j a b (tally P a) (stepsCode P t u) (stepsCode Q v w)
    (u a ((nLtIff _ _).mpr (Nat.lt_succ_of_le (Nat.le_add_right a b)))) (w 0 ((nLtIff _ _).mpr (Nat.succ_pos b)))
    (shiftCode p t v) b _ _ ((nLeIff _ _).mpr (Nat.le_refl b))
    (w b ((nLtIff _ _).mpr (Nat.lt_succ_self b))) (u (a+b) ((nLtIff _ _).mpr (Nat.lt_succ_self _))))
theorem tallyCongr (F G:Nat→Nat) (n:Nat) (h:∀ i<n,F i=G i) : tally F n=tally G n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tally F n+F n=tally G n+G n
    exact congrArg₂ Nat.add (ih (fun i hi=>h i (Nat.lt_trans hi (Nat.lt_succ_self n)))) (h n (Nat.lt_succ_self n))
theorem congrCount (p q:Nat→Prop) [DecidablePred p] [DecidablePred q] (n:Nat) (h:∀ i<n,p i↔q i) : Nat.count p n=Nat.count q n := by
  rw [NatCountPA.countTally p n,NatCountPA.countTally q n]
  apply tallyCongr
  intro i hi
  unfold indicator
  by_cases hp:p i
  · rw [if_pos hp,if_pos ((h i hi).mp hp)]
  · rw [if_neg hp,if_neg (fun hq=>hp ((h i hi).mpr hq))]
theorem addCountFlip (cert:Cert) (p:Nat→Prop) [DecidablePred p] (a b:Nat) :
    Nat.count p (a+b)=Nat.count (fun i=>p (i+b)) a+Nat.count p b := by
  have h := addCount cert p b a
  have e := congrCount (fun i=>p (b+i)) (fun i=>p (i+b)) a (fun i _=>Iff.intro
    (Eq.mp (congrArg p (Nat.add_comm b i))) (Eq.mpr (congrArg p (Nat.add_comm b i))))
  exact ((congrArg (Nat.count p) (Nat.add_comm a b)).trans h).trans ((Nat.add_comm _ _).trans (congrArg (fun z=>z+Nat.count p b) e))
theorem countOne (p:Nat→Prop) [DecidablePred p] : Nat.count p 1=(if p 0 then 1 else 0) :=
  (NatCountPA.countTally p 1).trans (Nat.zero_add _)
theorem succHead (cert:Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) :
    Nat.count p (n+1)=Nat.count (fun i=>p (i+1)) n+(if p 0 then 1 else 0) :=
  (addCountFlip cert p n 1).trans (congrArg (Nat.add (Nat.count (fun i=>p (i+1)) n)) (countOne p))
theorem countTrue (cert:Cert) (n:Nat) : Nat.count (fun _=>True) n=n :=
  (full cert (fun _=>True) n).mpr (fun _ _=>True.intro)
theorem countFalse (cert:Cert) (n:Nat) : Nat.count (fun _=>False) n=0 :=
  (empty cert (fun _=>False) n).mpr (fun _ _ h=>h)
theorem existsGap (cert:Cert) (p:Nat→Prop) [DecidablePred p] (a b:Nat) (h:Nat.count p a<Nat.count p b) :
    ∃ x, (a≤x ∧ x<b) ∧ p x := by
  have hab : a<b := by
    apply Nat.lt_of_not_ge
    intro hba
    obtain ⟨k,e⟩ := Nat.le.dest hba
    have he := (congrArg (Nat.count p) e.symm).trans (addCount cert p b k)
    have hle : Nat.count p b≤Nat.count p a := Eq.mpr (congrArg (fun z=>Nat.count p b≤z) he) (Nat.le_add_right _ _)
    exact Nat.not_lt_of_ge hle h
  obtain ⟨k,e⟩ := Nat.le.dest (Nat.le_of_lt hab)
  have he := (congrArg (Nat.count p) e.symm).trans (addCount cert p a k)
  have nz : Nat.count (fun i=>p (a+i)) k≠0 := by
    intro hz
    have e' : Nat.count p b=Nat.count p a := he.trans ((congrArg (Nat.add (Nat.count p a)) hz).trans (Nat.add_zero _))
    exact Nat.lt_irrefl _ (Eq.mp (congrArg (fun z=>Nat.count p a<z) e') h)
  obtain ⟨i,hi,hp⟩ := (nonzero cert (fun i=>p (a+i)) k).mp nz
  exact ⟨a+i,⟨Nat.le_add_right _ _,Eq.mp (congrArg (fun z=>a+i<z) e) (Nat.add_lt_add_left hi a)⟩,hp⟩
end Peanlib.NatCountExtra
#print axioms Peanlib.NatCountExtra.append
#print axioms Peanlib.NatCountExtra.extremeLaw
#print axioms Peanlib.NatCountExtra.compLaw
#print axioms Peanlib.NatCountExtra.shiftLaw
#print axioms Peanlib.NatCountExtra.oneIff
#print axioms Peanlib.NatCountExtra.zeroIff
#print axioms Peanlib.NatCountExtra.bits2Code
#print axioms Peanlib.NatCountExtra.realizeExtreme
#print axioms Peanlib.NatCountExtra.full
#print axioms Peanlib.NatCountExtra.empty
#print axioms Peanlib.NatCountExtra.nonzero
#print axioms Peanlib.NatCountExtra.compCode
#print axioms Peanlib.NatCountExtra.compare
#print axioms Peanlib.NatCountExtra.shiftCode
#print axioms Peanlib.NatCountExtra.addCount
#print axioms Peanlib.NatCountExtra.tallyCongr
#print axioms Peanlib.NatCountExtra.congrCount
#print axioms Peanlib.NatCountExtra.addCountFlip
#print axioms Peanlib.NatCountExtra.countOne
#print axioms Peanlib.NatCountExtra.succHead

#print axioms Peanlib.NatCountExtra.countTrue
#print axioms Peanlib.NatCountExtra.countFalse
#print axioms Peanlib.NatCountExtra.existsGap
