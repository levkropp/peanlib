import FinSumClean
import ModListScalar
namespace Peanlib.FiniteFunctionSemantic
open Peanlib.FinTableBase
open Peanlib.FinSumClean hiding Cert
abbrev RawInject : Prop := type_of% @Fin.accumulate_injective
abbrev TailSteps (a b c d n m:Nat) := ∀ i x y,NLt i n→NLt (i+1) m→Cell a b i x→Cell c d (i+1) y→Cell c d i (x+y)
abbrev TailLast (a b c d n m:Nat) := ∀ i x,NLt i n→i+1=m→Cell a b i x→Cell c d i x
abbrev TailZeros (c d n m:Nat) := ∀ i,NLe n i→NLt i m→Cell c d i 0
abbrev Tails (a b c d n m:Nat) := NPair (TailSteps a b c d n m) (NPair (TailLast a b c d n m) (TailZeros c d n m))
abbrev Equal (a b c d n:Nat) := ∀ i x y,NLt i n→Cell a b i x→Cell c d i y→x=y
abbrev CodedInject := ∀ a b c d e f g h n m,NLe n m→Tails a b c d n m→Tails e f g h n m→Equal c d g h m→Equal a b e f n
abbrev Cert := NPair FinSumClean.Cert CodedInject
theorem sumCert (cert:Cert) : FinSumClean.Cert := fun no=>cert (fun c _=>c no)
theorem injectLaw (cert:Cert) : CodedInject :=
  fun a b c d e f g h n m hnm t u eq i x y hi hx hy=>Decidable.byContradiction fun no=>
    cert (fun _ law=>no (law a b c d e f g h n m hnm t u eq i x y hi hx hy))
theorem steps (t:Tails a b c d n m) : TailSteps a b c d n m :=
  fun i x y hi hj hx hy no=>t (fun h _=>h i x y hi hj hx hy no)
theorem last (t:Tails a b c d n m) : TailLast a b c d n m :=
  fun i x hi he hx no=>t (fun _ laws=>laws (fun h _=>h i x hi he hx no))
theorem zeros (t:Tails a b c d n m) : TailZeros c d n m :=
  fun i hi hj no=>t (fun _ laws=>laws (fun _ h=>h i hi hj no))
def betaRead (a b i:Nat) : Nat := a%modulus b i
theorem readCell (a b i:Nat) : Cell a b i (betaRead a b i) := by
  have hp:0<modulus b i := Nat.succ_pos _
  intro h
  exact h ((nLtIff _ _).mpr (Nat.mod_lt a hp))
    (fun no=>no (a / modulus b i) ((Peanlib.Compare.splitNat hp a).symm.trans (congrArg (fun z=>z+betaRead a b i) (Nat.mul_comm _ _))))
def decode (a b n:Nat) (i:Fin n) : Nat := betaRead a b i.val
def extend {n:Nat} (t:Fin n→Nat) (i:Nat) : Nat := if h:i<n then t ⟨i,h⟩ else 0
theorem tailZero (cert:FinSumClean.Cert) {n:Nat} (t:Fin n→Nat) (i:Nat) (hi : n ≤ i) : tailSum t i = 0 := by
  apply (tailTally t i).trans
  apply tallyZero cert (extendTerm t i) n
  intro j hj
  have e:extendTerm t i j=(if i≤j then t ⟨j,hj⟩ else 0) := dif_pos hj
  exact e.trans (if_neg (fun hj' =>Nat.not_lt_of_ge (Nat.le_trans hi hj') hj))
theorem tailGraph (cert:FinSumClean.Cert) {n m a b c d:Nat} (t:Fin n→Nat) (hnm:n≤m)
    (ta:Table a b n (extend t)) (tc:Table c d m (tailSum t)) : Tails a b c d n m := by
  intro no
  apply no
  · intro i x y hi hj hx hy
    have hi' := (nLtIff _ _).mp hi
    have hj' := (nLtIff _ _).mp hj
    have him : i<m := Nat.lt_trans (Nat.lt_succ_self i) hj'
    have ex := (cellUnique hx (ta i hi)).trans (dif_pos hi' : extend t i=t ⟨i,hi'⟩)
    have ey := cellUnique hy (tc (i+1) hj)
    have ez := (tailRec cert t i hi').trans (congrArg₂ Nat.add ex.symm ey.symm)
    exact Eq.mp (congrArg (Cell c d i) ez) (tc i ((nLtIff _ _).mpr him))
  · intro no2
    apply no2
    · intro i x hi he hx
      have hi' := (nLtIff _ _).mp hi
      have him : i<m := Eq.mp (congrArg (fun z=>i<z) he) (Nat.lt_succ_self i)
      have ex := (cellUnique hx (ta i hi)).trans (dif_pos hi' : extend t i=t ⟨i,hi'⟩)
      have ez := (tailLast cert t i hi' he.symm (fun j hj=>False.elim (Nat.not_lt_of_ge (Nat.le_trans hnm hj) j.isLt))).trans ex.symm
      exact Eq.mp (congrArg (Cell c d i) ez) (tc i ((nLtIff _ _).mpr him))
    · intro i hi hj
      exact Eq.mp (congrArg (Cell c d i) (tailZero cert t i ((nLeIff _ _).mp hi))) (tc i hj)
theorem decodeTailCell (cert:FinSumClean.Cert) {n m a b c d:Nat} (hnm:n≤m) (t:Tails a b c d n m) :
    ∀ i, i<m→Cell c d i (tailSum (decode a b n) i) := by
  let F := decode a b n
  have atGap : ∀ k i, i+k=n→i<m→Cell c d i (tailSum F i) := by
    intro k
    induction k with
    | zero =>
      intro i e hi
      have en : i=n := (Nat.add_zero i).symm.trans e
      have hz := tailZero cert F i (Nat.le_of_eq en.symm)
      exact Eq.mpr (congrArg (Cell c d i) hz) (zeros t i ((nLeIff _ _).mpr (Nat.le_of_eq en.symm)) ((nLtIff _ _).mpr hi))
    | succ k ih =>
      intro i e hm
      have enext : (i+1)+k=n := (Nat.succ_add i k).trans ((Nat.add_succ i k).symm.trans e)
      have hi : i<n := Eq.mp (congrArg (fun z=>i<z) enext) (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Nat.le_add_right (i+1) k))
      by_cases hnext : i+1<m
      · have hc := ih (i+1) enext hnext
        have hs := steps t i (betaRead a b i) (tailSum F (i+1)) ((nLtIff _ _).mpr hi) ((nLtIff _ _).mpr hnext) (readCell a b i) hc
        exact Eq.mpr (congrArg (Cell c d i) (tailRec cert F i hi)) hs
      · have he : m=i+1 := Nat.le_antisymm (Nat.le_of_not_gt hnext) hm
        have ht := tailLast cert F i hi he (fun j hj=>False.elim (Nat.not_lt_of_ge (Nat.le_trans hnm hj) j.isLt))
        exact Eq.mpr (congrArg (Cell c d i) ht) (last t i _ ((nLtIff _ _).mpr hi) he.symm (readCell a b i))
  intro i hi
  by_cases hn:i≤n
  · obtain ⟨k,e⟩ := Nat.le.dest hn
    exact atGap k i e hi
  · have hni := Nat.le_of_lt (Nat.lt_of_not_ge hn)
    exact Eq.mpr (congrArg (Cell c d i) (tailZero cert F i hni)) (zeros t i ((nLeIff _ _).mpr hni) ((nLtIff _ _).mpr hi))
theorem rawToCoded (cert:FinSumClean.Cert) (raw:RawInject) : CodedInject := by
  intro a b c d e f g h n m hnm t u out i x y hi hx hy
  have hnm' := (nLeIff _ _).mp hnm
  let F := decode a b n
  let G := decode e f n
  have hf : (Fin.accumulate n m) F=(Fin.accumulate n m) G := by
    apply funext
    intro j
    change tailSum F j.val=tailSum G j.val
    exact out j.val _ _ ((nLtIff _ _).mpr j.isLt) (decodeTailCell cert hnm' t j.val j.isLt) (decodeTailCell cert hnm' u j.val j.isLt)
  have he : F=G := raw hnm' hf
  exact (cellUnique hx (readCell a b i)).trans ((congrArg (fun z:Fin n→Nat=>z ⟨i,(nLtIff _ _).mp hi⟩) he).trans (cellUnique hy (readCell e f i)).symm)
theorem codedToRaw (cert:FinSumClean.Cert) (coded:CodedInject) : RawInject := by
  intro n m hnm F G out
  apply funext
  intro i
  apply Decidable.byContradiction
  intro no
  apply tableExists (sumAppend cert) (extend F) n
  intro a ha
  apply ha
  intro b ta
  apply tableExists (sumAppend cert) (tailSum F) m
  intro c hc
  apply hc
  intro d tc
  apply tableExists (sumAppend cert) (extend G) n
  intro e he
  apply he
  intro f te
  apply tableExists (sumAppend cert) (tailSum G) m
  intro g hg
  apply hg
  intro h tg
  have output : Equal c d g h m := by
    intro j x y hj hx hy
    have ex := cellUnique hx (tc j hj)
    have ey := cellUnique hy (tg j hj)
    have hEq : tailSum F j=tailSum G j := congrArg (fun z:Fin m→Nat=>z ⟨j,(nLtIff _ _).mp hj⟩) out
    exact ex.trans (hEq.trans ey.symm)
  have input := coded a b c d e f g h n m ((nLeIff _ _).mpr hnm) (tailGraph cert F hnm ta tc) (tailGraph cert G hnm te tg) output
  have hi := (nLtIff _ _).mpr i.isLt
  exact no (input i.val (F i) (G i) hi
    (Eq.mp (congrArg (Cell a b i.val) (dif_pos i.isLt : extend F i.val=F i)) (ta i.val hi))
    (Eq.mp (congrArg (Cell e f i.val) (dif_pos i.isLt : extend G i.val=G i)) (te i.val hi)))
theorem semanticEquivalence (cert:Cert) : RawInject↔CodedInject := ⟨rawToCoded (sumCert cert),codedToRaw (sumCert cert)⟩
end Peanlib.FiniteFunctionSemantic
#print axioms Peanlib.FiniteFunctionSemantic.readCell
#print axioms Peanlib.FiniteFunctionSemantic.tailZero
#print axioms Peanlib.FiniteFunctionSemantic.tailGraph
#print axioms Peanlib.FiniteFunctionSemantic.decodeTailCell
#print axioms Peanlib.FiniteFunctionSemantic.rawToCoded
#print axioms Peanlib.FiniteFunctionSemantic.codedToRaw
#print axioms Peanlib.FiniteFunctionSemantic.semanticEquivalence
