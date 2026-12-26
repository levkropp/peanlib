import FinTableBase
import Mathlib.Data.Finset.Card
namespace Peanlib.SmallFinsetCard
open Peanlib.FinTableBase
abbrev StepLaw := ∀ n b k:Nat,NLe n b→NLe k 1→NLe (n+k) (b+1)
abbrev CutLaw := ∀ a b:Nat,NPair (NLe a (b+1)→((a=b+1→False)→NLe a b)) (((a=b+1→False)→NLe a b)→NLe a (b+1))
abbrev Cert := NPair StepLaw CutLaw
theorem stepLaw (c:Cert) : StepLaw := fun n b k h g no=>c (fun f _=>f n b k h g no)
theorem cutLaw (c:Cert) : CutLaw := fun a b no=>c (fun _ f=>f a b no)
theorem step (c:Cert) (n b k:Nat) (h:n≤b) (g:k≤1) : n+k≤b+1 :=
  (nLeIff _ _).mp (stepLaw c n b k ((nLeIff _ _).mpr h) ((nLeIff _ _).mpr g))
theorem cut (c:Cert) (n b:Nat) (h:n≤b+1) : n=b+1 ∨ n≤b := by
  by_cases e:n=b+1
  · exact Or.inl e
  · exact Or.inr ((nLeIff _ _).mp (fun no=>cutLaw c n b (fun f _=>f ((nLeIff _ _).mpr h) e no)))

theorem insertBound (c:Cert) {α:Type u} [DecidableEq α] (a:α) (l:List α) (b:Nat) (h:l.length≤b) : (l.insert a).length≤b+1 := by
  unfold List.insert
  by_cases he:l.contains a=true
  · rw [if_pos he]
    exact step c l.length b 0 h (Nat.zero_le 1)
  · rw [if_neg he]
    exact step c l.length b 1 h (Nat.le_refl 1)

def pair {α:Type u} [DecidableEq α] (a b:α) : List α := ([b]:List α).insert a
def tri {α:Type u} [DecidableEq α] (a b c:α) := (pair b c).insert a
def quad {α:Type u} [DecidableEq α] (a b c d:α) := (tri b c d).insert a
def quint {α:Type u} [DecidableEq α] (a b c d e:α) := (quad b c d e).insert a
def sext {α:Type u} [DecidableEq α] (a b c d e f:α) := (quint b c d e f).insert a

theorem pairBound (c:Cert) {α:Type u} [DecidableEq α] (a b:α) : (pair a b).length≤2 := insertBound c a [b] 1 (Nat.le_refl 1)
theorem triBound (c:Cert) {α:Type u} [DecidableEq α] (a b d:α) : (tri a b d).length≤3 := insertBound c a (pair b d) 2 (pairBound c b d)
theorem quadBound (c:Cert) {α:Type u} [DecidableEq α] (a b d e:α) : (quad a b d e).length≤4 := insertBound c a (tri b d e) 3 (triBound c b d e)
theorem quintBound (c:Cert) {α:Type u} [DecidableEq α] (a b d e f:α) : (quint a b d e f).length≤5 := insertBound c a (quad b d e f) 4 (quadBound c b d e f)
theorem sextBound (c:Cert) {α:Type u} [DecidableEq α] (a b d e f g:α) : (sext a b d e f g).length≤6 := insertBound c a (quint b d e f g) 5 (quintBound c b d e f g)

theorem pairSame {α:Type u} [DecidableEq α] {a b:α} (e:a=b) : pair a b=[b] := by
  unfold pair List.insert
  apply if_pos
  change (decide (a=b)||false)=true
  rw [decide_eq_true e]
  rfl

theorem pairDiff {α:Type u} [DecidableEq α] {a b:α} (e:a≠b) : pair a b=[a,b] := by
  unfold pair List.insert
  apply if_neg
  change ¬(decide (a=b)||false)=true
  rw [decide_eq_false e]
  exact Bool.noConfusion

theorem pairOneTwo (c:Cert) {α:Type u} [DecidableEq α] (a b:α) : (pair a b).length=1 ∨ (pair a b).length=2 := by
  cases cut c (pair a b).length 1 (pairBound c a b) with
  | inl e=>exact Or.inr e
  | inr h=>
    apply Or.inl
    have hl:1≤(pair a b).length := by
      by_cases e:a=b
      · rw [pairSame e];exact Nat.le_refl 1
      · rw [pairDiff e];exact Nat.le_succ 1
    exact Nat.le_antisymm h hl

theorem pairTwo (c:Cert) {α:Type u} [DecidableEq α] (a b:α) : (pair a b).length=2↔a≠b := by
  constructor
  · intro h e;rw [pairSame e] at h;exact Nat.noConfusion (Nat.succ.inj h)
  · intro h
    cases pairOneTwo c a b with
    | inr h'=>exact h'
    | inl h'=>rw [pairDiff h] at h';exact False.elim (Nat.noConfusion (Nat.succ.inj h'))

theorem triEq (c:Cert) {α:Type u} [DecidableEq α] (a b d:α) : (tri a b d).length=3↔a≠b ∧ a≠d ∧ b≠d := by
  constructor
  · intro h
    have bd:b≠d := fun e=>by
      have hb:(pair b d).length≤1 := by rw [pairSame e];exact Nat.le_refl 1
      have he:=insertBound c a (pair b d) 1 hb
      change (tri a b d).length≤2 at he
      rw [h] at he
      exact Nat.not_succ_le_self 2 he
    have ab:a≠b := fun e=>by
      have he:([b,d]:List α).contains a=true := by
        change (decide (a=b)||(decide (a=d)||false))=true
        rw [decide_eq_true e];rfl
      unfold tri at h;rw [pairDiff bd,List.insert,if_pos he] at h;exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))
    have ad:a≠d := fun e=>by
      have he:([b,d]:List α).contains a=true := by
        change (decide (a=b)||(decide (a=d)||false))=true
        rw [decide_eq_false ab,decide_eq_true e];rfl
      unfold tri at h;rw [pairDiff bd,List.insert,if_pos he] at h;exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj h))
    exact ⟨ab,ad,bd⟩
  · intro h
    obtain ⟨ab,ad,bd⟩:=h
    have he:¬([b,d]:List α).contains a=true := by
      change ¬(decide (a=b)||(decide (a=d)||false))=true
      rw [decide_eq_false ab,decide_eq_false ad]
      exact Bool.noConfusion
    unfold tri;rw [pairDiff bd,List.insert,if_neg he];rfl
end Peanlib.SmallFinsetCard
#print axioms Peanlib.SmallFinsetCard.stepLaw
#print axioms Peanlib.SmallFinsetCard.cutLaw
#print axioms Peanlib.SmallFinsetCard.step
#print axioms Peanlib.SmallFinsetCard.cut
#print axioms Peanlib.SmallFinsetCard.insertBound
#print axioms Peanlib.SmallFinsetCard.pair
#print axioms Peanlib.SmallFinsetCard.tri
#print axioms Peanlib.SmallFinsetCard.quad
#print axioms Peanlib.SmallFinsetCard.quint
#print axioms Peanlib.SmallFinsetCard.sext
#print axioms Peanlib.SmallFinsetCard.pairBound
#print axioms Peanlib.SmallFinsetCard.triBound
#print axioms Peanlib.SmallFinsetCard.quadBound
#print axioms Peanlib.SmallFinsetCard.quintBound
#print axioms Peanlib.SmallFinsetCard.sextBound
#print axioms Peanlib.SmallFinsetCard.pairSame
#print axioms Peanlib.SmallFinsetCard.pairDiff
#print axioms Peanlib.SmallFinsetCard.pairOneTwo
#print axioms Peanlib.SmallFinsetCard.pairTwo
#print axioms Peanlib.SmallFinsetCard.triEq