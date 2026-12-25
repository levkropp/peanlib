import Partition
namespace FixedBaseline

def allNames (bs : List Block) : List NameId := bs.flatMap Block.names

theorem plan_global_unique {m t p s bs cs} (h : ValidPlan m t p s bs cs)
    (hp : p.Nodup) : (allNames bs ++ p).Nodup := by
  induction h with
  | nil => simpa [allNames] using hp
  | @cons p b s c bs cs sh same ch tail ih =>
    have bb : (b.names++p).Nodup := List.nodup_append.mpr
      ⟨sh.2.2.1,hp,by intro a ha z hz e; subst z; exact sh.2.2.2.1 a ha hz⟩
    have rest := ih bb
    obtain ⟨hr,_,cross⟩ := List.nodup_append.mp rest
    have restp : (allNames bs ++ p).Nodup := List.nodup_append.mpr
      ⟨hr,hp,by intro a ha z hz; exact cross a ha z (List.mem_append.mpr (Or.inr hz))⟩
    rw [allNames,List.flatMap_cons,←allNames,List.append_assoc]
    exact List.nodup_append.mpr ⟨sh.2.2.1,restp,by
      intro a ha z hz e
      subst z
      rcases List.mem_append.mp hz with h|h
      · exact cross a h a (List.mem_append.mpr (Or.inl ha)) rfl
      · exact sh.2.2.2.1 a ha h⟩

theorem global_target_unique {m t bs cs} (h : ValidPlan m t [] [] bs cs)
    (ht : t∈allNames bs) : (allNames bs).count t=1 := by
  have hn : (allNames bs).Nodup := by simpa using plan_global_unique h (by simp)
  simp [hn.count,ht]

theorem shape_at {m t p s bs cs} (h : ValidPlan m t p s bs cs) (i : Nat) (b : Block)
    (hi : bs[i]?=some b) : shape t ((bs.take i).reverse.flatMap Block.names ++ p) b := by
  induction h generalizing i with
  | nil => simp at hi
  | @cons p x s c xs cs sh same ch tail ih =>
    cases i with
    | zero =>
      simp at hi
      subst b
      simpa using sh
    | succ i =>
      have hi' : xs[i]?=some b := by simpa using hi
      have q := ih i hi'
      simpa [List.take_succ_cons,List.reverse_cons,List.flatMap_append,List.append_assoc] using q

theorem all_external_precede {m t bs cs} (h : ValidPlan m t [] [] bs cs)
    (i : Nat) (b : Block) (hi : bs[i]?=some b) :
    ∀ n∈b.external, ∃ prior∈bs.take i, n∈prior.names := by
  intro n hn
  have sh := shape_at h i b hi
  have hm := sh.2.2.2.2.1 n hn
  simp [List.mem_flatMap] at hm
  exact hm

theorem target_class_at {m t p s bs cs} (h : ValidPlan m t p s bs cs)
    (ht : t∈allNames bs) :
    ∃ (i : Nat) (b : Block), bs[i]?=some b ∧ cs[i]?=some .newConst ∧ b.names=[t] := by
  induction h with
  | nil => simp [allNames] at ht
  | @cons p b s c bs cs sh same ch tail ih =>
    have hh : t∈b.names ++ allNames bs := by simpa [allNames] using ht
    rcases List.mem_append.mp hh with a|a
    · have hc := target_never_matched ch sh a
      subst c
      exact ⟨0,b,rfl,rfl,(sh.2.2.2.2.2.2.2 a).2⟩
    · obtain ⟨i,x,hx,hc,hn⟩ := ih a
      exact ⟨i+1,x,by simpa using hx,by simpa using hc,hn⟩

/-- Explicit sequential checker contract: an unmatched declaration block never
enters the published set without its own independent verifier result. -/
inductive Executed (newVerified : Block→Prop) : List Block → List Class → Prop
  | nil : Executed newVerified [] []
  | matched : Executed newVerified bs cs → Executed newVerified (b::bs) (.matched::cs)
  | newConst : newVerified b → Executed newVerified bs cs →
      Executed newVerified (b::bs) (.newConst::cs)
  | newInductive : newVerified b → Executed newVerified bs cs →
      Executed newVerified (b::bs) (.newInductive::cs)

theorem executed_new_checked {v bs cs} (h : Executed v bs cs)
    (i : Nat) (b : Block) (c : Class) (hb : bs[i]?=some b) (hc : cs[i]?=some c)
    (hn : c≠.matched) : v b := by
  induction h generalizing i with
  | nil => simp at hb
  | matched tail ih =>
    cases i with
    | zero => simp at hc; exact False.elim (hn hc.symm)
    | succ i => exact ih i (by simpa using hb) (by simpa using hc)
  | newConst hv tail ih =>
    cases i with
    | zero => simp at hb; subst b; exact hv
    | succ i => exact ih i (by simpa using hb) (by simpa using hc)
  | newInductive hv tail ih =>
    cases i with
    | zero => simp at hb; subst b; exact hv
    | succ i => exact ih i (by simpa using hb) (by simpa using hc)

theorem executed_target_checked {m t bs cs v} (plan : ValidPlan m t [] [] bs cs)
    (ex : Executed v bs cs) (ht : t∈allNames bs) :
    ∃ b∈bs, b.names=[t] ∧ v b := by
  obtain ⟨i,b,hb,hc,hn⟩ := target_class_at plan ht
  exact ⟨b,List.mem_iff_getElem?.mpr ⟨i,hb⟩,hn,executed_new_checked ex i b _ hb hc (by decide)⟩

#print axioms plan_global_unique
#print axioms global_target_unique
#print axioms all_external_precede
#print axioms executed_target_checked
end FixedBaseline

