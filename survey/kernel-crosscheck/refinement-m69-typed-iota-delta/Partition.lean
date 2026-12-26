import BlockMeta
namespace RustInd
open Lean4Lean RustApp
set_option maxHeartbeats 8000000
def ctorName (c : CtorVal) : Name := c.cval.name

def collectCtor (ctors : List CtorVal) (used : List Name) : List Name→Option (List CtorVal × List Name)
  | []=>some ([],used)
  | n::ns=> do
    if n∈used then none else
    let c ← ctors.find? (fun x=>decide (ctorName x=n))
    let (cs,rest) ← collectCtor ctors (used++[n]) ns
    some (c::cs,rest)

theorem collect_ctor_exact (ctors : List CtorVal) (used names : List Name) (picked : List CtorVal) (final : List Name)
    (h : collectCtor ctors used names=some (picked,final)) :
    picked.map ctorName=names ∧ final=used++names ∧ (∀ c∈picked,c∈ctors) ∧
    (used.Nodup→final.Nodup) := by
  induction names generalizing used picked final with
  | nil =>
    cases h
    simp
  | cons n ns ih =>
    unfold collectCtor at h
    split at h
    · cases h
    · rename_i hn
      change ((ctors.find? (fun x=>decide (ctorName x=n))).bind fun c=>
        (collectCtor ctors (used++[n]) ns).bind fun (cs,rest)=>some (c::cs,rest))=some (picked,final) at h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨c,hc,hh⟩ := h
      rw [Option.bind_eq_some_iff] at hh
      obtain ⟨⟨cs,rest⟩,hr,hp⟩ := hh
      cases hp
      obtain ⟨hnames,hfinal,hmem,hnodup⟩ := ih _ _ _ hr
      have hcname : ctorName c=n := of_decide_eq_true (List.find?_some (p:=fun x=>decide (ctorName x=n)) hc)
      have hcmem : c∈ctors := List.mem_of_find?_eq_some hc
      refine ⟨by simp [hnames,hcname],by simpa [List.append_assoc] using hfinal,?_,?_⟩
      · intro x hx
        simp at hx
        rcases hx with rfl|hx
        · exact hcmem
        · exact hmem _ hx
      · intro hup
        apply hnodup
        simp [List.nodup_append,hup,hn]
        intro a ha he
        exact hn (he ▸ ha)

abbrev Group := IndVal × List CtorVal
def allCtorNames (types : List IndVal) : List Name := types.flatMap IndVal.ctors
def selectedCtors (groups : List Group) : List CtorVal := groups.flatMap Prod.snd

def collectBlock (ctors : List CtorVal) (used : List Name) : List IndVal→Option (List Group × List Name)
  | []=>some ([],used)
  | t::ts=>do
    let (cs,next) ← collectCtor ctors used t.ctors
    let (gs,final) ← collectBlock ctors next ts
    some ((t,cs)::gs,final)

theorem collect_block_exact (ctors : List CtorVal) (used : List Name) (types : List IndVal)
    (groups : List Group) (final : List Name) (h : collectBlock ctors used types=some (groups,final)) :
    groups.map Prod.fst=types ∧ (selectedCtors groups).map ctorName=allCtorNames types ∧
    final=used++allCtorNames types ∧ (∀ c∈selectedCtors groups,c∈ctors) ∧
    (used.Nodup→final.Nodup) := by
  induction types generalizing used groups final with
  | nil => cases h;simp [selectedCtors,allCtorNames]
  | cons t ts ih =>
    unfold collectBlock at h
    change ((collectCtor ctors used t.ctors).bind fun (cs,next)=>
      (collectBlock ctors next ts).bind fun (gs,fin)=>some ((t,cs)::gs,fin))=some (groups,final) at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨⟨cs,next⟩,ha,hh⟩ := h
    rw [Option.bind_eq_some_iff] at hh
    obtain ⟨⟨gs,fin⟩,hb,hc⟩ := hh
    cases hc
    obtain ⟨hc1,hc2,hc3,hc4⟩ := collect_ctor_exact _ _ _ _ _ ha
    obtain ⟨hg1,hg2,hg3,hg4,hg5⟩ := ih _ _ _ hb
    refine ⟨by simp [hg1],?_,?_,?_,fun hn=>hg5 (hc4 hn)⟩
    · simp [selectedCtors,allCtorNames,hc1]
      simpa [selectedCtors,allCtorNames] using hg2
    · rw [hc2] at hg3
      simpa [allCtorNames,List.append_assoc] using hg3
    · intro c hc
      have hm : c∈cs ∨ c∈selectedCtors gs := by simpa [selectedCtors] using hc
      exact hm.elim (hc3 _) (hg4 _)

def CtorUnique (ctors : List CtorVal) : Prop :=
  ∀ c∈ctors,∀ d∈ctors,ctorName c=ctorName d→c=d

/-- Source check_inductive_block's name-to-constructor partition. A marked
name corresponds to a marked original index when original names are unique.
This model rejects duplicates and missing/unassigned entries before any
inductive-generation theorem is used. -/
def sourcePartition (types : List IndVal) (ctors : List CtorVal) : Option (List Group) := do
  if parseApp ExactInd.blockRust IndGrammar.blockRust then
    if types.isEmpty then none else
    let (gs,used) ← collectBlock ctors [] types
    if ctors.all (fun c=>used.contains (ctorName c)) then some gs else none
  else none

theorem source_partition_sound (ctors : List CtorVal) (types : List IndVal) (groups : List Group)
    (unique : CtorUnique ctors) (h : sourcePartition types ctors=some groups) :
    types≠[] ∧ groups.map Prod.fst=types ∧ (selectedCtors groups).map ctorName=allCtorNames types ∧
    (allCtorNames types).Nodup ∧ (∀ c,c∈selectedCtors groups↔c∈ctors) := by
  unfold sourcePartition at h
  rw [source_block] at h
  simp only [↓reduceIte] at h
  split at h
  · cases h
  · rename_i hn
    change ((collectBlock ctors [] types).bind fun (gs,used)=>
      if ctors.all (fun c=>used.contains (ctorName c)) then some gs else none)=some groups at h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨⟨gs,used⟩,hg,hh⟩ := h
    by_cases hu : ctors.all (fun c=>used.contains (ctorName c))=true
    · simp only [hu] at hh
      simp at hh
      cases hh
      obtain ⟨ht,hcs,hused,hsub,hnd⟩ := collect_block_exact _ _ _ _ _ hg
      simp only [List.nil_append] at hused
      subst used
      refine ⟨by simpa using hn,ht,hcs,hnd (by simp),fun c=>⟨hsub c,?_⟩⟩
      intro hc
      have hname : ctorName c∈allCtorNames types := by simpa [List.all_eq_true] using (List.all_eq_true.mp hu c hc)
      rw [←hcs] at hname
      obtain ⟨d,hd,hnames⟩ := List.mem_map.mp hname
      have heq := unique d (hsub d hd) c hc hnames
      exact heq ▸ hd
    · simp only [hu] at hh
      simp at hh

#print axioms collect_ctor_exact
#print axioms collect_block_exact
#print axioms source_partition_sound
end RustInd
