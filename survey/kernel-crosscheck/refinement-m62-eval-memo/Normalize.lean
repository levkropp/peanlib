import Substitution
import ExactNorm
import NormGrammar
namespace RustNorm
open KernelLevels RustConst
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem source_offset : parseCommented ExactNorm.offsetRust NormGrammar.offsetRust=true := by rfl
theorem source_explicit : parseCommented ExactNorm.explicitRust NormGrammar.explicitRust=true := by rfl
theorem source_depth : parseCommented ExactNorm.depthRust NormGrammar.depthRust=true := by rfl
theorem source_succ : parseCommented ExactNorm.succRust NormGrammar.succRust=true := by rfl
theorem source_max : parseCommented ExactNorm.maxRust NormGrammar.maxRust=true := by rfl
theorem source_imax : parseCommented ExactNorm.imaxRust NormGrammar.imaxRust=true := by rfl
theorem source_order : parseCommented ExactNorm.orderRust NormGrammar.orderRust=true := by rfl
theorem source_push : parseCommented ExactNorm.pushRust NormGrammar.pushRust=true := by rfl
theorem source_mk_list : parseCommented ExactNorm.mkListRust NormGrammar.mkListRust=true := by rfl
theorem source_norm : parseCommented ExactNorm.normalizeRust NormGrammar.normalizeRust=true := by rfl
theorem source_level_equiv : parseCommented ExactNorm.levelEqRust NormGrammar.levelEqRust=true := by rfl
theorem source_cache_equiv : parseCommented ExactNorm.cacheEqRust NormGrammar.cacheEqRust=true := by rfl
theorem source_list_equiv : parseCommented ExactNorm.listEqRust NormGrammar.listEqRust=true := by rfl
theorem source_quick : parseCommented ExactNorm.quickRust NormGrammar.quickRust=true := by rfl

/-- Normalization semantic soundness does not require a canonical name order.
Only explicit numerals discarded by the first loops must have nondecreasing
offsets. Nonexplicit ordering and adjacent same-base merges preserve maxima. -/
def ExplicitLE (a b : Level) : Prop :=
  isExplicit a=true→isExplicit b=true→(toOffset a).2≤(toOffset b).2

theorem top_from_explicit_any (ρ : Values) (x : Level) (xs : List Level) (hx : isExplicit x=true)
    (h : (x::xs).Pairwise ExplicitLE) : top ρ (fromExplicit x xs)=top ρ (x::xs) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have hxy := (List.pairwise_cons.1 h).1 y (by simp)
    have hv := eval_explicit ρ hx
    simp only [fromExplicit]
    split
    · rename_i hy
      rw [ih y hy (List.pairwise_cons.1 h).2]
      have hle := hxy hx hy
      have hw := eval_explicit ρ hy
      simp only [top_cons,hv,hw,explicitDepth]
      omega
    · split
      · rename_i ha
        obtain ⟨a,ha,hk⟩ := List.any_eq_true.1 ha
        have h1 := le_top ρ ha
        have h2 := offset_le ρ a
        have h3 := of_decide_eq_true hk
        rw [top_cons ρ x]
        simp only [explicitDepth] at hv
        omega
      · rfl

theorem top_from_first_any (ρ : Values) (xs : List Level) (h : xs.Pairwise ExplicitLE) :
    top ρ (fromFirst xs)=top ρ xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    simp only [fromFirst]
    split
    · exact top_from_explicit_any ρ x xs (by assumption) h
    · rfl

structure Sorter where
  run : List Level→List Level
  perm : ∀ xs,(run xs).Perm xs
  explicit_order : ∀ xs,(run xs).Pairwise ExplicitLE

theorem explicit_order_of_sorted (xs : List Level) : (sorted xs).Pairwise ExplicitLE := by
  have h := sorted_pairwise xs
  exact List.Pairwise.imp (fun {a b} hab => by
    intro ha hb
    by_cases hh : (toOffset b).2 < (toOffset a).2
    · have lt := (isNormLt_same (a:=b) (b:=a) (by rw [isExplicit_base hb,isExplicit_base ha])).2 hh
      simp [notAfter,lt] at hab
    · omega) h

def canonicalSorter : Sorter := ⟨sorted,sorted_perm,explicit_order_of_sorted⟩

/-- Exact mathematical normalized value flow of the parsed source loops. The
sort operation may use any permutation satisfying explicit numeral order;
this generality separates source name ranking and stdlib sort implementation
from the logical semantic proof. -/
def normalizeWith (s : Sorter) (l : Level) : Level :=
  match _h : (toOffset l).1 with
  | .succ _ | .zero | .param _ | .mvar _ => l
  | .imax a b => succN (mkIMaxSimp (normalizeWith s a) (normalizeWith s b)) (toOffset l).2
  | .max a b =>
    let args := (maxArgs (.max a b)).attach.flatMap fun x=>maxArgs (normalizeWith s x.1)
    mkMaxList ((merged (fromFirst (s.run args))).map (succN · (toOffset l).2))
termination_by sizeOf l
decreasing_by
  · have := sizeOf_toOffset l 0; simp only [_h, Level.imax.sizeOf_spec] at this; omega
  · have := sizeOf_toOffset l 0; simp only [_h, Level.imax.sizeOf_spec] at this; omega
  · have := sizeOf_toOffset l 0; have := sizeOf_maxArgs_max x.2; simp only [_h] at *; omega

def argsWith (s : Sorter) (a b : Level) : List Level :=
  (maxArgs (.max a b)).attach.flatMap fun x=>maxArgs (normalizeWith s x.1)
theorem normalize_with_eq (s : Sorter) (l : Level) :
    normalizeWith s l = match (toOffset l).1 with
    | .succ _ | .zero | .param _ | .mvar _ => l
    | .imax a b => succN (mkIMaxSimp (normalizeWith s a) (normalizeWith s b)) (toOffset l).2
    | .max a b => mkMaxList ((merged (fromFirst (s.run (argsWith s a b)))).map (succN · (toOffset l).2)) := by
  rw [normalizeWith]
  split <;> rename_i h <;> rw [h]
  rfl

theorem args_with_ne_nil (s : Sorter) (a b : Level) : argsWith s a b≠[] := by
  have h := length_flatMap_ge (maxArgs (.max a b)).attach (fun x=>maxArgs (normalizeWith s x.1)) fun x _=>length_maxArgs _
  have h1 := length_maxArgs a
  have h2 := length_maxArgs b
  simp only [List.length_attach,maxArgs,List.length_append] at h
  intro he
  unfold argsWith at he
  simp only [maxArgs] at he
  rw [he] at h
  simp only [List.length_nil] at h
  omega

theorem sorter_ne_nil (s : Sorter) (xs : List Level) (h : xs≠[]) : s.run xs≠[] := by
  intro he
  have hp := s.perm xs
  rw [he] at hp
  exact h hp.symm.eq_nil

theorem normalize_with_sound (s : Sorter) (ρ : Values) (l : Level) :
    (normalizeWith s l).eval ρ=l.eval ρ := by
  have hs := sizeOf_toOffset l 0
  have hv := eval_eq ρ l
  rw [normalize_with_eq]
  split
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i a b h
    rw [h] at hs hv
    rw [eval_succN,eval_mkIMaxSimp,hv]
    simp only [Level.eval,normalize_with_sound s ρ a,normalize_with_sound s ρ b]
  · rename_i a b h
    rw [h] at hs hv
    have hne := fromFirst_ne_nil (sorter_ne_nil s _ (args_with_ne_nil s a b))
    rw [eval_mkMaxList ρ (by simp [merged_ne_nil hne]),top_succN ρ _ (merged_ne_nil hne),
      top_merged,top_from_first_any ρ _ (s.explicit_order _),top_perm ρ (s.perm _),hv]
    have h1 := top_flatMap ρ (maxArgs (.max a b)).attach (fun x=>maxArgs (normalizeWith s x.1)) (·.1) fun x _ => by
      rw [top_maxArgs,normalize_with_sound s ρ x.1]
    rw [List.attach_map_subtype_val,top_maxArgs] at h1
    simp only [argsWith,h1]
termination_by sizeOf l
decreasing_by
  all_goals have _hs := sizeOf_toOffset l 0; simp_all only [Level.imax.sizeOf_spec]
  · omega
  · omega
  · have := sizeOf_maxArgs_max x.2; omega

def equivWith (s : Sorter) (a b : Level) : Bool :=
  a==b || normalizeWith s a==normalizeWith s b

theorem equiv_with_sound (s : Sorter) (a b : Level) (h : equivWith s a b=true) :
    ∀ ρ,a.eval ρ=b.eval ρ := by
  intro ρ
  simp only [equivWith,Bool.or_eq_true,beq_iff_eq] at h
  rcases h with rfl|hn
  · rfl
  · rw [←normalize_with_sound s ρ a,hn,normalize_with_sound]

#print axioms source_offset
#print axioms source_explicit
#print axioms source_depth
#print axioms source_succ
#print axioms source_max
#print axioms source_imax
#print axioms source_order
#print axioms source_push
#print axioms source_mk_list
#print axioms source_norm
#print axioms source_level_equiv
#print axioms source_cache_equiv
#print axioms source_list_equiv
#print axioms source_quick
#print axioms top_from_explicit_any
#print axioms top_from_first_any
#print axioms explicit_order_of_sorted
#print axioms normalize_with_eq
#print axioms args_with_ne_nil
#print axioms sorter_ne_nil
#print axioms normalize_with_sound
#print axioms equiv_with_sound
end RustNorm
