import Bridge
import Theorems
namespace RustNorm
open KernelLevels RustCheck RustConst RustTypedReadback RustScope RustLevelFlags SleanMetadata Lean4Lean
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem source_const_eq_branch : parseCommented ExactNorm.constBranchRust NormGrammar.constBranchRust=true := by rfl

def ReadEq (db : Db) (a b : Nat) : Prop :=
  ∃ x y,TableLookup db.levels a=some x ∧ TableLookup db.levels b=some y ∧ SemEq x.tree y.tree

def compareList (sorter : Sorter) (db : Db) (m : EqMemo) : List Nat→List Nat→Option (EqMemo×Bool)
  | [],[] => some (m,true)
  | a::as,b::bs => do
    let (next,r) ← levelCompare sorter db m a b
    if r then compareList sorter db next as bs else some (next,false)
  | _,_ => some (m,false)

theorem compare_list_sound (sorter : Sorter) (db : Db) (m next : EqMemo) (as bs : List Nat) (r : Bool)
    (v : EqMemoValid db m) (h : compareList sorter db m as bs=some (next,r)) :
    EqMemoValid db next ∧ (r=true→List.Forall₂ (ReadEq db) as bs) := by
  induction as generalizing m bs next r with
  | nil =>
    cases bs <;> simp [compareList] at h
    · obtain ⟨he,hr⟩ := h
      subst next;subst r
      exact ⟨v,fun _=>.nil⟩
    · obtain ⟨he,hr⟩ := h
      subst next;subst r
      exact ⟨v,by intro hh;cases hh⟩
  | cons a as ih =>
    cases bs with
    | nil =>
      simp [compareList] at h
      obtain ⟨he,hr⟩ := h
      subst next;subst r
      exact ⟨v,by intro hh;cases hh⟩
    | cons b bs =>
      change ((levelCompare sorter db m a b).bind fun pr=>
        if pr.2 then compareList sorter db pr.1 as bs else some (pr.1,false))=some (next,r) at h
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨⟨mid,flag⟩,hm,hh⟩ := h
      have hv := level_compare_sound _ _ _ _ _ _ _ v hm
      split at hh
      · rename_i htrue
        obtain ⟨hf,hs⟩ := ih mid next bs r hv.1 hh
        exact ⟨hf,fun hr=>.cons (hv.2 htrue) (hs hr)⟩
      · cases hh
        exact ⟨hv.1,by intro he;cases he⟩

theorem resolve_pair (db : Db) (as bs : List Nat) (xs ys : List LevelRow)
    (ha : resolveList db.levels as=some xs) (hb : resolveList db.levels bs=some ys)
    (h : List.Forall₂ (ReadEq db) as bs) :
    List.Forall₂ SemEq (xs.map LevelRow.tree) (ys.map LevelRow.tree) := by
  induction h generalizing xs ys with
  | nil =>
    simp [resolveList] at ha hb
    subst xs;subst ys;exact .nil
  | @cons a b as bs hab ht ih =>
    simp [resolveList,Option.bind_eq_some_iff] at ha hb
    obtain ⟨x,hx,xs,htx,hex⟩ := ha
    obtain ⟨y,hy,ys,hty,hey⟩ := hb
    subst hex;subst hey
    obtain ⟨x',y',hx',hy',he⟩ := hab
    have ex := Option.some.inj (hx'.symm.trans hx)
    have ey := Option.some.inj (hy'.symm.trans hy)
    subst x';subst y'
    exact .cons he (ih xs ys htx hty)

theorem semantic_list_refl (ls : List Level) : List.Forall₂ SemEq ls ls := by
  induction ls with
  | nil=>exact .nil
  | cons l ls ih=>exact .cons (fun _=>rfl) ih

def listCompare (sorter : Sorter) (db : Db) (m : EqMemo) (a b : Nat) (as bs : List Nat) : Option (EqMemo×Bool) := do
  let x ← args db a as
  let y ← args db b bs
  if a=b then some (m,true) else
  if x.trees.length=y.trees.length then compareList sorter db m as bs else some (m,false)

theorem list_compare_sound (sorter : Sorter) (db : Db) (m next : EqMemo) (a b : Nat)
    (as bs : List Nat) (r : Bool) (v : EqMemoValid db m)
    (h : listCompare sorter db m a b as bs=some (next,r)) :
    EqMemoValid db next ∧ (r=true→∃ x y,TableLookup db.lists a=some x ∧ TableLookup db.lists b=some y ∧
      List.Forall₂ SemEq x.trees y.trees) := by
  change ((args db a as).bind fun x=>(args db b bs).bind fun y=>
    if a=b then some (m,true) else if x.trees.length=y.trees.length then
    compareList sorter db m as bs else some (m,false))=some (next,r) at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨x,hx,y,hy,hh⟩ := h
  obtain ⟨lx,rx,hxr,hxe⟩ := args_exact _ _ _ _ hx
  obtain ⟨ly,ry,hyr,hye⟩ := args_exact _ _ _ _ hy
  split at hh
  · rename_i eq
    subst b
    cases hh
    have he := Option.some.inj (lx.symm.trans ly)
    subst y
    exact ⟨v,fun _=>⟨x,x,lx,lx,semantic_list_refl _⟩⟩
  · split at hh
    · obtain ⟨hv,hr⟩ := compare_list_sound _ _ _ _ _ _ _ v hh
      refine ⟨hv,fun rtrue=>⟨x,y,lx,ly,?_⟩⟩
      rw [hxe,hye]
      exact resolve_pair _ _ _ _ _ hxr hyr (hr rtrue)
    · cases hh
      exact ⟨v,by intro hh;cases hh⟩

theorem semantic_list_translate (ps : List Nat) (as bs : List Level) (xs ys : List VLevel)
    (ha : as.mapM (translate ps)=some xs) (hb : bs.mapM (translate ps)=some ys) (h : List.Forall₂ SemEq as bs) :
    List.Forall₂ (fun a b=>a≈b) xs ys := by
  induction h generalizing xs ys with
  | nil => simp at ha hb;subst xs;subst ys;exact .nil
  | @cons a b as bs hab ht ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ha hb
    obtain ⟨x,hx,xs,htx,hex⟩ := ha
    obtain ⟨y,hy,ys,hty,hey⟩ := hb
    subst hex;subst hey
    exact .cons (semantic_translation _ _ _ _ _ hx hy hab) (ih xs ys htx hty)

theorem translated_list_wf (ps : List Nat) (ls : List Level) (vs : List VLevel)
    (h : ls.mapM (translate ps)=some vs) : ∀ v∈vs,v.WF ps.length := by
  induction ls generalizing vs with
  | nil => simp at h;subst vs;simp
  | cons l ls ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at h
    obtain ⟨v,hv,vs,ht,he⟩ := h
    subst he
    intro a ha
    simp at ha
    rcases ha with rfl|ha
    · exact translated_wf _ _ _ hv
    · exact ih _ ht _ ha

/-- The actual direct Const-vs-Const acceptance branch, under exact
authenticated constant signature and prior verified typing context, is a
Lean4Lean constDF judgment when the actual level-list check accepts. -/
theorem actual_const_eq_typed (sorter : Sorter) (db : Db) (m next : EqMemo) (a b : Nat)
    (as bs : List Nat) (xs ys : LevelListRow) (ps : List Nat) (us vs : List VLevel)
    (name : Lean.Name) (ci : VConstant) (env : VEnv) (g : List VExpr)
    (reach : EqReach sorter db m) (ha : TableLookup db.lists a=some xs) (hb : TableLookup db.lists b=some ys)
    (hu : xs.trees.mapM (translate ps)=some us) (hv : ys.trees.mapM (translate ps)=some vs)
    (hc : env.constants name=some ci) (arity : us.length=ci.uvars)
    (h : listCompare sorter db m a b as bs=some (next,true)) :
    env.IsDefEq ps.length g (.const name us) (.const name vs) (ci.type.instL us) := by
  have hh := list_compare_sound _ _ _ _ _ _ _ _ _ (reach_eq_valid _ _ reach) h
  obtain ⟨x,y,hx,hy,he⟩ := hh.2 rfl
  have ex := Option.some.inj (hx.symm.trans ha)
  have ey := Option.some.inj (hy.symm.trans hb)
  subst x;subst y
  exact .constDF hc (translated_list_wf _ _ _ hu) (translated_list_wf _ _ _ hv) arity
    (semantic_list_translate _ _ _ _ _ hu hv he)

#print axioms source_const_eq_branch
#print axioms compare_list_sound
#print axioms resolve_pair
#print axioms semantic_list_refl
#print axioms list_compare_sound
#print axioms semantic_list_translate
#print axioms translated_list_wf
#print axioms actual_const_eq_typed
end RustNorm
