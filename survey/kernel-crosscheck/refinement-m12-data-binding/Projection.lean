import RootBinding
import BoundStream
namespace M12Binding
open PAData Lean

inductive FrozenRow where
  | nat (n : Nat)
  | constant (name : Name) (levels : List ULevel)
  | app (f a : Nat)
  | unsupported

/-- Exact constructor-tree meaning of the already M6-bound real Frozen view.
Stock predicate is the M11 exact stock match of the structured declaration name. -/
inductive FrozenTree (src : Nat→Option FrozenRow) (stock : Name→Prop) : Nat→Tree→Prop
  | nat : src i=some (.nat lit) → FrozenTree src stock i (.nat lit)
  | constant : src i=some (.constant name []) → stock name → tagOf name=some t →
      FrozenTree src stock i (.constant t)
  | app : src i=some (.app f a) → FrozenTree src stock f x → FrozenTree src stock a y →
      FrozenTree src stock i (.app x y)

structure State where
  rows : List DataNode
  map : List (Nat × Nat)

def readTrees (s : State) : Array (Option Tree) := runTrees s.rows #[]

def Inv (src : Nat→Option FrozenRow) (stock : Name→Prop) (s : State) : Prop :=
  ∀ i j, (i,j)∈s.map → ∃ t, FrozenTree src stock i t ∧ (readTrees s)[j]?.join=some t

def publish (s : State) (i : Nat) (r : DataNode) : State :=
  ⟨s.rows++[r],(i,s.rows.length)::s.map⟩

theorem runTrees_size (rows : List DataNode) (ts : Array (Option Tree)) :
    (runTrees rows ts).size = ts.size+rows.length := by
  induction rows generalizing ts with
  | nil => simp [runTrees]
  | cons r rs ih =>
    change (runTrees rs (ts.push (treeStep ts r))).size = ts.size+(r::rs).length
    rw [ih]
    simp
    omega

theorem readTrees_size (s : State) : (readTrees s).size=s.rows.length := by
  simp [readTrees,runTrees_size]

theorem readTrees_publish (s : State) (i : Nat) (r : DataNode) :
    readTrees (publish s i r) = (readTrees s).push (treeStep (readTrees s) r) := by
  simp [readTrees,publish,runTrees,List.foldl_append]

theorem publish_sound {src stock s i r tree}
    (inv : Inv src stock s) (hsrc : FrozenTree src stock i tree)
    (hr : treeStep (readTrees s) r=some tree) :
    Inv src stock (publish s i r) := by
  intro a b hab
  simp only [publish,List.mem_cons] at hab
  rcases hab with h|h
  · have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    subst a
    subst b
    refine ⟨tree,hsrc,?_⟩
    rw [readTrees_publish,Array.getElem?_push,readTrees_size]
    simp [hr]
  · obtain ⟨v,hv,ht⟩ := inv a b h
    refine ⟨v,hv,?_⟩
    have hne : b≠(readTrees s).size := by
      intro he
      have hnone : (readTrees s)[b]?=none := Array.getElem?_eq_none (by omega)
      rw [hnone] at ht
      contradiction
    rw [readTrees_publish,Array.getElem?_push]
    simp [hne,ht]

/-- One actual projector postorder append: source node and children are fixed
Frozen observations, not an arbitrary user-supplied expression or index. -/
inductive ProjectStep (src : Nat→Option FrozenRow) (stock : Name→Prop) : State→State→Prop
  | nat : src i=some (.nat lit) →
      (∀ j, (i,j)∉s.map) → ProjectStep src stock s (publish s i (.nat lit))
  | constant : src i=some (.constant name []) → stock name → tagOf name=some t →
      (∀ j, (i,j)∉s.map) → ProjectStep src stock s (publish s i (.constant t))
  | app : src i=some (.app f a) → (f,j)∈s.map → (a,k)∈s.map →
      (∀ q, (i,q)∉s.map) → ProjectStep src stock s (publish s i (.app j k))

theorem step_projection_sound {src stock s t} (h : ProjectStep src stock s t)
    (inv : Inv src stock s) : Inv src stock t := by
  cases h with
  | nat hs _ => exact publish_sound inv (.nat hs) rfl
  | constant hs hn ht _ => exact publish_sound inv (.constant hs hn ht) rfl
  | app hs hf ha _ =>
    obtain ⟨f,hf',rf⟩ := inv _ _ hf
    obtain ⟨a,ha',ra⟩ := inv _ _ ha
    exact publish_sound inv (.app hs hf' ha') (by simp [treeStep,rf,ra])

inductive Steps (src : Nat→Option FrozenRow) (stock : Name→Prop) : State→State→Prop
  | refl : Steps src stock s s
  | more : Steps src stock s t → ProjectStep src stock t u → Steps src stock s u

theorem steps_projection_sound {src stock s t} (h : Steps src stock s t)
    (inv : Inv src stock s) : Inv src stock t := by
  induction h with
  | refl => exact inv
  | more _ step ih => exact step_projection_sound step ih

def initial : State := ⟨[],[]⟩
theorem initial_inv (src stock) : Inv src stock initial := by
  intro i j h
  simp [initial] at h

/-- Connection to the independent actual M12 parser/PA accept theorem. If the
actual selected Frozen roots map to the internal projected IDs, successful
checkBound proves exact constructor-tree identity and PA derivability of the
actual source-bound goal, not a substituted caller value. -/
theorem actual_roots_accept {src stock s parsed result g p}
    (steps : Steps src stock initial s)
    (rows : parsed.nodes=s.rows)
    (tg : (g,parsed.targetId)∈s.map)
    (pc : (p,parsed.certId)∈s.map)
    (ok : checkBound parsed=some result) :
    FrozenTree src stock g (quoteForm result.selected.roots.target) ∧
    FrozenTree src stock p (quoteProof result.selected.roots.certificate) ∧
    Peanis.accept .pa result.selected.roots.target result.selected.roots.certificate=true ∧
    Peanis.Derives .pa [] result.selected.roots.target := by
  have inv := steps_projection_sound steps (initial_inv src stock)
  obtain ⟨gt,hg,rg⟩ := inv _ _ tg
  obtain ⟨pt,hp,rp⟩ := inv _ _ pc
  obtain ⟨eg,ep,acc,der⟩ := acceptance_sound ok
  simp only [readTrees,← rows] at rg rp
  have gq := Option.some.inj (rg.symm.trans eg)
  have pq := Option.some.inj (rp.symm.trans ep)
  exact ⟨gq ▸ hg,pq ▸ hp,acc,der⟩

#print axioms publish_sound
#print axioms step_projection_sound
#print axioms steps_projection_sound
#print axioms actual_roots_accept
end M12Binding

