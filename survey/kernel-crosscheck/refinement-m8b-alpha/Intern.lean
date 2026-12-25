import Dag
namespace BinderAlpha

inductive InternStep : List Desc → Desc → Nat → List Desc → Prop
  | existing : g[i]?=some d → InternStep g d i g
  | insert : (∀ (i : Nat), g[i]? ≠ some d) → InternStep g d g.length (g++[d])

theorem InternStep.readback {g d i h} (s : InternStep g d i h) : h[i]?=some d := by
  cases s with
  | existing e => exact e
  | insert => simp

theorem InternStep.preserve {g d i h} (s : InternStep g d i h) (j : Nat) (x : Desc)
    (e : g[j]?=some x) : h[j]?=some x := by
  cases s with
  | existing => exact e
  | insert =>
    have hj : j < g.length := List.getElem?_eq_some_iff.mp e |>.1
    simp [List.getElem?_append_left hj,e]

theorem InternStep.unique {g d i h} (s : InternStep g d i h)
    (u : UniqueDesc g) : UniqueDesc h := by
  cases s with
  | existing => exact u
  | insert absent =>
    intro a b x ha hb
    by_cases h1 : a<g.length
    · rw [List.getElem?_append_left h1] at ha
      by_cases h2 : b<g.length
      · rw [List.getElem?_append_left h2] at hb
        exact u a b x ha hb
      · have bnd : b < (g++[d]).length := (List.getElem?_eq_some_iff.mp hb).1
        have hb' : b=g.length := by simp at bnd; omega
        subst b
        simp at hb
        subst x
        exact False.elim (absent a ha)
    · have and : a < (g++[d]).length := (List.getElem?_eq_some_iff.mp ha).1
      have ha' : a=g.length := by simp at and; omega
      subst a
      simp at ha
      subst x
      by_cases h2 : b<g.length
      · rw [List.getElem?_append_left h2] at hb
        exact False.elim (absent b hb)
      · have bnd : b < (g++[d]).length := (List.getElem?_eq_some_iff.mp hb).1
        simp at bnd
        omega

mutual
theorem Denotes.preserve {g d i h j t} (s : InternStep g d i h) (r : Denotes g j t) : Denotes h j t := by
  cases r with
  | node e cs => exact .node (s.preserve _ _ e) (DenotesChildren.preserve s cs)
termination_by sizeOf t

theorem DenotesChildren.preserve {g d i h is ts} (s : InternStep g d i h) (r : DenotesChildren g is ts) :
    DenotesChildren h is ts := by
  cases r with
  | nil => exact .nil
  | cons hd tl => exact .cons (Denotes.preserve s hd) (DenotesChildren.preserve s tl)
termination_by sizeOf ts
end

theorem InternStep.publishesNode {g d i h label cs ts} (s : InternStep g d i h)
    (hd : d=⟨label,cs⟩) (r : DenotesChildren g cs ts) : Denotes h i (.node label ts) := by
  subst d
  exact .node s.readback (r.preserve s)

#print axioms InternStep.unique
#print axioms InternStep.publishesNode
end BinderAlpha

