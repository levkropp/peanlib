import Arithmetic
import Mathlib.Computability.Partrec
namespace Peanlib.Rfind
set_option maxHeartbeats 0
set_option maxRecDepth 20000
private theorem boolClash {o : Part Bool} (t : true ∈ o) (f : false ∈ o) : False :=
  Bool.noConfusion (t.2.symm.trans f.2)

private theorem firstTrue {p : Nat →. Bool} {n : Nat} (h : n ∈ Nat.rfind p) :
    true ∈ p n := h.2 ▸ (Nat.rfindX p h.1).2.1

private theorem beforeFalse {p : Nat →. Bool} {n k : Nat} (h : n ∈ Nat.rfind p) (hk : k < n) :
    false ∈ p k :=
  (h.2 ▸ (Nat.rfindX p h.1).2.2 : ∀ m < n, false ∈ p m) k hk

theorem domainInclusive {p : Nat →. Bool} :
    (Nat.rfind p).Dom ↔ ∃ n, true ∈ p n ∧ ∀ {m : Nat}, m ≤ n → (p m).Dom := by
  constructor
  · intro h
    obtain ⟨n,ht,hs⟩ := h
    refine ⟨n,ht,?_⟩
    intro m hm
    by_cases hl : m < n
    · exact hs m hl
    · have hnm : n ≤ m := Replay.arithmetic m n hl
      exact (Nat.le_antisymm hm hnm).symm ▸ ht.1
  · intro ⟨n,ht,hs⟩
    exact ⟨n,ht,fun m hm => hs (Nat.le_of_lt hm)⟩

theorem member {p : Nat →. Bool} {n : Nat} :
    n ∈ Nat.rfind p ↔ true ∈ p n ∧ ∀ {m : Nat}, m < n → false ∈ p m := by
  constructor
  · intro hn
    exact ⟨firstTrue hn,fun {_} h => beforeFalse hn h⟩
  · intro ⟨ht,hf⟩
    let hd : (Nat.rfind p).Dom := ⟨n,ht,fun _ h => (hf h).1⟩
    let m := (Nat.rfind p).get hd
    have hm : m ∈ Nat.rfind p := ⟨hd,rfl⟩
    have hmn : m ≤ n := Replay.arithmetic n m (fun hn => boolClash ht (beforeFalse hm hn))
    have hnm : n ≤ m := Replay.arithmetic m n (fun hn => boolClash (firstTrue hm) (hf hn))
    exact ⟨hd,Nat.le_antisymm hmn hnm⟩

theorem least {p : Nat → Bool} {m : Nat} (pm : p m) :
    ∃ n ∈ Nat.rfind p, n ≤ m := by
  have ht : true ∈ (p : Nat →. Bool) m := ⟨trivial,pm⟩
  let h : (Nat.rfind p).Dom := ⟨m,ht,fun _ _ => trivial⟩
  let n := (Nat.rfind p).get h
  have hn : n ∈ Nat.rfind p := ⟨h,rfl⟩
  exact ⟨n,hn,Replay.arithmetic m n (fun hl => boolClash ht (beforeFalse hn hl))⟩

private theorem getOption {α : Type u} {o : Option α} (h : o.isSome) :
    ∃ a, a ∈ o := by
  cases o with
  | none => cases h
  | some a => exact ⟨a,rfl⟩
private theorem rfindOptWitness {α : Type u} {f : Nat → Option α} {a : α}
    (h : a ∈ Nat.rfindOpt f) : ∃ n, a ∈ f n := by
  obtain ⟨n,_,hn⟩ := Part.mem_bind_iff.mp h
  exact ⟨n,Part.mem_coe.mp hn⟩

theorem optionDomain {α : Type u} {f : Nat → Option α} :
    (Nat.rfindOpt f).Dom ↔ ∃ n a, a ∈ f n := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := rfindOptWitness (Part.get_mem h)
    exact ⟨n,_,hn⟩
  · intro ⟨n,a,ha⟩
    have hn : (f n).isSome := by
      cases e : f n with
      | none => have hn0 : (none : Option α) = some a := e.symm.trans ha; cases hn0
      | some x => rfl
    obtain ⟨k,hk,_⟩ := least (p:=fun j => (f j).isSome) hn
    have hs : (f k).isSome := (firstTrue hk).2
    obtain ⟨b,hb⟩ := getOption hs
    exact (Part.mem_bind hk (Part.mem_coe.mpr hb)).1

theorem optionMono {α : Type u} {f : Nat → Option α}
    (H : ∀ {a m n}, m ≤ n → a ∈ f m → a ∈ f n) {a : α} :
    a ∈ Nat.rfindOpt f ↔ ∃ n, a ∈ f n := by
  constructor
  · exact rfindOptWitness
  · intro ⟨n,hn⟩
    let h := optionDomain.mpr ⟨n,a,hn⟩
    let b := (Nat.rfindOpt f).get h
    have hb : b ∈ Nat.rfindOpt f := ⟨h,rfl⟩
    obtain ⟨k,hk⟩ := rfindOptWitness hb
    have eq : b = a := by
      by_cases hkn : k < n
      · exact Option.some.inj ((H (Nat.le_of_lt hkn) hk).symm.trans hn)
      · exact Option.some.inj (hk.symm.trans (H (Replay.arithmetic k n hkn) hn))
    exact ⟨h,eq⟩

end Peanlib.Rfind
#print axioms Peanlib.Rfind.domainInclusive
#print axioms Peanlib.Rfind.member
#print axioms Peanlib.Rfind.least
#print axioms Peanlib.Rfind.optionDomain
#print axioms Peanlib.Rfind.optionMono
