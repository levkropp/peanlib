namespace Peanlib.PartrecEval
open Nat.Partrec.Code
theorem pairNative (a b:Code) (n x:Nat) :
    x∈eval (.pair a b) n ↔ ∃ y,y∈eval a n ∧ ∃ z,z∈eval b n ∧ Nat.pair y z=x := by
  change x∈(Part.map Nat.pair (eval a n)).bind (fun f=>Part.map f (eval b n)) ↔ _
  constructor
  · intro h
    obtain ⟨f,hf,hx⟩:=Part.mem_bind_iff.mp h
    obtain ⟨y,hy,rfl⟩:=Part.mem_map_iff _ |>.mp hf
    obtain ⟨z,hz,rfl⟩:=Part.mem_map_iff _ |>.mp hx
    exact ⟨y,hy,z,hz,rfl⟩
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact Part.mem_bind (Part.mem_map Nat.pair hy) (Part.mem_map (Nat.pair y) hz)

theorem compNative (a b:Code) (n x:Nat) :
    x∈eval (.comp a b) n ↔ ∃ y,y∈eval b n ∧ x∈eval a y := by
  change x∈(eval b n).bind (eval a) ↔ _
  exact Part.mem_bind_iff

theorem findNative (pi:UnpairPair) (a:Code) (u m x:Nat) :
    x∈eval (.rfind' a) (Nat.pair u m) ↔ ∃ j,(0∈eval a (Nat.pair u (j+m)) ∧
      (∀ {i},i<j→∃ z,z∈eval a (Nat.pair u (i+m)) ∧ z≠0)) ∧ j+m=x := by
  rw [eval,Nat.unpaired,pi]
  change x∈Part.map (fun j=>j+m) (Nat.rfind fun i=>Part.map (fun z=>decide (z=0)) (eval a (Nat.pair u (i+m)))) ↔ _
  constructor
  · intro h
    obtain ⟨j,hj,he⟩:=Part.mem_map_iff _ |>.mp h
    obtain ⟨hit,prior⟩:=Nat.mem_rfind.mp hj
    obtain ⟨z,hz,ze⟩:=Part.mem_map_iff _ |>.mp hit
    have z0:z=0:=of_decide_eq_true ze
    subst z
    refine ⟨j,⟨hz,?_⟩,he⟩
    intro i hi
    obtain ⟨w,hw,we⟩:=Part.mem_map_iff _ |>.mp (prior hi)
    exact ⟨w,hw,of_decide_eq_false we⟩
  · rintro ⟨j,⟨hit,prior⟩,rfl⟩
    apply Part.mem_map
    apply Nat.mem_rfind.mpr
    refine ⟨?_,?_⟩
    · exact Part.mem_map (fun z=>decide (z=0)) hit
    · intro i hi
      obtain ⟨z,hz,hz0⟩:=prior hi
      have h:=Part.mem_map (fun z=>decide (z=0)) hz
      rwa [decide_eq_false hz0] at h
end Peanlib.PartrecEval
