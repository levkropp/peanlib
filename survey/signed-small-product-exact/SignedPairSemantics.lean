import SignedPairList
namespace Peanlib.ScopeListSum
theorem genericMapOrigin {α β : Type} (f : α→β) (l : List α) (p : β) (h:p∈l.map f) :
    ∃ a,a∈l ∧ p=f a := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | head => exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ hm =>
      obtain ⟨x,hx,e⟩ := ih hm
      exact ⟨x,List.Mem.tail a hx,e⟩

theorem genericMapMember {α β : Type} (f : α→β) {l : List α} {p : α} (h:p∈l) : f p∈l.map f := by
  induction h with
  | head => exact List.Mem.head _
  | tail a hm ih => exact List.Mem.tail (f a) ih

theorem genericAppendLeft {α : Type} {l : List α} (r : List α) {x : α} (h:x∈l) : x∈l++r := by
  induction h with
  | head => exact List.Mem.head _
  | tail a h ih => exact List.Mem.tail a ih

theorem genericAppendRight {α : Type} (l : List α) {r : List α} {x : α} (h:x∈r) : x∈l++r := by
  induction l with
  | nil => exact h
  | cons a l ih => exact List.Mem.tail a ih

theorem genericAppendCases {α : Type} {l r : List α} {p : α} (h:p∈l++r) : p∈l∨p∈r := by
  induction l with
  | nil => exact Or.inr h
  | cons a l ih =>
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ h =>
      cases ih h with
      | inl ht => exact Or.inl (List.Mem.tail a ht)
      | inr ht => exact Or.inr ht

theorem absNegCast (n : Nat) : (-Int.ofNat n).natAbs=n := by cases n <;> rfl
theorem signedAbsMulPair (a b : Int) : (a*b).natAbs=a.natAbs*b.natAbs := by
  cases a with
  | ofNat a =>
    cases b with
    | ofNat b => rfl
    | negSucc b => exact absNegCast (a*(b+1))
  | negSucc a =>
    cases b with
    | ofNat b => exact absNegCast ((a+1)*b)
    | negSucc b => rfl
theorem absZeroPair (z : Int) : z.natAbs=0 ↔ z=0 := by
  cases z with
  | ofNat a => exact ⟨congrArg Int.ofNat,Int.ofNat.inj⟩
  | negSucc a => exact ⟨fun h=>False.elim (Nat.noConfusion h),fun h=>False.elim (Int.noConfusion h)⟩
theorem mulPN (a b : Nat) : Int.ofNat a * (-Int.ofNat b) = -Int.ofNat (a*b) := by
  cases b with
  | zero => change Int.ofNat (a*0)=-Int.ofNat (a*0); rw [Nat.mul_zero]; rfl
  | succ b => rfl
theorem mulNP (a b : Nat) : (-Int.ofNat a) * Int.ofNat b = -Int.ofNat (a*b) := by
  cases a with
  | zero => change Int.ofNat (0*b)=-Int.ofNat (0*b); rw [Nat.zero_mul]; rfl
  | succ a => rfl
theorem mulNN (a b : Nat) : (-Int.ofNat a) * (-Int.ofNat b) = Int.ofNat (a*b) := by
  cases a with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => change -Int.ofNat (0*(b+1))=Int.ofNat (0*(b+1)); rw [Nat.zero_mul]; rfl
  | succ a =>
    cases b with
    | zero => change -Int.ofNat ((a+1)*0)=Int.ofNat ((a+1)*0); rw [Nat.mul_zero]; rfl
    | succ b => rfl
theorem negPosImpossible (a n : Nat) (h : -Int.ofNat a=Int.ofNat n) (hn : n≠0) : False := by
  cases a with
  | zero => exact hn (Int.ofNat.inj h.symm)
  | succ a => exact Int.noConfusion h

theorem signedPairForward (z : Int) (xy : Int×Int) (h : xy∈signedPairList z) : xy.1*xy.2=z ∧ z≠0 := by
  cases z with
  | ofNat n =>
    change xy∈(divisorPairList n).map (fun p => (Int.ofNat p.1,Int.ofNat p.2)) ++ (divisorPairList n).map (fun p => (-Int.ofNat p.1,-Int.ofNat p.2)) at h
    cases genericAppendCases h with
    | inl h =>
      obtain ⟨p,hm,e⟩ := genericMapOrigin _ _ _ h
      have m := digits_exact_mem.mp hm
      subst xy
      exact ⟨congrArg Int.ofNat m.1,fun e=>m.2 (Int.ofNat.inj e)⟩
    | inr h =>
      obtain ⟨p,hm,e⟩ := genericMapOrigin _ _ _ h
      have m := digits_exact_mem.mp hm
      subst xy
      exact ⟨(mulNN _ _).trans (congrArg Int.ofNat m.1),fun e=>m.2 (Int.ofNat.inj e)⟩
  | negSucc n =>
    change xy∈(divisorPairList (n+1)).map (fun p => (Int.ofNat p.1,-Int.ofNat p.2)) ++ (divisorPairList (n+1)).map (fun p => (-Int.ofNat p.1,Int.ofNat p.2)) at h
    cases genericAppendCases h with
    | inl h =>
      obtain ⟨p,hm,e⟩ := genericMapOrigin _ _ _ h
      have m := digits_exact_mem.mp hm
      subst xy
      exact ⟨(mulPN _ _).trans (congrArg (fun a=> -Int.ofNat a) m.1),fun e=>Int.noConfusion e⟩
    | inr h =>
      obtain ⟨p,hm,e⟩ := genericMapOrigin _ _ _ h
      have m := digits_exact_mem.mp hm
      subst xy
      exact ⟨(mulNP _ _).trans (congrArg (fun a=> -Int.ofNat a) m.1),fun e=>Int.noConfusion e⟩

theorem signedPairBackward (z : Int) (xy : Int×Int) (h : xy.1*xy.2=z ∧ z≠0) : xy∈signedPairList z := by
  have nabs : xy.1.natAbs*xy.2.natAbs=z.natAbs := (signedAbsMulPair _ _).symm.trans (congrArg Int.natAbs h.1)
  have nz : z.natAbs≠0 := fun e=>h.2 ((absZeroPair z).mp e)
  have mem : (xy.1.natAbs,xy.2.natAbs)∈divisorPairList z.natAbs := digits_exact_mem.mpr ⟨nabs,nz⟩
  obtain ⟨a,b⟩ := xy
  cases z with
  | ofNat n =>
    cases a with
    | ofNat a =>
      cases b with
      | ofNat b => exact genericAppendLeft _ (genericMapMember (fun p : DivPair => (Int.ofNat p.1,Int.ofNat p.2)) mem)
      | negSucc b => exact False.elim (negPosImpossible _ n h.1 nz)
    | negSucc a =>
      cases b with
      | ofNat b => exact False.elim (negPosImpossible _ n h.1 nz)
      | negSucc b => exact genericAppendRight _ (genericMapMember (fun p : DivPair => (-Int.ofNat p.1,-Int.ofNat p.2)) mem)
  | negSucc n =>
    cases a with
    | ofNat a =>
      cases b with
      | ofNat b => exact False.elim (Int.noConfusion h.1)
      | negSucc b => exact genericAppendLeft _ (genericMapMember (fun p : DivPair => (Int.ofNat p.1,-Int.ofNat p.2)) mem)
    | negSucc a =>
      cases b with
      | ofNat b => exact genericAppendRight _ (genericMapMember (fun p : DivPair => (-Int.ofNat p.1,Int.ofNat p.2)) mem)
      | negSucc b => exact False.elim (Int.noConfusion h.1)

theorem codedPairTarget : signedTarget := fun {xy z} => ⟨signedPairForward z xy,signedPairBackward z xy⟩
end Peanlib.ScopeListSum
#print axioms Peanlib.ScopeListSum.codedPairTarget
