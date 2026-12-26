import TraceHost
namespace Peanlib.NthRootTrace
set_option maxHeartbeats 128000000
set_option maxRecDepth 16384
private instance decLt (a b:Nat):Decidable (Nat.lt a b) := Nat.decLt a b
private instance decLe (a b:Nat):Decidable (Nat.le a b) := Nat.decLe a b

theorem pow_le_iff : ∀ {n a:Nat}, Nat.le (Nat.pow (root n a) n) a ↔ n≠0 ∨ a≠0 := by
  intro n a
  constructor
  · intro h;cases n with
    | zero=>
      have h1 : Nat.le 1 a := h
      exact Or.inr (fun e=>Nat.not_succ_le_zero 0 (Eq.mp (congrArg (fun z:Nat=>Nat.le 1 z) e) h1))
    | succ n=>exact Or.inl (succNeZero _)
  · intro h;cases n with
    | zero=>cases h with
      | inl no=>exact False.elim (no rfl)
      | inr ha=>exact Nat.pos_of_ne_zero ha
    | succ n=>exact (rootBounds _ _ (succNeZero _)).1

theorem pow_le : ∀ {n a:Nat}, n≠0 ∨ a≠0 → Nat.le (Nat.pow (root n a) n) a := fun h=>pow_le_iff.mpr h

theorem pow_upper : ∀ {n:Nat}, n≠0→∀a:Nat,Nat.lt a (Nat.pow (root n a).succ n) := fun h a=>(rootBounds _ a h).2

theorem le_iff : ∀ {n a b:Nat},n≠0→(Nat.le a (root n b)↔Nat.le (Nat.pow a n) b) := by
  intro n a b hn
  constructor
  · intro h;exact Nat.le_trans (powMono n a _ h) (rootBounds n b hn).1
  · intro h
    apply Decidable.byContradiction;intro no
    have e : Nat.lt (root n b) a:=Nat.lt_of_not_ge no
    have bad := Nat.lt_of_lt_of_le (rootBounds n b hn).2 (powMono n (root n b).succ a e)
    exact Nat.not_lt_of_ge h bad

theorem lt_iff : ∀ {n a b:Nat},n≠0→(Nat.lt (root n a) b ↔ Nat.lt a (Nat.pow b n)) := by
  intro n a b hn
  constructor
  · intro h;exact Nat.lt_of_lt_of_le (rootBounds n a hn).2 (powMono n (root n a).succ b h)
  · intro h
    exact Nat.lt_of_not_ge (fun no=>Nat.not_lt_of_ge ((le_iff (n:=n) (a:=b) (b:=a) hn).mp no) h)

theorem eq_bounds : ∀ {n a b:Nat},Nat.le (Nat.pow a n) b→Nat.lt b (Nat.pow a.succ n) → root n b=a := by
  intro n a b h1 h2
  cases n with
  | zero=>exact False.elim (Nat.not_lt_of_ge h1 h2)
  | succ n=>
    have hn:=succNeZero n
    have lo:Nat.le a (root n.succ b):=(le_iff hn).mpr h1
    have hi:Nat.lt (root n.succ b) a.succ:=(lt_iff hn).mpr h2
    exact Nat.le_antisymm (Nat.le_of_lt_succ hi) lo

theorem pow_exact : ∀ {n:Nat},n≠0→∀a:Nat,root n (Nat.pow a n)=a := by
  intro n hn a
  exact eq_bounds (Nat.le_refl _) (powStrict n a a.succ hn (Nat.lt_succ_self _))

theorem zero_right : ∀ {n:Nat},n≠0 → root n 0=0 := by
  intro n hn;cases n with
  | zero=>exact False.elim (hn rfl)
  | succ n=>
    have h0 : Nat.pow 0 n.succ=0 := rfl
    have h1 : Nat.lt (Nat.pow 0 n.succ) (Nat.pow 1 n.succ):=powStrict n.succ 0 1 (succNeZero _) (Nat.zero_lt_succ _)
    rw [h0] at h1
    exact eq_bounds (h0.symm ▸ Nat.le_refl 0) h1

theorem onePow (n:Nat):Nat.pow 1 n=1 := by
  induction n with
  | zero=>rfl
  | succ n ih=>change Nat.mul (Nat.pow 1 n) 1=1;rw [ih]

theorem one_right : ∀ {n:Nat},root n 1=1 := by
  intro n;cases n with
  | zero=>rfl
  | succ n=>
    have h:=pow_exact (succNeZero n) 1
    rw [onePow] at h
    exact h

theorem exists_pos : ∀ {n a:Nat},n≠0→((∃ x:Nat,Nat.pow x n=a)↔Nat.pow (root n a) n=a) := by
  intro n a hn
  constructor
  · intro ⟨x,hx⟩;rw [←hx,pow_exact hn]
  · intro h;exact ⟨root n a,h⟩

theorem exists_all : ∀ {n a:Nat},(∃ x:Nat,Nat.pow x n=a)↔((n=0∧a=1)∨(n≠0∧Nat.pow (root n a) n=a)) := by
  intro n a
  cases n with
  | zero=>
    constructor
    · intro ⟨_,h⟩;exact Or.inl ⟨rfl,h.symm⟩
    · intro h;cases h with
      | inl h=>exact ⟨0,h.2.symm⟩
      | inr h=>exact False.elim (h.1 rfl)
  | succ n=>
    have hn:=succNeZero n
    constructor
    · intro h;exact Or.inr ⟨hn,(exists_pos hn).mp h⟩
    · intro h;cases h with
      | inl h=>exact False.elim (hn h.1)
      | inr h=>exact (exists_pos hn).mpr h.2

#print axioms pow_le_iff
#print axioms pow_le
#print axioms pow_upper
#print axioms le_iff
#print axioms lt_iff
#print axioms eq_bounds
#print axioms pow_exact
#print axioms zero_right
#print axioms one_right
#print axioms exists_pos
#print axioms exists_all
end Peanlib.NthRootTrace
