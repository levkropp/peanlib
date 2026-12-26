import SiegelNative
namespace Peanlib.SiegelGraph
open Peanlib.SiegelNative Matrix Finset
attribute [local instance] Matrix.seminormedAddCommGroup
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
abbrev Gap (a b : Nat) := ∃ k : Nat, a+k=b
abbrev LtG (a b : Nat) := Gap a.succ b
abbrev Cell (a b i x : Nat) := LtG x ((i.succ*b).succ) ∧ ∃ q, a=q*(i.succ*b).succ+x
abbrev AppendLaw : Prop := ∀ a b n y : Nat, ∃ c d, Cell c d n y ∧ (∀ i x, LtG i n → Cell a b i x → Cell c d i x)
abbrev Table (a b n : Nat) (f : Nat→Nat) := ∀ i, LtG i n → Cell a b i (f i)

theorem gapIff (a b : Nat) : Gap a b ↔ a ≤ b := ⟨fun ⟨k,e⟩=>Nat.le.intro e, fun h=>Nat.le.dest h⟩
theorem ltIff (a b : Nat) : LtG a b ↔ a < b := gapIff _ _
def read (a b i : Nat) := a % (i.succ*b).succ
theorem readCell (a b i : Nat) : Cell a b i (read a b i) := by
  have h := Nat.mod_lt a (Nat.succ_pos (i.succ*b))
  unfold read
  exact ⟨(ltIff _ _).mpr h, a/(i.succ*b).succ, (Nat.div_add_mod a (i.succ*b).succ).symm.trans (by rw [Nat.mul_comm])⟩

theorem cellRead {a b i x : Nat} (h : Cell a b i x) : x = read a b i := by
  obtain ⟨hx,q,e⟩ := h
  unfold read
  rw [e, Nat.mul_comm q ((i.succ*b).succ), Nat.mul_add_mod]
  exact (Nat.mod_eq_of_lt ((ltIff _ _).mp hx)).symm

theorem cellEq {a b i x y : Nat} (h : Cell a b i x) (k : Cell a b i y) : x=y := (cellRead h).trans (cellRead k).symm

theorem tableExists (append : AppendLaw) (f : Nat→Nat) (n : Nat) : ∃ a b, Table a b n f := by
  induction n with
  | zero => exact ⟨0,0,fun i hi => False.elim (Nat.not_lt_zero i ((ltIff _ _).mp hi))⟩
  | succ n ih =>
    obtain ⟨a,b,tab⟩ := ih
    obtain ⟨c,d,last,earlier⟩ := append a b n (f n)
    refine ⟨c,d,fun i hi => ?_⟩
    by_cases h : i=n
    · simpa [h] using last
    · exact earlier i (f i) ((ltIff _ _).mpr (by have h' := (ltIff _ _).mp hi; omega)) (tab i ((ltIff _ _).mpr (by have h' := (ltIff _ _).mp hi; omega)))

abbrev SubG (a b c : Nat) := (Gap b a → b+c=a) ∧ (Gap a b → c=0)
theorem subIff (a b c : Nat) : SubG a b c ↔ c=a-b := by
  constructor
  · intro h; by_cases e:b≤a
    · have q:=h.1 ((gapIff _ _).mpr e); omega
    · have q:=h.2 ((gapIff _ _).mpr (by omega)); omega
  · intro h; constructor
    · intro e; have e' := (gapIff _ _).mp e; omega
    · intro e; have e' := (gapIff _ _).mp e; omega

abbrev PowerG (a n z : Nat) := ∃ c d, Cell c d 0 1 ∧
  (∀ i x, LtG i n → Cell c d i x → Cell c d i.succ (x*a)) ∧ Cell c d n z

theorem powerValue {a n z : Nat} (h : PowerG a n z) : z=a^n := by
  obtain ⟨c,d,h0,hs,he⟩ := h
  have all : ∀ i, i≤n → Cell c d i (a^i) := by
    intro i; induction i with
    | zero => intro _; simpa using h0
    | succ i ih =>
      intro hi; simpa [pow_succ] using hs i (a^i) ((ltIff _ _).mpr (by omega)) (ih (by omega))
  exact cellEq he (all n (le_refl _))

theorem powerRealize (append : AppendLaw) (a n : Nat) : PowerG a n (a^n) := by
  obtain ⟨c,d,tab⟩ := tableExists append (fun i=>a^i) (n+1)
  refine ⟨c,d,?_,?_,tab n ((ltIff _ _).mpr (by omega))⟩
  · simpa using tab 0 ((ltIff _ _).mpr (by omega))
  · intro i x hi hx
    have hi' := (ltIff _ _).mp hi
    have ex := cellEq hx (tab i ((ltIff _ _).mpr (by omega)))
    rw [ex, ← pow_succ]
    exact tab i.succ ((ltIff _ _).mpr (by omega))

abbrev Coord (a b n i j x : Nat) := Cell a b (i*n+j) x
abbrev MatrixBound (pa pb qa qb m n H : Nat) := ∀ i j p q : Nat,
  LtG i m → LtG j n → Coord pa pb n i j p → Coord qa qb n i j q → Gap (p+q) H ∧ p*q=0
abbrev DigitBound (a b n B : Nat) := ∀ i x, LtG i n → Cell a b i x → LtG x B.succ
abbrev RowTerm (pa pb qa qb n i da db B j t : Nat) := ∃ p q d c,
  Coord pa pb n i j p ∧ Coord qa qb n i j q ∧ Cell da db j d ∧ SubG B d c ∧ t = p*d+q*c
abbrev RowSum (pa pb qa qb n i da db B k z : Nat) := ∃ a b,
  Cell a b 0 0 ∧ Cell a b k z ∧ ∀ j, LtG j k → ∃ x y,
    Cell a b j x ∧ RowTerm pa pb qa qb n i da db B j y ∧ Cell a b j.succ (x+y)
abbrev UnequalDigits (n a b c d : Nat) := ∃ i x y, LtG i n ∧ Cell a b i x ∧ Cell c d i y ∧ x≠y
abbrev AgreeRows (pa pb qa qb m n B a b c d : Nat) := ∀ i, LtG i m → ∃ z,
  RowSum pa pb qa qb n i a b B n z ∧ RowSum pa pb qa qb n i c d B n z
abbrev CollidingVectors (pa pb qa qb m n B : Nat) := ∃ a b c d,
  DigitBound a b n B ∧ DigitBound c d n B ∧ UnequalDigits n a b c d ∧ AgreeRows pa pb qa qb m n B a b c d
abbrev RootGraph (d T B : Nat) := ∃ l h, PowerG B d l ∧ PowerG B.succ d h ∧ Gap l T ∧ LtG T h
abbrev FullTarget : Prop := ∀ pa pb qa qb m n H : Nat, LtG 0 m → LtG m n → Gap 1 H →
  MatrixBound pa pb qa qb m n H → ∃ d T B, LtG 0 d ∧ m+d=n ∧ PowerG (n*H) m T ∧ RootGraph d T B ∧ CollidingVectors pa pb qa qb m n B

def term (pa pb qa qb n i da db B j : Nat) :=
  read pa pb (i*n+j)*read da db j + read qa qb (i*n+j)*(B-read da db j)
theorem termValue {pa pb qa qb n i da db B j t : Nat} (h : RowTerm pa pb qa qb n i da db B j t) :
    t = term pa pb qa qb n i da db B j := by
  obtain ⟨p,q,d,c,hp,hq,hd,hc,ht⟩ := h
  rw [cellRead hp,cellRead hq,cellRead hd,(subIff _ _ _).mp hc,cellRead hd] at ht
  exact ht

theorem termRealize (pa pb qa qb n i da db B j : Nat) : RowTerm pa pb qa qb n i da db B j (term pa pb qa qb n i da db B j) := by
  refine ⟨_,_,_,_,readCell ..,readCell ..,readCell ..,(subIff _ _ _).mpr rfl,rfl⟩

theorem rowValue {pa pb qa qb n i da db B k z : Nat} (h : RowSum pa pb qa qb n i da db B k z) :
    z = ∑ j ∈ Finset.range k, term pa pb qa qb n i da db B j := by
  obtain ⟨a,b,h0,hz,hs⟩ := h
  have all : ∀ l, l≤k → Cell a b l (∑ j ∈ Finset.range l, term pa pb qa qb n i da db B j) := by
    intro l; induction l with
    | zero => intro _; simpa using h0
    | succ l ih =>
      intro hl
      obtain ⟨x,y,hx,hy,hend⟩ := hs l ((ltIff _ _).mpr (by omega))
      have ex := cellEq hx (ih (by omega))
      have ey := termValue hy
      rw [ex,ey] at hend
      simpa [Finset.sum_range_succ] using hend
  exact cellEq hz (all k (le_refl _))

theorem rowRealize (append : AppendLaw) (pa pb qa qb n i da db B k : Nat) :
    RowSum pa pb qa qb n i da db B k (∑ j ∈ Finset.range k, term pa pb qa qb n i da db B j) := by
  let f := fun l : Nat => ∑ j ∈ Finset.range l, term pa pb qa qb n i da db B j
  obtain ⟨a,b,tab⟩ := tableExists append f (k+1)
  refine ⟨a,b,?_,tab k ((ltIff _ _).mpr (by omega)),?_⟩
  · simpa [f] using tab 0 ((ltIff _ _).mpr (by omega))
  · intro j hj
    have h := (ltIff _ _).mp hj
    refine ⟨f j,term pa pb qa qb n i da db B j,tab j ((ltIff _ _).mpr (by omega)),termRealize ..,?_⟩
    simpa [f,Finset.sum_range_succ] using tab j.succ ((ltIff _ _).mpr (by omega))
end Peanlib.SiegelGraph
