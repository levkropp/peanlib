import Lean
import Lean.Util.CollectAxioms
namespace Peanlib.PellNonsquare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev NC (P Q : Prop) : Prop := (P → Q → False) → False
abbrev NX (P : Nat → Prop) : Prop := (∀ n, P n → False) → False
abbrev NL (a b : Nat) : Prop := NX fun k => a+k=b
abbrev Entry (a b i x : Nat) : Prop :=
  NC (NL x.succ (Nat.succ ((Nat.succ i)*b))) (NX fun q => a=q*(Nat.succ ((Nat.succ i)*b))+x)
abbrev Power (a n z : Nat) : Prop :=
  NX fun c => NX fun b => NC (Entry c b 0 1)
    (NC (∀ i x : Nat, NL i.succ n → Entry c b i x → Entry c b i.succ (x*a)) (Entry c b n z))
abbrev PowerTotal := ∀ a n : Nat, NX fun x => Power a n x
abbrev PowerZero := ∀ a x : Nat, Power a 0 x → x=1
abbrev PowerStep := ∀ a n x y : Nat, Power a n x → Power a n.succ y → y=x*a
abbrev PowCert := NC PowerTotal (NC PowerZero PowerStep)
abbrev C (d:Nat) := 4*d+2
abbrev K (d:Nat) := 4*d+5
abbrev count (d:Nat) := (C d * (C d * (C d*C d))).succ
abbrev B (d i t : Nat) := NX fun e => NC (Power 3 i e) (Power (K d) e t)
abbrev Limit (d t:Nat) := (d*d+2*d+2)*(t*t)
abbrev NS (d:Nat) := ∀ k:Nat, d=k*k → False
abbrev Target := ∀ d t:Nat, NL 1 d → NS d → B d (count d) t →
  NX fun x => NX fun y => NC (NL x (Limit d t)) (NC (NL y (Limit d t))
    (NC (NL 1 y) (x*x=d*(y*y)+1)))
abbrev Cert := NC PowCert Target
class Stable (P : Prop) : Prop where
  take : ((P → False) → False) → P
instance falseStable : Stable False := ⟨fun h => h id⟩
instance eqStable (a b : Nat) : Stable (a=b) := ⟨Decidable.byContradiction⟩
instance impStable {P Q : Prop} [Stable Q] : Stable (P → Q) := ⟨fun h p => Stable.take fun f => h fun k => f (k p)⟩
instance allStable {P : Nat → Prop} [∀ n, Stable (P n)] : Stable (∀ n, P n) := ⟨fun h n => Stable.take fun f => h fun k => f (k n)⟩
theorem nleft {P Q : Prop} [Stable P] (h : NC P Q) : P := Stable.take fun k => h fun p _ => k p
theorem nright {P Q : Prop} [Stable Q] (h : NC P Q) : Q := Stable.take fun k => h fun _ q => k q
theorem powTotal (c:PowCert):PowerTotal := nleft c
theorem powZero (c:PowCert):PowerZero := nleft (nright c)
theorem powStep (c:PowCert):PowerStep := nright (nright c)
def np (a:Nat) : Nat → Nat
  | 0 => 1
  | n+1 => np a n * a
theorem realizePow (c:PowCert) (a n:Nat) : Power a n (np a n) := by
  induction n with
  | zero =>
    intro bad
    exact powTotal c a 0 (fun x hx => by
      have e := powZero c a x hx
      subst x
      exact hx bad)
  | succ n ih =>
    intro bad
    exact powTotal c a n.succ (fun y hy => by
      have e := powStep c a n (np a n) y ih hy
      subst y
      exact hy bad)
theorem realizeBound (c:PowCert) (d:Nat) : B d (count d) (np (K d) (np 3 (count d))) :=
  fun no => no (np 3 (count d)) (fun fail => fail (realizePow c 3 (count d)) (realizePow c (K d) (np 3 (count d))))
theorem leOfNL {a b:Nat} (h:NL a b):a≤b := by
  apply Decidable.byContradiction
  intro no
  apply h
  intro k hk
  exact no (hk ▸ Nat.le_add_right a k)
theorem nlOfLe {a b:Nat} (h:a≤b):NL a b :=
  fun no => let ⟨k,hk⟩ := Nat.le.dest h; no k hk
def boundedDecide (p:Nat→Prop) [∀ n, Decidable (p n)] : (m:Nat) → Decidable (∃ n:Nat,n≤m ∧ p n)
  | 0 => match inferInstanceAs (Decidable (p 0)) with
    | isTrue h => isTrue ⟨0,Nat.le_refl _,h⟩
    | isFalse h => isFalse fun ⟨_n,hn,hp⟩ => h ((Nat.eq_zero_of_le_zero hn) ▸ hp)
  | m+1 => match boundedDecide p m with
    | isTrue h => isTrue (let ⟨n,hn,hp⟩:=h; ⟨n,Nat.le_trans hn (Nat.le_succ m),hp⟩)
    | isFalse h => match inferInstanceAs (Decidable (p (m+1))) with
      | isTrue hh => isTrue ⟨m+1,Nat.le_refl _,hh⟩
      | isFalse hh => isFalse fun ⟨n,hn,hp⟩ =>
        match Nat.eq_or_lt_of_le hn with
        | Or.inl e => hh (e ▸ hp)
        | Or.inr l => h ⟨n,Nat.le_of_lt_succ l,hp⟩
def Sol (d x y:Nat):Prop := 0<y ∧ x*x=d*(y*y)+1
theorem solution (c:Cert) (d:Nat) (hd:0<d) (hn:NS d) : ∃ x y : Nat, Sol d x y := by
  let bound := np (K d) (np 3 (count d))
  let m := Limit d bound
  have pc : PowCert := nleft c
  have tc : Target := nright c
  have nx := tc d bound (nlOfLe hd) hn (realizeBound pc d)
  letI decideSol (x y:Nat) : Decidable (Sol d x y) := inferInstanceAs (Decidable (0<y ∧ x*x=d*(y*y)+1))
  letI decInner (x:Nat) : Decidable (∃ y:Nat,y≤m ∧ Sol d x y) := boundedDecide (fun y=>Sol d x y) m
  letI decOuter : Decidable (∃ x:Nat,x≤m ∧ ∃ y:Nat,y≤m ∧ Sol d x y) := boundedDecide (fun x=> ∃ y:Nat,y≤m ∧ Sol d x y) m
  have result : ∃ x:Nat,x≤m ∧ ∃ y:Nat,y≤m ∧ Sol d x y := by
    apply Decidable.byContradiction
    intro no
    apply nx
    intro x hx
    apply hx
    intro y hy
    apply hy
    intro hxb hybAll
    apply hybAll
    intro hyb rest
    apply rest
    intro hpos he
    exact no ⟨x,leOfNL hxb,y,leOfNL hyb,leOfNL hpos,he⟩
  obtain ⟨x,_,y,_,hs⟩:=result
  exact ⟨x,y,hs⟩
def CleanSquare (d:Int) : Prop := ∃ r:Int,d=r*r
theorem subNext (n:Nat) : n-n.succ=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.succ_sub_succ_eq_sub, ih]
theorem nextSub (n:Nat) : n.succ-n=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.succ_sub_succ_eq_sub, ih]
theorem oneDiff (n:Nat) : Int.ofNat (n+1)-Int.ofNat n=1 := by
  cases n with
  | zero => rfl
  | succ n =>
    change Int.subNatNat n.succ.succ n.succ=1
    unfold Int.subNatNat
    rw [subNext, nextSub]
    rfl
theorem exactNat (c:Cert) (d:Nat) (hd:0<d) (hn:¬CleanSquare (Int.ofNat d)) :
    ∃ x y : Int, Int.pow x 2 - Int.ofNat d * Int.pow y 2 = 1 ∧ y ≠ 0 := by
  have ns : NS d := by
    intro k h
    apply hn
    exact ⟨Int.ofNat k, congrArg Int.ofNat h⟩
  obtain ⟨x,y,hp,he⟩:=solution c d hd ns
  refine ⟨Int.ofNat x,Int.ofNat y,?_,?_⟩
  · have hx : Int.pow (Int.ofNat x) 2 = Int.ofNat (x*x) := by
      change Int.ofNat (x^2)=Int.ofNat (x*x)
      exact congrArg Int.ofNat ((Nat.pow_succ x 1).trans (congrArg (fun z=>z*x) ((Nat.pow_succ x 0).trans (Nat.one_mul x))))
    have hy : Int.pow (Int.ofNat y) 2 = Int.ofNat (y*y) := by
      change Int.ofNat (y^2)=Int.ofNat (y*y)
      exact congrArg Int.ofNat ((Nat.pow_succ y 1).trans (congrArg (fun z=>z*y) ((Nat.pow_succ y 0).trans (Nat.one_mul y))))
    rw [hx,hy]
    change Int.ofNat (x*x)-Int.ofNat (d*(y*y))=1
    rw [he]
    exact oneDiff _
  · intro hy
    exact Nat.ne_of_gt hp (Int.ofNat.inj hy)
theorem exact (c:Cert) {d:Int} (hd:Int.lt 0 d) (hn:¬CleanSquare d) :
    ∃ x y : Int, Int.pow x 2 - d * Int.pow y 2 = 1 ∧ y ≠ 0 := by
  cases d with
  | ofNat n =>
    cases n with
    | zero => change (Int.negSucc 0).NonNeg at hd; cases hd
    | succ n => exact exactNat c n.succ (Nat.succ_pos n) hn
  | negSucc n =>
    change (Int.negSucc n.succ).NonNeg at hd
    cases hd
end Peanlib.PellNonsquare
#print axioms Peanlib.PellNonsquare.realizePow
#print axioms Peanlib.PellNonsquare.realizeBound
#print axioms Peanlib.PellNonsquare.leOfNL
#print axioms Peanlib.PellNonsquare.nlOfLe
#print axioms Peanlib.PellNonsquare.boundedDecide
#print axioms Peanlib.PellNonsquare.solution
#print axioms Peanlib.PellNonsquare.oneDiff
#print axioms Peanlib.PellNonsquare.exactNat
#print axioms Peanlib.PellNonsquare.exact
