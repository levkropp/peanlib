import Replay
import GraphSupport
namespace Peanlib.CFGraphSupport
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
abbrev NC (P Q : Prop) : Prop := (P → Q → False) → False
abbrev NX (P : Nat → Prop) : Prop := (∀ n, P n → False) → False
abbrev pr (a b : Nat) : Nat := (a+b)*(a+b)+a
abbrev NEntry (a b i x : Nat) : Prop :=
  NC (nle x.succ (Nat.succ ((Nat.succ i)*b))) (NX fun q => a = q*(Nat.succ ((Nat.succ i)*b))+x)
abbrev Step (a b x y : Nat) : Prop :=
  NC (a=0 → NC (x=0) (y=0))
    (NC (b=0 → NC (x=0) (y=0))
      (nle 1 a → nle 1 b → NC (nRem b a x) (y=a)))
abbrev Edge (X Y : Nat) : Prop := NX fun a => NX fun b => NX fun x => NX fun y =>
  NC (X=pr a b) (NC (Y=pr x y) (Step a b x y))
abbrev Rule (A B n : Nat) : Prop :=
  ∀ i x y : Nat, nle i.succ n → NEntry A B i x → NEntry A B i.succ y → Edge x y
abbrev Trace (X Y n : Nat) : Prop := NX fun A => NX fun B =>
  NC (NEntry A B 0 X) (NC (NEntry A B n Y) (Rule A B n))
abbrev CF (a b n x y : Nat) : Prop := Trace (pr a b) (pr x y) n
abbrev StepTotal := ∀ a b : Nat, NX fun x => NX fun y => Step a b x y
abbrev StepPos := ∀ a b x y : Nat, Step a b x y → nle 1 y →
  NC (nle 1 a) (NC (nle 1 b) (NC (nle x.succ a) (y=a)))
abbrev Zero := ∀ a b x y : Nat, CF a b 0 x y → NC (a=x) (b=y)
abbrev Extend := ∀ a b n x y z w : Nat, CF a b n x y → Step x y z w → CF a b n.succ z w
abbrev Total := ∀ a b n : Nat, NX fun x => NX fun y => CF a b n x y
abbrev Unique := ∀ a b n x y z w : Nat, CF a b n x y → CF a b n z w → NC (x=z) (y=w)
abbrev Succ := ∀ a b n x y z w : Nat, CF a b n x y → CF a b n.succ z w → Step x y z w
abbrev Bound := ∀ a b n x y : Nat, CF a b n x y → nle 1 y → nle (x+n) a
abbrev Decrease := ∀ a b n x y z w : Nat, CF a b n x y → CF a b n.succ z w → nle 1 w → nle z.succ x
abbrev Term := ∀ a b : Nat, NX fun x => NX fun y => NC (CF a b a.succ x y) (y=0)
abbrev Cert := NC StepTotal (NC StepPos (NC Zero (NC Extend (NC Total (NC Unique (NC Succ (NC Bound (NC Decrease Term))))))))
theorem checked : Cert := Replay.exportedNegative
instance nleStable (a b : Nat) : Stable (nle a b) := ⟨fun h k => h fun p => p k⟩
instance nRemStable (a b x : Nat) : Stable (nRem a b x) := ⟨fun h k => h fun p => p k⟩
theorem nleft {P Q : Prop} [Stable P] (h : NC P Q) : P := Stable.take fun k => h fun p _ => k p
theorem nright {P Q : Prop} [Stable Q] (h : NC P Q) : Q := Stable.take fun k => h fun _ q => k q
theorem zcert (c : Cert) : Zero := nleft (nright (nright c))
theorem tcert (c : Cert) : Total := nleft (nright (nright (nright (nright c))))
theorem ucert (c : Cert) : Unique := nleft (nright (nright (nright (nright (nright c)))))
theorem scert (c : Cert) : Succ := nleft (nright (nright (nright (nright (nright (nright c))))))
theorem bcert (c : Cert) : Bound := nleft (nright (nright (nright (nright (nright (nright (nright c)))))))
theorem dcert (c : Cert) : Decrease := nleft (nright (nright (nright (nright (nright (nright (nright (nright c))))))))
theorem ec (c : Cert) : Term := nright (nright (nright (nright (nright (nright (nright (nright (nright c))))))))
def next (p : Nat × Nat) : Nat × Nat :=
  if p.1=0 then (0,0) else if p.2=0 then (0,0) else (p.2 % p.1,p.1)
def state (a b : Nat) : Nat → Nat × Nat
  | 0 => (a,b)
  | n+1 => next (state a b n)
theorem nextCorrect (a b x y : Nat) (h : Step a b x y) : (x,y) = next (a,b) := by
  by_cases ha : a=0
  · have hz := (nleft h) ha
    change (x,y) = (if a=0 then (0,0) else if b=0 then (0,0) else (b%a,a))
    rw [if_pos ha]
    exact Prod.ext (nleft hz) (nright hz)
  by_cases hb : b=0
  · have hz := (nleft (nright h)) hb
    change (x,y) = (if a=0 then (0,0) else if b=0 then (0,0) else (b%a,a))
    rw [if_neg ha,if_pos hb]
    exact Prod.ext (nleft hz) (nright hz)
  have ha' : 0<a := Nat.pos_of_ne_zero ha
  have hb' : 0<b := Nat.pos_of_ne_zero hb
  have hp := (nright (nright h)) ((nltIff 0 a).mpr ha') ((nltIff 0 b).mpr hb')
  have hr : nRem b a x := nleft hp
  change (x,y) = (if a=0 then (0,0) else if b=0 then (0,0) else (b%a,a))
  rw [if_neg ha,if_neg hb]
  exact Prod.ext ((nmodIff b a x).mp hr) (nright hp)
theorem realize (c : Cert) (a b : Nat) (n : Nat) : CF a b n (state a b n).1 (state a b n).2 := by
  induction n with
  | zero =>
    change CF a b 0 a b
    apply Stable.take
    intro bad
    exact tcert c a b 0 (fun x hx => hx fun y hxy => by
      have z := zcert c a b x y hxy
      have e : a=x := nleft z
      have f : b=y := nright z
      rw [←e,←f] at hxy
      exact bad hxy)
  | succ n ih =>
    apply Stable.take
    intro bad
    exact tcert c a b n.succ (fun x hx => hx fun y hxy => by
      have s := scert c a b n (state a b n).1 (state a b n).2 x y ih hxy
      have h := nextCorrect _ _ _ _ s
      have h' : (x,y) = state a b n.succ := h
      have e : x=(state a b n.succ).1 := congrArg Prod.fst h'
      have f : y=(state a b n.succ).2 := congrArg Prod.snd h'
      rw [e,f] at hxy
      exact bad hxy)
theorem bound (c : Cert) (a b n : Nat) (h : 0 < (state a b n).2) : (state a b n).1+n ≤ a :=
  (nleIff _ _).mp (bcert c a b n _ _ (realize c a b n) ((nltIff _ _).mpr h))
theorem decrease (c : Cert) (a b n : Nat) (h : 0 < (state a b n.succ).2) :
    (state a b n.succ).1 < (state a b n).1 :=
  (nltIff _ _).mp (dcert c a b n _ _ _ _ (realize c a b n) (realize c a b n.succ) ((nltIff _ _).mpr h))
theorem terminates (c : Cert) (a b : Nat) : (state a b a.succ).2=0 := by
  apply Decidable.byContradiction
  intro bad
  exact ec c a b (fun x hx => hx fun y hxy => by
    have hy : y=0 := nright hxy
    have hcf : CF a b a.succ x y := nleft hxy
    have hu := ucert c a b a.succ _ _ x y (realize c a b a.succ) hcf
    exact bad ((nright hu).trans hy))
end Peanlib.CFGraphSupport
#print axioms Peanlib.CFGraphSupport.checked
#print axioms Peanlib.CFGraphSupport.realize
#print axioms Peanlib.CFGraphSupport.bound
#print axioms Peanlib.CFGraphSupport.decrease
#print axioms Peanlib.CFGraphSupport.terminates
