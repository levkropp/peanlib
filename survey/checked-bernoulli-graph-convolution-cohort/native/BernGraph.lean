import BernoulliRecursion
import GraphSupport
namespace Peanlib.BernGraph
open Peanlib.Compare
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
def facNat : Nat → Nat
  | 0 => 1
  | Nat.succ n => Nat.succ n * facNat n

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => chooseNat n k + chooseNat n (k+1)

theorem chooseEmpty {n k : Nat} (h : n < k) : chooseNat n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => exact False.elim (Nat.not_lt_zero _ h)
    | succ k =>
      have a := Nat.lt_of_succ_lt_succ h
      rw [chooseNat, ih a, ih (Nat.lt_succ_of_lt a)]

theorem chooseSelf (n : Nat) : chooseNat n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chooseNat, ih, chooseEmpty (Nat.lt_succ_self _)]

theorem facPos (n : Nat) : 0 < facNat n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [facNat]
    exact Nat.mul_pos (Nat.succ_pos _) ih

theorem facStepProd {n k r : Nat} (sum : k.succ + r.succ = n.succ)
    (h : facNat k * facNat r.succ * chooseNat n k = facNat n)
    (j : facNat k.succ * facNat r * chooseNat n k.succ = facNat n) :
    facNat k.succ * facNat r.succ * chooseNat n.succ k.succ = facNat n.succ := by
  have a : facNat k.succ * facNat r.succ * chooseNat n k = k.succ * facNat n := by
    rw [facNat.eq_2 k, Peanlib.Compare.mulAssoc k.succ, Peanlib.Compare.mulAssoc k.succ, h]
  have b : facNat k.succ * facNat r.succ * chooseNat n k.succ = r.succ * facNat n := by
    rw [facNat.eq_2 r, mulSwap _ r.succ, Peanlib.Compare.mulAssoc r.succ, j]
  rw [chooseNat, Nat.mul_add, a, b, Nat.mul_comm k.succ, Nat.mul_comm r.succ, ← Nat.mul_add, sum,
    Nat.mul_comm, facNat.eq_2 n]

theorem facSplit (n k r : Nat) (sum : k + r = n) :
    facNat k * facNat r * chooseNat n k = facNat n := by
  induction n generalizing k r with
  | zero =>
    cases k with
    | zero =>
      rw [Nat.zero_add] at sum
      subst r
      rfl
    | succ k =>
      rw [Nat.succ_add] at sum
      exact nomatch sum
  | succ n ih =>
    cases k with
    | zero =>
      rw [Nat.zero_add] at sum
      subst r
      rw [facNat.eq_1, Nat.one_mul, chooseNat, Nat.mul_one]
    | succ k =>
      cases r with
      | zero =>
        rw [Nat.add_zero] at sum
        rw [sum, facNat.eq_1, Nat.mul_one, chooseSelf, Nat.mul_one]
      | succ r =>
        have left : k + r.succ = n := Nat.succ.inj ((Nat.succ_add _ _).symm.trans sum)
        have right : k.succ + r = n := Nat.succ.inj ((Nat.add_succ _ _).symm.trans sum)
        exact facStepProd sum (ih _ _ left) (ih _ _ right)


abbrev NX (P : Nat → Prop) : Prop := (∀ n, P n → False) → False
abbrev NC (P Q : Prop) : Prop := (P → Q → False) → False
abbrev NL (a b : Nat) : Prop := NX fun k => a+k=b
abbrev Entry (a b i x : Nat) : Prop := NC (NL x.succ (i.succ*b).succ) (NX fun q => a=q*(i.succ*b).succ+x)
abbrev get (a b i:Nat):Nat := a%(i.succ*b).succ
class Stable (P : Prop) : Prop where
  take : ((P → False) → False) → P
instance falseStable : Stable False := ⟨fun h => h id⟩
instance eqStable [DecidableEq α] (a b : α) : Stable (a=b) := ⟨Decidable.byContradiction⟩
instance impStable {P Q : Prop} [Stable Q] : Stable (P → Q) := ⟨fun h p => Stable.take fun f => h fun k => f (k p)⟩
instance allStable {P : Nat → Prop} [∀ n, Stable (P n)] : Stable (∀ n, P n) := ⟨fun h n => Stable.take fun f => h fun k => f (k n)⟩
theorem nleft {P Q : Prop} [Stable P] (h : NC P Q) : P := Stable.take fun k => h fun p _ => k p
theorem nright {P Q : Prop} [Stable Q] (h : NC P Q) : Q := Stable.take fun k => h fun _ q => k q
theorem nleOf {a b:Nat}(h:NL a b):a≤b := (Peanlib.Compare.nleIff a b).mp h
theorem nleTo {a b:Nat}(h:a≤b):NL a b := (Peanlib.Compare.nleIff a b).mpr h
theorem cellRead (a b i:Nat):Entry a b i (get a b i) := by
  let m := (i.succ*b).succ
  intro no
  apply no (nleTo (Nat.mod_lt a (Nat.succ_pos _)))
  intro nq
  apply nq (a/m)
  rw [Nat.mul_comm]
  exact (Peanlib.Compare.splitNat (Nat.succ_pos _) a).symm
theorem cellValue {a b i x:Nat}(h:Entry a b i x):x=get a b i := by
  apply Decidable.byContradiction
  intro no
  apply h
  intro hx ex
  apply ex
  intro q e
  apply no
  let m := (i.succ*b).succ
  have e2 : m*q+x=m*(a/m)+(a%m) := by
    rw [Nat.mul_comm m q]
    exact e.symm.trans (Peanlib.Compare.splitNat (Nat.succ_pos _) a).symm
  exact (Peanlib.Compare.splitUnique (nleOf hx) (Nat.mod_lt a (Nat.succ_pos _)) e2).2
theorem cellMake {a b i x:Nat}(h:x=get a b i):Entry a b i x := h.symm ▸ cellRead a b i
abbrev Fact (n z:Nat) := NX fun a=>NX fun b=>NC (Entry a b 0 1) (NC (∀ i x, NL i.succ n→Entry a b i x→Entry a b i.succ (i.succ*x)) (Entry a b n z))
abbrev Choose (n k z:Nat) := NC (NL n.succ k→z=0) (NL k n→NX fun r=>NX fun x=>NX fun y=>NX fun w=>NC (k+r=n) (NC (Fact n x) (NC (Fact k y) (NC (Fact r w) (y*w*z=x)))))
theorem factVal {n z:Nat}(h:Fact n z):z=facNat n := by
  apply Decidable.byContradiction; intro no; apply h; intro a ha; apply ha; intro b hb; apply hb; intro h0 hr; apply hr; intro step hn
  apply no; apply (cellValue hn).trans
  have go : ∀ i, i≤n → get a b i=facNat i := by
    intro i; induction i with
    | zero => intro _; exact (cellValue h0).symm
    | succ i ih =>
      intro hi
      have h1 := ih (Nat.le_trans (Nat.le_succ _) hi)
      have h2 := cellValue (step i (get a b i) (nleTo hi) (cellRead a b i))
      exact h2.symm.trans (congrArg (fun t=>i.succ*t) h1)
  exact go n (Nat.le_refl _)
theorem chooseVal {n k z:Nat}(h:Choose n k z):z=chooseNat n k := by
  apply Decidable.byContradiction; intro no; apply h; intro hz ha
  match Nat.lt_or_ge n k with
  | .inl e => exact no ((hz (nleTo e)).trans (chooseEmpty e).symm)
  | .inr e =>
    apply ha (nleTo e); intro r hr; apply hr; intro x hx; apply hx; intro y hy; apply hy; intro w hw; apply hw; intro he more; apply more; intro hf more; apply more; intro hg more; apply more; intro hh eq
    have e1:=factVal hf; have e2:=factVal hg; have e3:=factVal hh
    rw [e1,e2,e3] at eq
    apply no
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (facPos k) (facPos r)) (eq.trans (facSplit n k r he).symm)
abbrev Coeff (n i z:Nat) := NX fun f=>NX fun g=>NX fun q=>NX fun h=>NC (Fact n f) (NC (Fact i.succ g) (NC (Peanlib.Compare.nQuot f g q) (NC (Choose n.succ i h) (z=q*h))))
def coeff (n i:Nat):Nat := facNat n/facNat i.succ*chooseNat n.succ i
theorem coeffVal {n i z:Nat}(h:Coeff n i z):z=coeff n i := by
  apply Decidable.byContradiction; intro no; apply h; intro f hf; apply hf; intro g hg; apply hg; intro q hq; apply hq; intro a ha; apply ha; intro Hf hs; apply hs; intro Hg hs; apply hs; intro Hq hs; apply hs; intro Ha eq
  have e1:=factVal Hf; have e2:=factVal Hg; have e3:=chooseVal Ha; have e4:=(Peanlib.Compare.ndivIff f g q).mp Hq
  apply no; rw [eq,e4,e1,e2,e3]; rfl
abbrev Term (a b n i z:Nat) := NX fun x=>NX fun c=>NC (Entry a b i x) (NC (Coeff n i c) (z=c*x))
def term (a b n i:Nat):Nat := coeff n i*get a b i
theorem termVal {a b n i z:Nat}(h:Term a b n i z):z=term a b n i := by
  apply Decidable.byContradiction; intro no; apply h; intro x hx; apply hx; intro c hc; apply hc; intro ex more; apply more; intro ec eq
  exact no (eq.trans (congrArg₂ Nat.mul (coeffVal ec) (cellValue ex)))
abbrev Sum (a b n l z:Nat) := NX fun c=>NX fun d=>NC (Entry c d 0 0) (NC (Entry c d l z) (∀ i,NL i.succ l →NX fun x=>NX fun y=>NC (Entry c d i x) (NC (Term a b n i y) (Entry c d i.succ (x+y)))))
def sumTo (f:Nat→Nat):Nat→Nat
 | 0 => 0
 | i+1 => sumTo f i + f i
theorem sumVal {a b n l z:Nat}(h:Sum a b n l z):z=sumTo (term a b n) l := by
  apply Decidable.byContradiction; intro no; apply h; intro c hc; apply hc; intro d hd; apply hd; intro h0 rest; apply rest; intro hl step
  apply no; apply (cellValue hl).trans
  have go : ∀ i,i≤l→get c d i=sumTo (term a b n) i := by
    intro i; induction i with
    | zero=>intro _; exact (cellValue h0).symm
    | succ i ih=>
      intro hi; have h1:=ih (Nat.le_trans (Nat.le_succ _) hi)
      apply Decidable.byContradiction; intro no
      apply step i (nleTo hi); intro x hx; apply hx; intro y hy; apply hy; intro ex rest; apply rest; intro ey ez
      apply no
      exact (cellValue ez).symm.trans (congrArg₂ Nat.add ((cellValue ex).trans h1) (termVal ey))
  exact go l (Nat.le_refl _)
abbrev Row (a b c d n p q:Nat):Prop := NC (p*q=0) (NX fun f=>NX fun u=>NX fun w=>NC (Fact n.succ f) (NC (Sum a b n n u) (NC (Sum c d n n w) (p+u=q+(f+w)))))
abbrev Valid (a b c d n:Nat):Prop := ∀ i p q,NL i.succ n→Entry a b i p→Entry c d i q→Row a b c d i p q
abbrev Bern (n p q:Nat):Prop := NX fun a=>NX fun b=>NX fun c=>NX fun d=>NC (Valid a b c d n.succ) (NC (Entry a b n p) (Entry c d n q))
theorem rowVal {a b c d n p q:Nat}(h:Row a b c d n p q):p+sumTo (term a b n) n=q+(facNat n.succ+sumTo (term c d n) n) := by
  apply Decidable.byContradiction; intro no; apply h; intro _ ex; apply ex; intro f hf; apply hf; intro u hu; apply hu; intro w hw; apply hw; intro ef rest; apply rest; intro eu rest; apply rest; intro ew eq
  apply no; rw [← sumVal eu,← sumVal ew,← factVal ef]; exact eq
end Peanlib.BernGraph
#print axioms Peanlib.BernGraph.factVal
#print axioms Peanlib.BernGraph.chooseVal
#print axioms Peanlib.BernGraph.coeffVal
#print axioms Peanlib.BernGraph.sumVal
#print axioms Peanlib.BernGraph.rowVal
