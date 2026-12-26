import NAInverseSupport
import NADifferenceSupport
namespace NormAddPA.RatValuation
open NormAddPA.Compare
theorem gcdPos (n d : Nat) (hd : d≠0) : 0<Nat.gcd n d := by
  apply Nat.pos_of_ne_zero
  intro e
  obtain ⟨q,h⟩ := (gcdGreatest n d).2.1
  exact hd (h.trans ((congrArg (· * q) e).trans (Nat.zero_mul q)))

theorem quotPos (g d : Nat) (h : g ∣ d) (hd : d≠0) : 0<d/g := by
  apply Nat.pos_of_ne_zero
  intro e
  exact hd ((mulQuot h).symm.trans ((congrArg (g * ·) e).trans (Nat.mul_zero g)))

theorem exactSuccDiv (a g : Nat) (hg : 0<g) (h : g ∣ a+1) :
    a/g+1=(a+1)/g := by
  cases g with
  | zero => exact False.elim (Nat.not_lt_zero _ hg)
  | succ k =>
    have e := mulQuot h
    have hp := quotPos k.succ (a+1) h (fun e => Nat.noConfusion e)
    cases eqQ : (a+1)/k.succ with
    | zero =>
      rw [eqQ] at hp
      exact False.elim (Nat.not_lt_zero _ hp)
    | succ t =>
      rw [eqQ] at e
      change ((k+1)*t+k).succ = a.succ at e
      have h1 : (k+1)*t+k=a := Nat.succ.inj e
      have h2 := (splitUnique (Nat.mod_lt a (Nat.succ_pos k)) (Nat.lt_succ_self k) ((splitNat (Nat.succ_pos k) a).trans h1.symm)).1
      exact congrArg Nat.succ h2

def zquot (z : Int) (g : Nat) : Int := Int.ediv z (Int.ofNat g)

theorem zquotAbs (z : Int) (g : Nat) (hp : 0<g) (h : g ∣ z.natAbs) :
    (zquot z g).natAbs = z.natAbs/g := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
    cases g with
    | zero => exact False.elim (Nat.not_lt_zero _ hp)
    | succ g => exact exactSuccDiv n g.succ hp h


 def g1 (q r : Rat) := Nat.gcd q.num.natAbs r.den
 def g2 (q r : Rat) := Nat.gcd r.num.natAbs q.den
 def mn (q r : Rat) : Int := zquot q.num (g1 q r) * zquot r.num (g2 q r)
 def md (q r : Rat) : Nat := (q.den / g2 q r) * (r.den / g1 q r)
 theorem numeratorNonzero (q : Rat) (h : q ≠ rint 0) : q.num.natAbs ≠ 0 := by
   intro e
   exact h (ratFields ((absZero q.num).mp e) (zeroDen q e))
 theorem nonzeroOfPos {n : Nat} (h : 0<n) : n≠0 := fun e => Nat.not_lt_zero _ (e ▸ h)
 theorem sumReorder (a b c d : Nat) : (a+b)+(c+d)=(b+d)+(a+c) := by
   calc
     (a+b)+(c+d) = (a+c)+(b+d) := Nat.add_add_add_comm _ _ _ _
     _ = (b+d)+(a+c) := Nat.add_comm _ _
 theorem sumReorder2 (a b c d : Nat) : (a+b)+(c+d)=(a+c)+(b+d) := Nat.add_add_add_comm _ _ _ _
end NormAddPA.RatValuation
#print axioms NormAddPA.RatValuation.zquotAbs
#print axioms NormAddPA.RatValuation.numeratorNonzero
#print axioms NormAddPA.RatValuation.sumReorder
#print axioms NormAddPA.RatValuation.sumReorder2
