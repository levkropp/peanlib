import FinTableBase
import BetaNative
namespace Peanlib.CloudGodel
open Peanlib.FinTableBase
abbrev FactG (n f:Nat) := NEx fun a=>NEx fun b=> NPair (Cell a b 0 1)
 (NPair (∀ j x:Nat, NLt j n→Cell a b j x→Cell a b j.succ (j.succ*x)) (Cell a b n f))
abbrev RowBound (A B n t:Nat) := ∀ j x:Nat, NLt j n→Cell A B j x→NLe x t
abbrev SupLast (A B n t:Nat) := (t≠n)→NEx fun j=>NPair (NLt j n) (Cell A B j t)
abbrev SupG (A B n t:Nat) := NPair (NLe n t) (NPair (RowBound A B n t) (SupLast A B n t))
abbrev ProdG (C D n f:Nat) := ∀ j x:Nat, NLt j n→Cell C D j x→Cell C D j.succ (x*modulus f j)
abbrev ModG (m a b:Nat) := NEx fun u=>NEx fun w=>a+m*u=b+m*w
abbrev CRTG (A B n f r:Nat) := ∀ j x:Nat, NLt j n→Cell A B j x→ModG (modulus f j) r x
abbrev TotalLaw := ∀ A B C D n t f P:Nat,SupG A B n t→FactG (t+1) f→Cell C D 0 1→ProdG C D n f→Cell C D n P→NEx fun r=>NPair (NLt r P) (CRTG A B n f r)
abbrev UniqueLaw := ∀ A B C D n t f P r w:Nat,SupG A B n t→FactG (t+1) f→Cell C D 0 1→ProdG C D n f→Cell C D n P→NLt r P→CRTG A B n f r→NLt w P→CRTG A B n f w→ r = w
abbrev ReadLaw := ∀ A B C D n t f P r i x:Nat,SupG A B n t→FactG (t+1) f→Cell C D 0 1→ProdG C D n f→Cell C D n P→NLt r P→CRTG A B n f r→NLt i n→Cell A B i x→Cell r f i x
abbrev BetaCoded := NPair AppendLaw (NPair (NPair TotalLaw UniqueLaw) ReadLaw)
abbrev BetaRaw := ∀ (l:List Nat)(i:Fin l.length),Nat.beta (Nat.unbeta l) i=l[i]
theorem neIff {p:Nat→Prop}: NEx p ↔ ∃ x,p x := by
  classical
  constructor
  · intro h
    by_contra no
    exact h (fun x hx => no ⟨x,hx⟩)
  · intro h no
    obtain ⟨x,hx⟩:=h
    exact no x hx
theorem npIff {p q:Prop}: NPair p q ↔ p∧q := by
  classical
  unfold NPair
  tauto
theorem cellRead {a b i x:Nat}: Cell a b i x ↔ x=a%modulus b i := by
  classical
  constructor
  · intro p
    obtain ⟨h,ex⟩:=npIff.mp p
    obtain ⟨q,eq⟩:=neIff.mp ex
    rw [eq,Nat.mul_comm q (modulus b i),Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_eq_of_lt ((nLtIff _ _).mp h),Nat.mod_eq_of_lt ((nLtIff _ _).mp h)]
  · intro h
    subst x
    exact npIff.mpr ⟨(nLtIff _ _).mpr (Nat.mod_lt _ (Nat.succ_pos _)),neIff.mpr ⟨a/modulus b i,by simpa only [Nat.mul_comm (a/modulus b i),Nat.add_comm] using (Nat.mod_add_div a (modulus b i)).symm⟩⟩
theorem modGIff {m a b:Nat}: ModG m a b ↔ Nat.ModEq m a b := by
  classical
  constructor
  · intro h
    obtain ⟨u,hu⟩:=neIff.mp h
    obtain ⟨w,e⟩:=neIff.mp hu
    change a%m=b%m
    have he:=congrArg (·%m) e
    simpa [Nat.add_mod,Nat.mul_mod_right] using he
  · intro h
    apply neIff.mpr
    refine ⟨b/m,neIff.mpr ⟨a/m,?_⟩⟩
    change a%m=b%m at h
    have ha:=Nat.mod_add_div a m
    have hb:=Nat.mod_add_div b m
    omega
def readData {m:Nat} (a:Fin m→Nat) (i:Nat) : Nat := if h:i<m then a ⟨i,h⟩ else 0
def finiteProd (f:Nat):Nat→Nat
 | 0=>1
 | n+1=>finiteProd f n*modulus f n
theorem factRealize (append:AppendLaw) (n:Nat) : FactG n (Nat.factorial n) := by
  intro no
  apply tableExists append Nat.factorial (n+1)
  intro a an
  apply an
  intro b ht
  apply no a
  intro deny
  apply deny b
  intro reject
  apply reject
  · exact ht 0 ((nLtIff _ _).mpr (Nat.succ_pos n))
  · intro next
    apply next
    · intro j x hj hx
      have hj0:NLt j (n+1) := (nLtIff _ _).mpr (Nat.lt_trans ((nLtIff _ _).mp hj) (Nat.lt_succ_self n))
      have ex:=cellUnique hx (ht j hj0)
      rw [ex]
      exact ht j.succ ((nLtIff _ _).mpr (Nat.succ_lt_succ ((nLtIff _ _).mp hj)))
    · exact ht n ((nLtIff _ _).mpr (Nat.lt_succ_self n))
theorem factValue {n f:Nat} (h:FactG n f) : f=Nat.factorial n := by
  classical
  obtain ⟨a,ha⟩:=neIff.mp h
  obtain ⟨b,hb⟩:=neIff.mp ha
  obtain ⟨base,more⟩:=npIff.mp hb
  obtain ⟨step,last⟩:=npIff.mp more
  have ht : ∀ j≤n, Cell a b j (Nat.factorial j) := by
    intro j
    induction j with
    | zero=>intro _; exact base
    | succ j ih=>intro hj; exact step j _ ((nLtIff _ _).mpr (Nat.lt_of_succ_le hj)) (ih (Nat.le_of_succ_le hj))
  exact cellUnique last (ht n (Nat.le_refl n))
theorem prodRealize {f C D n:Nat} (table:Table C D (n+1) (finiteProd f)) : Cell C D 0 1 ∧ ProdG C D n f ∧ Cell C D n (finiteProd f n) := by
  refine ⟨table 0 ((nLtIff _ _).mpr (Nat.succ_pos _)),?_,table n ((nLtIff _ _).mpr (Nat.lt_succ_self n))⟩
  intro j x hj hx
  have h: j<n := (nLtIff _ _).mp hj
  have e:=cellUnique hx (table j ((nLtIff _ _).mpr (Nat.lt_trans h (Nat.lt_succ_self n))))
  rw [e]
  exact table j.succ ((nLtIff _ _).mpr (Nat.succ_lt_succ h))
theorem prodValue {C D n f P:Nat} (hb:Cell C D 0 1) (hs:ProdG C D n f) (he:Cell C D n P) : P=finiteProd f n := by
  have ht : ∀ j≤n, Cell C D j (finiteProd f j) := by
    intro j
    induction j with
    | zero=>intro _; exact hb
    | succ j ih=>intro hj; exact hs j _ ((nLtIff _ _).mpr (Nat.lt_of_succ_le hj)) (ih (Nat.le_of_succ_le hj))
  exact cellUnique he (ht n (Nat.le_refl n))
end Peanlib.CloudGodel
