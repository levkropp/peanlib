import ListAntiFold
open Peanlib.ListAntiFold Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.ListRelFold
universe u v
set_option maxHeartbeats 0

theorem foldRelIndexedPA {A:Type u}{B:Type v}(op:A→A→A)(oq:B→B→B)(a:A)(b:B)(R:A→B→Prop)(h:R a b)(step:∀ x y,R x y→∀ z w,R z w→R (op x z) (oq y w)) (l:List A)(r:List B)(e:l.length=r.length)(all:∀ i (hi:i<l.length)(hj:i<r.length),R (l.get ⟨i,hi⟩) (r.get ⟨i,hj⟩)) : R (l.foldr op a) (r.foldr oq b) := by
  induction l generalizing r with
  | nil=>cases r with | nil=>exact h | cons y r=>nomatch e
  | cons x l ih=>
    cases r with
    | nil=>nomatch e
    | cons y r=>
      apply step x y
      · exact all 0 ((nLtIff _ _).mp (zeroC C l.length)) ((nLtIff _ _).mp (zeroC C r.length))
      · apply ih r (Nat.succ.inj e)
        intro i hi hj
        exact all (i+1) ((nLtIff _ _).mp (shiftC C l.length i ((nLtIff _ _).mpr hi))) ((nLtIff _ _).mp (shiftC C r.length i ((nLtIff _ _).mpr hj)))

theorem exact_rel_prod {M:Type u}{N:Type v}[Monoid M][Monoid N]{R:M→N→Prop}(h:R 1 1)(hf:∀ x y,R x y→∀ z w,R z w→R (x*z) (y*w)) : ∀ l r,List.Forall₂ R l r→R l.prod r.prod := by
  intro l r hr
  exact foldRelIndexedPA (·*·) (·*·) 1 1 R h hf l r (permRelLenCF hr) (fun i hi hj=>permRelReadPA (unshiftC C) hr i hi hj)

theorem exact_rel_sum {M:Type u}{N:Type v}[AddMonoid M][AddMonoid N]{R:M→N→Prop}(h:R 0 0)(hf:∀ x y,R x y→∀ z w,R z w→R (x+z) (y+w)) : ∀ l r,List.Forall₂ R l r→R l.sum r.sum := by
  intro l r hr
  exact foldRelIndexedPA (·+·) (·+·) 0 0 R h hf l r (permRelLenCF hr) (fun i hi hj=>permRelReadPA (unshiftC C) hr i hi hj)
#print axioms exact_rel_prod
#print axioms exact_rel_sum
end Peanlib.ListRelFold
