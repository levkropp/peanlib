import ListOrderFold
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
open Peanlib.ListAntiFold Peanlib.ListFinitePredPower Peanlib.ListRelFold Peanlib.ListOrderFold Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite
namespace Peanlib.ListPositiveOrderFold
universe u v w
set_option maxHeartbeats 0

section PositiveWeak
variable {R:Type u}[CommMonoidWithZero R][PartialOrder R][ZeroLEOneClass R][PosMulMono R]
theorem exact_prod_nonneg {s:List R}(h:∀ a∈s,0≤a):0≤s.prod :=
  foldPredIndexedPA (·*·) 1 (fun a=>(0:R)≤a) (fun a b ha hb=>mul_nonneg ha hb) zero_le_one s (fun i=>h _ (basicGetMemPA (unshiftC C) s i))

theorem exact_one_le_prod {s:List R}(h:∀ a∈s,1≤a):1≤s.prod :=
  foldPredIndexedPA (·*·) 1 (fun a=>(1:R)≤a) (fun a b ha hb=>one_le_mul_of_one_le_of_one_le ha hb) (le_refl _) s (fun i=>h _ (basicGetMemPA (unshiftC C) s i))

theorem mappedNonnegPA {I:Type v}(f:I→R)(s:List I)(h:∀ i∈s,0≤f i):0≤(s.map f).prod := by
  apply foldPredIndexedPA (·*·) 1 (fun a=>(0:R)≤a) (fun a b ha hb=>mul_nonneg ha hb) zero_le_one (s.map f)
  intro i
  have hi:i.val<s.length:=(basicMapLengthCF f s) ▸ i.isLt
  exact (basicMapReadPA (unshiftC C) f s i.val hi i.isLt) ▸ h _ (basicGetMemPA (unshiftC C) s ⟨i.val,hi⟩)

theorem mulMonoNonnegativeCF (a b c d:R)(ha:a≤b)(hc:c≤d)(hc0:0≤c)(hb0:0≤b):a*c≤b*d := by
  have h0:c*a≤c*b:=mul_le_mul_of_nonneg_left ha hc0
  rw [mul_comm c a,mul_comm c b] at h0
  exact le_trans h0 (mul_le_mul_of_nonneg_left hc hb0)

theorem weakMapFoldIndexedPA {I:Type v}(f g:I→R)(s:List I)(h0:∀ i:Fin s.length,0≤f (s.get i))(h:∀ i:Fin s.length,f (s.get i)≤g (s.get i)):(s.map f).prod≤(s.map g).prod := by
  induction s with
  | nil=>exact le_refl _
  | cons a s ih=>
    let iz:Fin (a::s).length:=⟨0,(nLtIff _ _).mp (zeroC C s.length)⟩
    let up:(Fin s.length → Fin (a::s).length):=fun i=>⟨i.val+1,(nLtIff _ _).mp (shiftC C s.length i.val ((nLtIff _ _).mpr i.isLt))⟩
    have hn:∀ i:Fin s.length,0≤f (s.get i):=fun i=>h0 (up i)
    have hm:∀ i:Fin s.length,f (s.get i)≤g (s.get i):=fun i=>h (up i)
    have ha:0≤f a:=h0 iz
    have hb:f a≤g a:=h iz
    exact mulMonoNonnegativeCF _ _ _ _ hb (ih hn hm) (mappedNonnegPA f s (fun i hi=>by obtain ⟨j,e⟩:=basicMemGetPA (shiftC C) (zeroC C) hi;exact e ▸ hn j)) (le_trans ha hb)

theorem exact_prod_map_le_prod_map₀ {I:Type v}{s:List I}(f g:I→R)(h0:∀ i∈s,0≤f i)(h:∀ i∈s,f i≤g i):(s.map f).prod≤(s.map g).prod :=
  weakMapFoldIndexedPA f g s (fun i=>h0 _ (basicGetMemPA (unshiftC C) s i)) (fun i=>h _ (basicGetMemPA (unshiftC C) s i))

theorem exact_prod_map_le_pow_length₀ {F:Type v}{L:Type w}[FunLike F L R]{f:F}{r:R}{t:List L}(hf0:∀ x∈t,0≤f x)(hf:∀ x∈t,f x≤r):(t.map f).prod≤r^t.length := by
  have e:(t.map (fun _:L=>r))=List.replicate t.length r:=by
    rw [←ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) t,←ofFnMapPA (shiftC C) (unshiftC C) (zeroC C),ofFnConstPA (shiftC C) (unshiftC C) (zeroC C),ofFnLenCF]
  have h:=exact_prod_map_le_prod_map₀ (fun x=>f x) (fun _=>r) hf0 hf
  rw [e,exact_prod_replicate] at h
  exact h
end PositiveWeak

section PositiveStrict
variable {R:Type u}[CommMonoidWithZero R][PartialOrder R][ZeroLEOneClass R][PosMulStrictMono R][NeZero (1:R)]
theorem exact_prod_pos {s:List R}(h:∀ a∈s,0<a):0<s.prod :=
  foldPredIndexedPA (·*·) 1 (fun a=>(0:R)<a) (fun a b ha hb=>mul_pos ha hb) (lt_of_le_of_ne zero_le_one (fun e=>NeZero.ne (1:R) e.symm)) s (fun i=>h _ (basicGetMemPA (unshiftC C) s i))

theorem mappedPosPA {I:Type v}(f:I→R)(s:List I)(h:∀ i∈s,0<f i):0<(s.map f).prod := by
  apply foldPredIndexedPA (·*·) 1 (fun a=>(0:R)<a) (fun a b ha hb=>mul_pos ha hb) (lt_of_le_of_ne zero_le_one (fun e=>NeZero.ne (1:R) e.symm)) (s.map f)
  intro i
  have hi:i.val<s.length:=(basicMapLengthCF f s) ▸ i.isLt
  exact (basicMapReadPA (unshiftC C) f s i.val hi i.isLt) ▸ h _ (basicGetMemPA (unshiftC C) s ⟨i.val,hi⟩)

theorem exact_prod_map_lt_prod_map {I:Type v}{s:List I}(hs:s≠[])(f g:I→R)(h0:∀ i∈s,0<f i)(h:∀ i∈s,f i<g i):(s.map f).prod<(s.map g).prod := by
  induction s with
  | nil=>exact False.elim (hs rfl)
  | cons a s ih=>
    let iz:Fin (a::s).length:=⟨0,(nLtIff _ _).mp (zeroC C s.length)⟩
    have hh:f a<g a:=h _ (basicGetMemPA (unshiftC C) (a::s) iz)
    have ha:0<f a:=h0 _ (basicGetMemPA (unshiftC C) (a::s) iz)
    have ht:∀ i∈s,0<f i:=fun i hi=>h0 i (.tail _ hi)
    have hm:∀ i∈s,f i<g i:=fun i hi=>h i (.tail _ hi)
    have hpos:=mappedPosPA f s ht
    have hlt:((s.map f).prod)*f a<((s.map f).prod)*g a:=mul_lt_mul_of_pos_left hh hpos
    rw [mul_comm ((s.map f).prod) (f a),mul_comm ((s.map f).prod) (g a)] at hlt
    cases s with
    | nil=>change f a*1<g a*1;rw [mul_one,mul_one];exact hh
    | cons b s=>
      have tailStrict:=ih (fun e=>nomatch e) ht hm
      exact lt_trans hlt (mul_lt_mul_of_pos_left tailStrict (lt_trans ha hh))

end PositiveStrict
#print axioms exact_prod_nonneg
#print axioms exact_one_le_prod
#print axioms exact_prod_map_le_prod_map₀
#print axioms exact_prod_map_le_pow_length₀
#print axioms exact_prod_pos
#print axioms exact_prod_map_lt_prod_map
end Peanlib.ListPositiveOrderFold
