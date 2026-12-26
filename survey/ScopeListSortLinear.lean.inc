namespace Peanlib.ScopeListSum
universe u
@[instance_reducible] def sortLinearPreorder {α:Type u} (g:LinearOrder α) : Preorder α := @PartialOrder.toPreorder α (@LinearOrder.toPartialOrder α g)
def sortLinearLE {α:Type u} (g:LinearOrder α) (a b:α) : Prop := @LE.le α (@Preorder.toLE α (sortLinearPreorder g)) a b
def sortLinearLT {α:Type u} (g:LinearOrder α) (a b:α) : Prop := @LT.lt α (@Preorder.toLT α (sortLinearPreorder g)) a b
@[instance_reducible] def sortLinearDecLE {α:Type u} (g:LinearOrder α) : DecidableRel (sortLinearLE g) := @LinearOrder.toDecidableLE α g
def sortLinearInsertionLE {α:Type u} (g:LinearOrder α) (l:List α) : List α := @List.insertionSort α (sortLinearLE g) (sortLinearDecLE g) l
def sortLinearInsertionGE {α:Type u} (g:LinearOrder α) (l:List α) : List α := @List.insertionSort α (fun a b=>sortLinearLE g b a) (fun a b=>sortLinearDecLE g b a) l
theorem sortLinearInsertionLEPA {α:Type u} (g:LinearOrder α) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List α) :
    @sortLECF α (sortLinearPreorder g) (sortLinearInsertionLE g l) := by
  let total : Std.Total (sortLinearLE g):=⟨@LinearOrder.le_total α g⟩
  let tr : IsTrans α (sortLinearLE g):=⟨@Preorder.le_trans α (sortLinearPreorder g)⟩
  exact (@sortLEPairPA α (sortLinearPreorder g) shift unshift zero strict _).mpr
    (@sortPairwisePA α shift zero (sortLinearLE g) (sortLinearDecLE g) total tr l)
theorem sortLinearInsertionGEPA {α:Type u} (g:LinearOrder α) (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (strict:SortStrict) (l:List α) :
    @sortGECF α (sortLinearPreorder g) (sortLinearInsertionGE g l) := by
  let total : Std.Total (fun a b=>sortLinearLE g b a):=⟨fun a b=>@LinearOrder.le_total α g b a⟩
  let tr : IsTrans α (fun a b=>sortLinearLE g b a):=⟨fun a b c h1 h2=>@Preorder.le_trans α (sortLinearPreorder g) c b a h2 h1⟩
  exact (@sortGEPairPA α (sortLinearPreorder g) shift unshift zero strict _).mpr
    (@sortPairwisePA α shift zero (fun a b=>sortLinearLE g b a) (fun a b=>sortLinearDecLE g b a) total tr l)
end Peanlib.ScopeListSum
