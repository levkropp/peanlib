import ListAntiFold
open Peanlib.ListAntiFold
namespace Peanlib.ListOppositeFold
universe u v w
set_option maxHeartbeats 0

def oppMulCF {M:Type u}[Monoid M](a b : Mᵐᵒᵖ):Mᵐᵒᵖ := MulOpposite.op (b.unop*a.unop)
def oppOneCF {M:Type u}[Monoid M]:Mᵐᵒᵖ := MulOpposite.op (1:M)
theorem oppLeftCF {M:Type u}[Monoid M](a:Mᵐᵒᵖ):oppMulCF oppOneCF a=a := congrArg MulOpposite.op (mul_one a.unop)
theorem oppRightCF {M:Type u}[Monoid M](a:Mᵐᵒᵖ):oppMulCF a oppOneCF=a := congrArg MulOpposite.op (one_mul a.unop)
theorem oppAssocCF {M:Type u}[Monoid M](a b c:Mᵐᵒᵖ):oppMulCF (oppMulCF a b) c=oppMulCF a (oppMulCF b c) := congrArg MulOpposite.op (mul_assoc c.unop b.unop a.unop).symm

theorem exact_op_list_prod {M:Type u}[Monoid M](l:List M):MulOpposite.op l.prod=((l.map MulOpposite.op).reverse).foldr oppMulCF oppOneCF :=
  antiFoldPA (·*·) oppMulCF 1 oppOneCF MulOpposite.op one_mul mul_one mul_assoc rfl (fun _ _=>rfl) l

theorem exact_unop_list_prod {M:Type u}[Monoid M](l:List Mᵐᵒᵖ):MulOpposite.unop (l.foldr oppMulCF oppOneCF)=(l.map MulOpposite.unop).reverse.prod :=
  antiFoldPA oppMulCF (·*·) oppOneCF 1 MulOpposite.unop oppLeftCF oppRightCF oppAssocCF rfl (fun _ _=>rfl) l

theorem exact_unop_map_list_prod {M:Type u}{N:Type v}[Monoid M][Monoid N]{F:Type w}[FunLike F M Nᵐᵒᵖ][MonoidHomClass F M Nᵐᵒᵖ](f:F)(l:List M):
    MulOpposite.unop (f l.prod)=(l.map (fun x=>MulOpposite.unop (f x))).reverse.prod :=
  antiFoldPA (·*·) (·*·) 1 1 (fun x=>MulOpposite.unop (f x)) one_mul mul_one mul_assoc
    (congrArg MulOpposite.unop (map_one f)) (fun a b=>congrArg MulOpposite.unop (map_mul f a b)) l
end Peanlib.ListOppositeFold
#print axioms Peanlib.ListOppositeFold.exact_op_list_prod
#print axioms Peanlib.ListOppositeFold.exact_unop_list_prod
#print axioms Peanlib.ListOppositeFold.exact_unop_map_list_prod
