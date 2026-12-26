import ListZipFold
open Peanlib.CastListFold Peanlib.ListZipFold Peanlib.ListHomFold Peanlib.FinBigOps Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinNatRangeFold
namespace Peanlib.ListFilterFold
universe u v
set_option maxHeartbeats 0

theorem filterAppendCF {A:Type u}(p:A→Bool)(l r:List A):(l++r).filter p=l.filter p++r.filter p := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (match p a with | true=>a::(l++r).filter p | false=>(l++r).filter p)=(match p a with | true=>a::l.filter p | false=>l.filter p)++r.filter p
    cases h:p a with | false=>exact ih | true=>exact congrArg (List.cons a) ih

def selectedMap {A:Type u}{B:Type v}(p:A→Bool)(f:A→B)(l:List A):List B:=(l.filter p).map f

theorem appendNilCF {A:Type u}(l:List A):l++[]=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (a::·) ih

theorem selectedSnocCF {A:Type u}{B:Type v}(p:A→Bool)(f:A→B)(l:List A)(a:A):selectedMap p f (l++[a])=match p a with | true=>selectedMap p f l++[f a] | false=>selectedMap p f l := by
  unfold selectedMap
  rw [filterAppendCF,mapAppendCF]
  change (l.filter p).map f ++ (match p a with | true=>[a] | false=>[]).map f = _
  cases h:p a with
  | true=>rfl
  | false=>exact appendNilCF _

theorem mapPointwiseCF {A:Type u}{B:Type v}(f g:A→B)(l:List A)(h:∀ a,f a=g a):l.map f=l.map g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact (congrArg (fun z=>z::l.map f) (h a)).trans (congrArg (g a::·) ih)
theorem filterPointwiseCF {A:Type u}(p q:A→Bool)(l:List A)(h:∀ a,p a=q a):l.filter p=l.filter q := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (match p a with | true=>a::l.filter p | false=>l.filter p)=(match q a with | true=>a::l.filter q | false=>l.filter q)
    rw [h a,ih]

theorem partitionOfFnPA {A:Type u}{B:Type v}(op:B→B→B)(e:B)(lh:∀ a,op e a=a)(rh:∀ a,op a e=a)(assoc:∀ a b c,op (op a b) c=op a (op b c))(comm:∀ a b,op a b=op b a)(p:A→Bool)(f g:A→B)(n:Nat)(v:Fin n→A): ((List.ofFn v).map (fun a=>if p a then f a else g a)).foldr op e=op ((selectedMap p f (List.ofFn v)).foldr op e) ((selectedMap (fun a=>!(p a)) g (List.ofFn v)).foldr op e) := by
  induction n with
  | zero=>exact (lh _).symm
  | succ n ih=>
    let l:=List.ofFn (fun i:Fin n=>v i.castSucc);let a:=v (Fin.last n)
    rw [ofFnSnocPA C n v]
    change ((l++[a]).map (fun a=>if p a then f a else g a)).foldr op e=op ((selectedMap p f (l++[a])).foldr op e) ((selectedMap (fun a=>!(p a)) g (l++[a])).foldr op e)
    rw [mapAppendCF,selectedSnocCF p f l a,selectedSnocCF (fun a=>!(p a)) g l a]
    change ((l.map (fun a=>if p a then f a else g a))++[if p a then f a else g a]).foldr op e=_
    rw [foldSnoc op e lh rh assoc,ih (fun i:Fin n=>v i.castSucc)]
    cases h:p a with
    | false=>change op (op ((selectedMap p f l).foldr op e) ((selectedMap (fun a=>!(p a)) g l).foldr op e)) (g a)=op ((selectedMap p f l).foldr op e) (((selectedMap (fun a=>!(p a)) g l)++[g a]).foldr op e);rw [foldSnoc op e lh rh assoc];exact assoc _ _ _
    | true=>change op (op ((selectedMap p f l).foldr op e) ((selectedMap (fun a=>!(p a)) g l).foldr op e)) (f a)=op (((selectedMap p f l)++[f a]).foldr op e) ((selectedMap (fun a=>!(p a)) g l).foldr op e);rw [foldSnoc op e lh rh assoc];exact (assoc _ _ _).trans ((congrArg (op ((selectedMap p f l).foldr op e)) (comm _ _)).trans (assoc _ _ _).symm)

theorem partitionListPA {A:Type u}{B:Type v}(op:B→B→B)(e:B)(lh:∀ a,op e a=a)(rh:∀ a,op a e=a)(assoc:∀ a b c,op (op a b) c=op a (op b c))(comm:∀ a b,op a b=op b a)(p:A→Bool)(f g:A→B)(l:List A): (l.map (fun a=>if p a then f a else g a)).foldr op e=op ((selectedMap p f l).foldr op e) ((selectedMap (fun a=>!(p a)) g l).foldr op e) :=
  ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) l ▸ partitionOfFnPA op e lh rh assoc comm p f g l.length l.get

theorem decideIteCF {B:Type v}(P:Prop)(d:Decidable P)(x y:B): @ite B P d x y=(if @decide P d then x else y) := by cases d <;> rfl
theorem decideNotCF (P:Prop)[d:Decidable P]: (!(@decide P d))=decide (¬P) := by cases d <;> rfl
theorem iteSelfCF {B:Type v}(P:Prop)(d:Decidable P)(x:B):@ite B P d x x=x := by cases d <;> rfl

theorem partitionPropPA {A:Type u}{B:Type v}(op:B→B→B)(e:B)(lh:∀ a,op e a=a)(rh:∀ a,op a e=a)(assoc:∀ a b c,op (op a b) c=op a (op b c))(comm:∀ a b,op a b=op b a)(p:A→Prop)[DecidablePred p](f g:A→B)(l:List A): (l.map (fun a=>if p a then f a else g a)).foldr op e=op ((selectedMap (fun a=>decide (p a)) f l).foldr op e) ((selectedMap (fun a=>decide (¬p a)) g l).foldr op e) := by
  have hm:=mapPointwiseCF (fun a=>if p a then f a else g a) (fun a=>if decide (p a) then f a else g a) l (fun a=>decideIteCF (p a) inferInstance (f a) (g a))
  have hn:=filterPointwiseCF (fun a=>!(decide (p a))) (fun a=>decide (¬p a)) l (fun a=>decideNotCF (p a))
  rw [hm,partitionListPA op e lh rh assoc comm (fun a=>decide (p a)) f g l]
  exact congrArg (fun r=>op ((selectedMap (fun a=>decide (p a)) f l).foldr op e) ((r.map g).foldr op e)) hn

section Mul
variable {A:Type u}{M:Type v}[CommMonoid M]
theorem exact_prod_map_ite (p:A→Prop)[DecidablePred p](f g:A→M)(l:List A): (l.map (fun a=>if p a then f a else g a)).prod=((l.filter (fun a=>decide (p a))).map f).prod*((l.filter (fun a=>decide (¬p a))).map g).prod := partitionPropPA (·*·) 1 one_mul mul_one mul_assoc mul_comm p f g l

theorem exact_prod_map_filter_mul_prod_map_filter_not (p:A→Prop)[DecidablePred p](f:A→M)(l:List A):((l.filter (fun a=>decide (p a))).map f).prod*((l.filter (fun a=>decide (¬p a))).map f).prod=(l.map f).prod :=
  (exact_prod_map_ite p f f l).symm.trans (congrArg List.prod (mapPointwiseCF (fun a=>if p a then f a else f a) f l (fun a=>iteSelfCF (p a) inferInstance (f a))))
end Mul
section Add
variable {A:Type u}{M:Type v}[AddCommMonoid M]
theorem exact_sum_map_ite (p:A→Prop)[DecidablePred p](f g:A→M)(l:List A): (l.map (fun a=>if p a then f a else g a)).sum=((l.filter (fun a=>decide (p a))).map f).sum+((l.filter (fun a=>decide (¬p a))).map g).sum := partitionPropPA (·+·) 0 zero_add add_zero add_assoc add_comm p f g l

theorem exact_sum_map_filter_add_sum_map_filter_not (p:A→Prop)[DecidablePred p](f:A→M)(l:List A):((l.filter (fun a=>decide (p a))).map f).sum+((l.filter (fun a=>decide (¬p a))).map f).sum=(l.map f).sum :=
  (exact_sum_map_ite p f f l).symm.trans (congrArg List.sum (mapPointwiseCF (fun a=>if p a then f a else f a) f l (fun a=>iteSelfCF (p a) inferInstance (f a))))
end Add
end Peanlib.ListFilterFold
#print axioms Peanlib.ListFilterFold.exact_prod_map_ite
#print axioms Peanlib.ListFilterFold.exact_prod_map_filter_mul_prod_map_filter_not
#print axioms Peanlib.ListFilterFold.exact_sum_map_ite
#print axioms Peanlib.ListFilterFold.exact_sum_map_filter_add_sum_map_filter_not
#print axioms Peanlib.ListFilterFold.filterAppendCF
#print axioms Peanlib.ListFilterFold.partitionOfFnPA
#print axioms Peanlib.ListFilterFold.partitionPropPA
#print axioms Peanlib.ListFilterFold.decideNotCF
#print axioms List.filter_cons
