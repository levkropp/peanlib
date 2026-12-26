import CastListFold
open Peanlib.CastListFold Peanlib.FinBigOps Peanlib.FinTupleCons Peanlib.ScopeListSum Peanlib.MatrixDotFinite Peanlib.MatrixReflectionFinite Peanlib.FinNatRangeFold
namespace Peanlib.ListHomFold
universe x u v w
set_option maxHeartbeats 0

theorem finiteCastFoldNonempty {A:Type u}{B:Type v}(op:A→A→A)(opB:B→B→B)(e:A)(eB:B)(g:A→B)
    (lh:∀ x,op e x=x)(rh:∀ x,op x e=x)(assoc:∀ x y z,op (op x y) z=op x (op y z))
    (lhB:∀ x,opB eB x=x)(rhB:∀ x,opB x eB=x)(assocB:∀ x y z,opB (opB x y) z=opB x (opB y z))
    (gh:∀ x y,g (op x y)=opB (g x) (g y))(n:Nat)(f:Fin (n+1)→A) : g ((List.ofFn f).foldr op e)=(List.ofFn (fun i=>g (f i))).foldr opB eB := by
  induction n with
  | zero=>
    rw [ofFnSnocPA C 0 f,ofFnSnocPA C 0 (fun i=>g (f i))]
    change g (op (f (Fin.last 0)) e)=opB (g (f (Fin.last 0))) eB
    rw [rh,rhB]
  | succ n ih=>rw [ofFnSnocPA C (n+1) f,ofFnSnocPA C (n+1) (fun i=>g (f i)),foldSnoc op e lh rh assoc,foldSnoc opB eB lhB rhB assocB,gh,ih (fun i:Fin (n+1)=>f i.castSucc)]

theorem listCastFoldNonempty {A:Type u}{B:Type v}(op:A→A→A)(opB:B→B→B)(e:A)(eB:B)(g:A→B)
    (lh:∀ x,op e x=x)(rh:∀ x,op x e=x)(assoc:∀ x y z,op (op x y) z=op x (op y z))
    (lhB:∀ x,opB eB x=x)(rhB:∀ x,opB x eB=x)(assocB:∀ x y z,opB (opB x y) z=opB x (opB y z))
    (gh:∀ x y,g (op x y)=opB (g x) (g y))(l:List A)(hl:l≠[]) : g (l.foldr op e)=(l.map g).foldr opB eB := by
  cases l with
  | nil=>exact False.elim (hl rfl)
  | cons a l=>
    let s:=a::l
    have r:=ofFnInversePA (shiftC C) (unshiftC C) (zeroC C) s
    have m:=ofFnMapPA (shiftC C) (unshiftC C) (zeroC C) s.length s.get g
    calc
      _=g ((List.ofFn s.get).foldr op e) := congrArg (fun z=>g (z.foldr op e)) r.symm
      _=_ := finiteCastFoldNonempty op opB e eB g lh rh assoc lhB rhB assocB gh l.length s.get
      _=((List.ofFn s.get).map g).foldr opB eB := congrArg (fun z=>z.foldr opB eB) m
      _=_ := congrArg (fun z=>(z.map g).foldr opB eB) r

theorem mapComposeCF {A:Type u}{B:Type v}{D:Type w}(f:A→B)(g:B→D)(l:List A):(l.map f).map g=l.map (fun i=>g (f i)):=by
  induction l with | nil=>rfl | cons a l ih=>exact congrArg (g (f a)::·) ih

section Mul
variable {A:Type x}{M:Type u}{N:Type v}{P:Type w}

theorem exact_prod_hom [Monoid M][Monoid N](l:List M){F:Type w}[FunLike F M N][MonoidHomClass F M N](f:F) : (l.map f).prod=f l.prod :=
  (listCastFold (·*·) (·*·) 1 1 f one_mul mul_one mul_assoc one_mul mul_one mul_assoc (map_one f) (map_mul f) l).symm

theorem exact_prod_hom_nonempty [Monoid M][Monoid N]{l:List M}{F:Type w}[FunLike F M N][MulHomClass F M N](f:F)(hl:l≠[]) : (l.map f).prod=f l.prod :=
  (listCastFoldNonempty (·*·) (·*·) 1 1 f one_mul mul_one mul_assoc one_mul mul_one mul_assoc (map_mul f) l hl).symm

theorem pairProdCF [Monoid M][Monoid N](f:A→M)(g:A→N)(l:List A) : ((l.map (fun i=>(f i,g i))).foldr (fun a b : M×N=>(a.1*b.1,a.2*b.2)) (1,1))=((l.map f).prod,(l.map g).prod) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (fun z=> (f a*z.1,g a*z.2)) ih

theorem pairOneMulCF [Monoid M][Monoid N](p:M×N):(fun a b:M×N=>(a.1*b.1,a.2*b.2)) (1,1) p=p := by cases p;exact Prod.ext (one_mul _) (one_mul _)
theorem pairMulOneCF [Monoid M][Monoid N](p:M×N):(fun a b:M×N=>(a.1*b.1,a.2*b.2)) p (1,1)=p := by cases p;exact Prod.ext (mul_one _) (mul_one _)
theorem pairMulAssocCF [Monoid M][Monoid N](p q r:M×N):((p.1*q.1)*r.1,(p.2*q.2)*r.2)=(p.1*(q.1*r.1),p.2*(q.2*r.2)) := Prod.ext (mul_assoc _ _ _) (mul_assoc _ _ _)

theorem exact_prod_hom₂ [Monoid M][Monoid N][Monoid P](l:List A)(f:M→N→P)(hf:∀ a b c d,f (a*b) (c*d)=f a c*f b d)(hf':f 1 1=1)(f1:A→M)(f2:A→N): (l.map (fun i=>f (f1 i) (f2 i))).prod=f (l.map f1).prod (l.map f2).prod := by
  let q:=l.map (fun i=>(f1 i,f2 i));let g:=fun z:M×N=>f z.1 z.2
  have h:=listCastFold (fun a b:M×N=>(a.1*b.1,a.2*b.2)) (·*·) (1,1) 1 g pairOneMulCF pairMulOneCF pairMulAssocCF one_mul mul_one mul_assoc hf' (fun a b=>hf a.1 b.1 a.2 b.2) q
  rw [pairProdCF f1 f2 l] at h
  exact (congrArg List.prod (mapComposeCF (fun i=>(f1 i,f2 i)) g l).symm).trans h.symm

theorem exact_prod_hom₂_nonempty [Monoid M][Monoid N][Monoid P]{l:List A}(f:M→N→P)(hf:∀ a b c d,f (a*b) (c*d)=f a c*f b d)(f1:A→M)(f2:A→N)(hl:l≠[]): (l.map (fun i=>f (f1 i) (f2 i))).prod=f (l.map f1).prod (l.map f2).prod := by
  let q:=l.map (fun i=>(f1 i,f2 i));let g:=fun z:M×N=>f z.1 z.2
  have hq:q≠[]:=by cases l with | nil=>exact False.elim (hl rfl) | cons a l=>intro e;change (f1 a,f2 a)::(l.map (fun i=>(f1 i,f2 i)))=[] at e;cases e
  have h:=listCastFoldNonempty (fun a b:M×N=>(a.1*b.1,a.2*b.2)) (·*·) (1,1) 1 g pairOneMulCF pairMulOneCF pairMulAssocCF one_mul mul_one mul_assoc (fun a b=>hf a.1 b.1 a.2 b.2) q hq
  rw [pairProdCF f1 f2 l] at h
  exact (congrArg List.prod (mapComposeCF (fun i=>(f1 i,f2 i)) g l).symm).trans h.symm

theorem exact_prod_map_mul [CommMonoid M]{l:List A}{f g:A→M}: (l.map (fun i=>f i*g i)).prod=(l.map f).prod*(l.map g).prod :=
  exact_prod_hom₂ l (·*·) (fun a b c d=> (mul_assoc a b (c*d)).trans ((congrArg (a*·) ((mul_assoc b c d).symm.trans ((congrArg (·*d) (mul_comm b c)).trans (mul_assoc c b d)))).trans (mul_assoc a c (b*d)).symm)) (mul_one 1) f g

theorem exact_prod_map_hom [Monoid M][Monoid N](L:List A)(f:A→M){G:Type w}[FunLike G M N][MonoidHomClass G M N](g:G): (L.map (fun i=>g (f i))).prod=g (L.map f).prod :=
  (congrArg List.prod (mapComposeCF f g L).symm).trans (exact_prod_hom (L.map f) g)

theorem exact_map_list_prod [Monoid M][Monoid N]{F:Type w}[FunLike F M N][MonoidHomClass F M N](f:F)(l:List M): f l.prod=(l.map f).prod := (exact_prod_hom l f).symm

theorem exact_monoidHom_map_list_prod [Monoid M][Monoid N](f:M→*N)(l:List M):f l.prod=(l.map f).prod := (exact_prod_hom l f).symm

theorem exact_prod_range_succ [Monoid M](f:Nat→M)(n:Nat):((List.range (n+1)).map f).prod=((List.range n).map f).prod*f n := by
  rw [rangeMapOfFn (n+1) f,rangeMapOfFn n f,ofFnSnocPA C n (fun i:Fin (n+1)=>f i.val)]
  exact foldSnoc (·*·) 1 one_mul mul_one mul_assoc _ _

theorem exact_prod_range_succ' [Monoid M](f:Nat→M)(n:Nat):((List.range (n+1)).map f).prod=f 0*((List.range n).map (fun i=>f (i+1))).prod := by
  rw [rangeMapOfFn (n+1) f,rangeMapOfFn n (fun i=>f (i+1)),ofFnSuccCF]
  rfl
end Mul
section Add
variable {A:Type x}{M:Type u}{N:Type v}{P:Type w}

theorem exact_sum_hom [AddMonoid M][AddMonoid N](l:List M){F:Type w}[FunLike F M N][AddMonoidHomClass F M N](f:F) : (l.map f).sum=f l.sum :=
  (listCastFold (·+·) (·+·) 0 0 f zero_add add_zero add_assoc zero_add add_zero add_assoc (map_zero f) (map_add f) l).symm

theorem exact_sum_hom_nonempty [AddMonoid M][AddMonoid N]{l:List M}{F:Type w}[FunLike F M N][AddHomClass F M N](f:F)(hl:l≠[]) : (l.map f).sum=f l.sum :=
  (listCastFoldNonempty (·+·) (·+·) 0 0 f zero_add add_zero add_assoc zero_add add_zero add_assoc (map_add f) l hl).symm

theorem pairSumCF [AddMonoid M][AddMonoid N](f:A→M)(g:A→N)(l:List A) : ((l.map (fun i=>(f i,g i))).foldr (fun a b : M×N=>(a.1+b.1,a.2+b.2)) (0,0))=((l.map f).sum,(l.map g).sum) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (fun z=> (f a+z.1,g a+z.2)) ih

theorem pairZeroAddCF [AddMonoid M][AddMonoid N](p:M×N):(fun a b:M×N=>(a.1+b.1,a.2+b.2)) (0,0) p=p := by cases p;exact Prod.ext (zero_add _) (zero_add _)
theorem pairAddZeroCF [AddMonoid M][AddMonoid N](p:M×N):(fun a b:M×N=>(a.1+b.1,a.2+b.2)) p (0,0)=p := by cases p;exact Prod.ext (add_zero _) (add_zero _)
theorem pairAddAssocCF [AddMonoid M][AddMonoid N](p q r:M×N):((p.1+q.1)+r.1,(p.2+q.2)+r.2)=(p.1+(q.1+r.1),p.2+(q.2+r.2)) := Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)

theorem exact_sum_hom₂ [AddMonoid M][AddMonoid N][AddMonoid P](l:List A)(f:M→N→P)(hf:∀ a b c d,f (a+b) (c+d)=f a c+f b d)(hf':f 0 0=0)(f1:A→M)(f2:A→N): (l.map (fun i=>f (f1 i) (f2 i))).sum=f (l.map f1).sum (l.map f2).sum := by
  let q:=l.map (fun i=>(f1 i,f2 i));let g:=fun z:M×N=>f z.1 z.2
  have h:=listCastFold (fun a b:M×N=>(a.1+b.1,a.2+b.2)) (·+·) (0,0) 0 g pairZeroAddCF pairAddZeroCF pairAddAssocCF zero_add add_zero add_assoc hf' (fun a b=>hf a.1 b.1 a.2 b.2) q
  rw [pairSumCF f1 f2 l] at h
  exact (congrArg List.sum (mapComposeCF (fun i=>(f1 i,f2 i)) g l).symm).trans h.symm

theorem exact_sum_hom₂_nonempty [AddMonoid M][AddMonoid N][AddMonoid P]{l:List A}(f:M→N→P)(hf:∀ a b c d,f (a+b) (c+d)=f a c+f b d)(f1:A→M)(f2:A→N)(hl:l≠[]): (l.map (fun i=>f (f1 i) (f2 i))).sum=f (l.map f1).sum (l.map f2).sum := by
  let q:=l.map (fun i=>(f1 i,f2 i));let g:=fun z:M×N=>f z.1 z.2
  have hq:q≠[]:=by cases l with | nil=>exact False.elim (hl rfl) | cons a l=>intro e;change (f1 a,f2 a)::(l.map (fun i=>(f1 i,f2 i)))=[] at e;cases e
  have h:=listCastFoldNonempty (fun a b:M×N=>(a.1+b.1,a.2+b.2)) (·+·) (0,0) 0 g pairZeroAddCF pairAddZeroCF pairAddAssocCF zero_add add_zero add_assoc (fun a b=>hf a.1 b.1 a.2 b.2) q hq
  rw [pairSumCF f1 f2 l] at h
  exact (congrArg List.sum (mapComposeCF (fun i=>(f1 i,f2 i)) g l).symm).trans h.symm

theorem exact_sum_map_add [AddCommMonoid M]{l:List A}{f g:A→M}: (l.map (fun i=>f i+g i)).sum=(l.map f).sum+(l.map g).sum :=
  exact_sum_hom₂ l (·+·) (fun a b c d=> (add_assoc a b (c+d)).trans ((congrArg (a+·) ((add_assoc b c d).symm.trans ((congrArg (·+d) (add_comm b c)).trans (add_assoc c b d)))).trans (add_assoc a c (b+d)).symm)) (add_zero 0) f g

theorem exact_sum_map_hom [AddMonoid M][AddMonoid N](L:List A)(f:A→M){G:Type w}[FunLike G M N][AddMonoidHomClass G M N](g:G): (L.map (fun i=>g (f i))).sum=g (L.map f).sum :=
  (congrArg List.sum (mapComposeCF f g L).symm).trans (exact_sum_hom (L.map f) g)

theorem exact_map_list_sum [AddMonoid M][AddMonoid N]{F:Type w}[FunLike F M N][AddMonoidHomClass F M N](f:F)(l:List M): f l.sum=(l.map f).sum := (exact_sum_hom l f).symm

theorem exact_addMonoidHom_map_list_sum [AddMonoid M][AddMonoid N](f:M→+N)(l:List M):f l.sum=(l.map f).sum := (exact_sum_hom l f).symm

theorem exact_sum_range_succ [AddMonoid M](f:Nat→M)(n:Nat):((List.range (n+1)).map f).sum=((List.range n).map f).sum+f n := by
  rw [rangeMapOfFn (n+1) f,rangeMapOfFn n f,ofFnSnocPA C n (fun i:Fin (n+1)=>f i.val)]
  exact foldSnoc (·+·) 0 zero_add add_zero add_assoc _ _

theorem exact_sum_range_succ' [AddMonoid M](f:Nat→M)(n:Nat):((List.range (n+1)).map f).sum=f 0+((List.range n).map (fun i=>f (i+1))).sum := by
  rw [rangeMapOfFn (n+1) f,rangeMapOfFn n (fun i=>f (i+1)),ofFnSuccCF]
  rfl
end Add
end Peanlib.ListHomFold
#print axioms Peanlib.ListHomFold.exact_prod_hom
#print axioms Peanlib.ListHomFold.exact_prod_hom_nonempty
#print axioms Peanlib.ListHomFold.exact_prod_hom₂
#print axioms Peanlib.ListHomFold.exact_prod_hom₂_nonempty
#print axioms Peanlib.ListHomFold.exact_prod_map_mul
#print axioms Peanlib.ListHomFold.exact_prod_map_hom
#print axioms Peanlib.ListHomFold.exact_map_list_prod
#print axioms Peanlib.ListHomFold.exact_monoidHom_map_list_prod
#print axioms Peanlib.ListHomFold.exact_prod_range_succ
#print axioms Peanlib.ListHomFold.exact_prod_range_succ'
#print axioms Peanlib.ListHomFold.exact_sum_hom
#print axioms Peanlib.ListHomFold.exact_sum_hom_nonempty
#print axioms Peanlib.ListHomFold.exact_sum_hom₂
#print axioms Peanlib.ListHomFold.exact_sum_hom₂_nonempty
#print axioms Peanlib.ListHomFold.exact_sum_map_add
#print axioms Peanlib.ListHomFold.exact_sum_map_hom
#print axioms Peanlib.ListHomFold.exact_map_list_sum
#print axioms Peanlib.ListHomFold.exact_addMonoidHom_map_list_sum
#print axioms Peanlib.ListHomFold.exact_sum_range_succ
#print axioms Peanlib.ListHomFold.exact_sum_range_succ'
