namespace Peanlib.ScopeListSum
universe u v w z
theorem rotAccumLen {α:Type u} {β:Type v} {σ:Type w} (f:α→σ→σ×β) (l:List α) (s:σ) :
    (List.mapAccumr f l s).2.length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg Nat.succ ih
theorem rotAccumTwoLen {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} (f:α→β→σ→σ×γ) (x:List α) (y:List β) (s:σ) (h:x.length=y.length) :
    (List.mapAccumr₂ f x y s).2.length=x.length := by
  induction x generalizing y with
  | nil=>rfl
  | cons a l ih=>cases y with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons b r=>exact congrArg Nat.succ (ih r (Nat.succ.inj h))
def vecAccum {α:Type u} {β:Type v} {σ:Type w} {n:Nat} (f:α→σ→σ×β) (x:Vect α n) (s:σ) : σ×Vect β n :=
  let r:=List.mapAccumr f x.val s
  (r.1,⟨r.2,(rotAccumLen f x.val s).trans x.property⟩)
def vecAccumTwo {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (f:α→β→σ→σ×γ) (x:Vect α n) (y:Vect β n) (s:σ) : σ×Vect γ n :=
  let r:=List.mapAccumr₂ f x.val y.val s
  (r.1,⟨r.2,(rotAccumTwoLen f x.val y.val s (x.property.trans y.property.symm)).trans x.property⟩)
theorem vecAccumProdExt {α:Type u} {σ:Type v} {n:Nat} (outside:VecOutside) (r q:σ×Vect α n) (h:r.1=q.1) (e:r.2.toList=q.2.toList) : r=q := by
  cases r with
  | mk a x=>cases q with
    | mk b y=>change a=b at h;cases h;exact congrArg (Prod.mk a) (vecToListInjective outside x y e)
theorem vecAccumNilVal {α:Type u} {β:Type v} {σ:Type w} (outside:VecOutside) (f:α→σ→σ×β) (s:σ) :
    vecAccum f List.Vector.nil s=(s,List.Vector.nil) :=
  vecAccumProdExt outside _ _ rfl rfl
theorem vecAccumTwoNilVal {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} (outside:VecOutside) (f:α→β→σ→σ×γ) (s:σ) :
    vecAccumTwo f List.Vector.nil List.Vector.nil s=(s,List.Vector.nil) :=
  vecAccumProdExt outside _ _ rfl rfl
theorem vecAccumConsVal {α:Type u} {β:Type v} {σ:Type w} {n:Nat} (outside:VecOutside) (f:α→σ→σ×β) (x:α) (v:Vect α n) (s:σ) :
    vecAccum f (List.Vector.cons x v) s=let r:=vecAccum f v s;let q:=f x r.1;(q.1,List.Vector.cons q.2 r.2) :=
  vecAccumProdExt outside _ _ rfl rfl
theorem vecAccumTwoConsVal {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (outside:VecOutside) (f:α→β→σ→σ×γ) (x:α) (y:β) (v:Vect α n) (r:Vect β n) (s:σ) :
    vecAccumTwo f (List.Vector.cons x v) (List.Vector.cons y r) s=let q:=vecAccumTwo f v r s;let t:=f x y q.1;(t.1,List.Vector.cons t.2 q.2) :=
  vecAccumProdExt outside _ _ rfl rfl
def vecSnoc {α:Type u} {n:Nat} (xs:Vect α n) (x:α) : Vect α (n+1) := vecAppend xs (List.Vector.cons x List.Vector.nil)
theorem vecSnocConsVal {α:Type u} {n:Nat} (outside:VecOutside) (xs:Vect α n) (x y:α) :
    vecSnoc (List.Vector.cons x xs) y=List.Vector.cons x (vecSnoc xs y) :=
  vecToListInjective outside _ _ rfl
theorem vecSnocNilVal {α:Type u} (outside:VecOutside) (x:α) :
    vecSnoc List.Vector.nil x=List.Vector.cons x List.Vector.nil :=
  vecToListInjective outside _ _ rfl
theorem vecReverseConsVal {α:Type u} {n:Nat} (outside:VecOutside) (xs:Vect α n) (x:α) :
    vecReverse (List.Vector.cons x xs)=vecSnoc (vecReverse xs) x :=
  vecToListInjective outside _ _ (rotReverseCons x xs.val)
theorem vecReverseSnocVal {α:Type u} {n:Nat} (outside:VecOutside) (xs:Vect α n) (x:α) :
    vecReverse (vecSnoc xs x)=List.Vector.cons x (vecReverse xs) := by
  apply vecToListInjective outside
  change (xs.val++[x]).reverse=x::xs.val.reverse
  have e:(xs.val.reverse.reverse++[x]).reverse=x::xs.val.reverse := by
    rw [←rotReverseCons]
    exact rotRevInv (x::xs.val.reverse)
  rw [rotRevInv] at e
  exact e
theorem rotMapSnoc {α:Type u} {β:Type v} (f:α→β) (l:List α) (x:α) :
    (l++[x]).map f=l.map f++[f x] := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons (f a)) ih
theorem vecMapSnocVal {α:Type u} {β:Type v} {n:Nat} (outside:VecOutside) (xs:Vect α n) (x:α) (f:α→β) :
    vecMap f (vecSnoc xs x)=vecSnoc (vecMap f xs) (f x) :=
  vecToListInjective outside _ _ (rotMapSnoc f xs.val x)
theorem rotZipSnoc {α:Type u} {β:Type v} {γ:Type w} (f:α→β→γ) (l:List α) (r:List β) (x:α) (y:β) (h:l.length=r.length) :
    List.zipWith f (l++[x]) (r++[y])=List.zipWith f l r++[f x y] := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion h)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons b r=>exact congrArg (List.cons (f a b)) (ih r (Nat.succ.inj h))
theorem vecMapTwoSnocVal {α:Type u} {β:Type v} {γ:Type w} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (x:α) (y:β) (f:α→β→γ) :
    vecMapTwo f (vecSnoc xs x) (vecSnoc ys y)=vecSnoc (vecMapTwo f xs ys) (f x y) :=
  vecToListInjective outside _ _ (rotZipSnoc f xs.val ys.val x y ((vecLenValue len xs).trans (vecLenValue len ys).symm))
theorem rotAccumSnoc {α:Type u} {β:Type v} {σ:Type w} (f:α→σ→σ×β) (l:List α) (x:α) (s:σ) :
    List.mapAccumr f (l++[x]) s=let q:=f x s;let r:=List.mapAccumr f l q.1;(r.1,r.2++[q.2]) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change (let r:=List.mapAccumr f (l++[x]) s;let q:=f a r.1;(q.1,q.2::r.2))=_
    rw [ih]
    rfl
theorem rotAccumTwoSnoc {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} (f:α→β→σ→σ×γ) (l:List α) (r:List β) (x:α) (y:β) (s:σ) (h:l.length=r.length) :
    List.mapAccumr₂ f (l++[x]) (r++[y]) s=let q:=f x y s;let t:=List.mapAccumr₂ f l r q.1;(t.1,t.2++[q.2]) := by
  induction l generalizing r with
  | nil=>cases r with
    | nil=>rfl
    | cons a r=>exact False.elim (Nat.noConfusion h)
  | cons a l ih=>cases r with
    | nil=>exact False.elim (Nat.noConfusion h)
    | cons b r=>
      change (let r:=List.mapAccumr₂ f (l++[x]) (r++[y]) s;let q:=f a b r.1;(q.1,q.2::r.2))=_
      rw [ih r (Nat.succ.inj h)]
      rfl
theorem vecAccumSnocVal {α:Type u} {β:Type v} {σ:Type w} {n:Nat} (outside:VecOutside) (xs:Vect α n) (x:α) (f:α→σ→σ×β) (s:σ) :
    vecAccum f (vecSnoc xs x) s=let q:=f x s;let r:=vecAccum f xs q.1;(r.1,vecSnoc r.2 q.2) := by
  have h:=rotAccumSnoc f xs.val x s
  have hf:=congrArg (fun (r:σ×List β)=>r.1) h
  have hs:=congrArg (fun (r:σ×List β)=>r.2) h
  exact vecAccumProdExt outside _ _ hf hs
theorem vecAccumTwoSnocVal {α:Type u} {β:Type v} {γ:Type w} {σ:Type z} {n:Nat} (len:VecLenUnique) (outside:VecOutside) (xs:Vect α n) (ys:Vect β n) (x:α) (y:β) (f:α→β→σ→σ×γ) (s:σ) :
    vecAccumTwo f (vecSnoc xs x) (vecSnoc ys y) s=let q:=f x y s;let r:=vecAccumTwo f xs ys q.1;(r.1,vecSnoc r.2 q.2) := by
  have h:=rotAccumTwoSnoc f xs.val ys.val x y s ((vecLenValue len xs).trans (vecLenValue len ys).symm)
  have hf:=congrArg (fun (r:σ×List γ)=>r.1) h
  have hs:=congrArg (fun (r:σ×List γ)=>r.2) h
  exact vecAccumProdExt outside _ _ hf hs
theorem rotRepSnoc {α:Type u} (n:Nat) (a:α) : List.replicate (n+1) a=List.replicate n a++[a] := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg (List.cons a) ih
theorem vecRepSnocVal {α:Type u} {n:Nat} (outside:VecOutside) (a:α) :
    vecReplicate (n+1) a=vecSnoc (vecReplicate n a) a :=
  vecToListInjective outside _ _ (rotRepSnoc n a)
end Peanlib.ScopeListSum
