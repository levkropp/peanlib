namespace Peanlib.OrdnodeTraverse
open Ordnode Peanlib.ScopeListSum
universe u

def headReadCF {α:Type u} (d:α) : List α→α
  | []=>d
  | a::_=>a

def lastReadCF {α:Type u} (d:α) : List α→α
  | []=>d
  | a::l=>lastReadCF a l

def revReadCF {α:Type u} : List α→List α
  | []=>[]
  | a::l=>revReadCF l++[a]

theorem headAppendCF {α:Type u} (d:α) (l:List α) (x:α) (r:List α) : headReadCF d (l++x::r)=headReadCF x l := by cases l <;> rfl

theorem lastAppendCF {α:Type u} (d:α) (l:List α) (x:α) (r:List α) : lastReadCF d (l++x::r)=lastReadCF x r := by
  induction l generalizing d with
  | nil=>rfl
  | cons a l ih=>exact ih a

theorem revAppendPA (c:Cert) {α:Type u} (l r:List α) : revReadCF (l++r)=revReadCF r++revReadCF l := by
  induction l with
  | nil=>exact (basicAppendNilRightPA (trShift c) (trZero c) (revReadCF r)).symm
  | cons a l ih=>
    change revReadCF (l++r)++[a]=revReadCF r++(revReadCF l++[a])
    exact (congrArg (fun z=>z++[a]) ih).trans (basicAppendAssocPA (trShift c) (trZero c) (revReadCF r) (revReadCF l) [a])

theorem dualListReversePA (c:Cert) {α:Type u} (t:Ordnode α) : (Ordnode.dual t).toList=revReadCF t.toList := by
  induction t with
  | nil=>rfl
  | node s l x r ihl ihr=>
    calc
      (Ordnode.dual (Ordnode.node s l x r)).toList = (Ordnode.dual r).toList++x::(Ordnode.dual l).toList := toListNodePA c s _ x _
      _ = revReadCF r.toList++x::revReadCF l.toList := congrArg₂ (fun a b=>a++x::b) ihr ihl
      _ = (revReadCF r.toList++[x])++revReadCF l.toList := (basicAppendAssocPA (trShift c) (trZero c) _ [x] _).symm
      _ = revReadCF (l.toList++x::r.toList) := (revAppendPA c l.toList (x::r.toList)).symm
      _ = _ := congrArg revReadCF (toListNodePA c s l x r).symm

theorem headReverseCF {α:Type u} (l:List α) (d:α) : headReadCF d (revReadCF l)=lastReadCF d l := by
  induction l generalizing d with
  | nil=>rfl
  | cons a l ih=>exact (headAppendCF d (revReadCF l) a []).trans (ih a)

theorem minReadPA (c:Cert) {α:Type u} (t:Ordnode α) (d:α) : Ordnode.findMin' t d=headReadCF d t.toList := by
  induction t generalizing d with
  | nil=>rfl
  | node s l x r ihl _=>
    exact (ihl x).trans ((headAppendCF d l.toList x r.toList).symm.trans (congrArg (headReadCF d) (toListNodePA c s l x r).symm))

theorem maxReadPA (c:Cert) {α:Type u} (t:Ordnode α) (d:α) : Ordnode.findMax' d t=lastReadCF d t.toList := by
  induction t generalizing d with
  | nil=>rfl
  | node s l x r _ ihr=>
    exact (ihr x).trans ((lastAppendCF d l.toList x r.toList).symm.trans (congrArg (lastReadCF d) (toListNodePA c s l x r).symm))

theorem minDualPA (c:Cert) {α:Type u} (t:Ordnode α) (x:α) : Ordnode.findMin' (Ordnode.dual t) x=Ordnode.findMax' x t :=
  (minReadPA c _ x).trans ((congrArg (headReadCF x) (dualListReversePA c t)).trans ((headReverseCF t.toList x).trans (maxReadPA c t x).symm))

theorem dualTwiceTraverseCF {α:Type u} (t:Ordnode α) : Ordnode.dual (Ordnode.dual t)=t := by
  induction t with
  | nil=>rfl
  | node s l x r ihl ihr=>change Ordnode.node s (Ordnode.dual (Ordnode.dual l)) x (Ordnode.dual (Ordnode.dual r))=Ordnode.node s l x r;rw [ihl,ihr]

theorem maxDualPA (c:Cert) {α:Type u} (t:Ordnode α) (x:α) : Ordnode.findMax' x (Ordnode.dual t)=Ordnode.findMin' t x :=
  (minDualPA c (Ordnode.dual t) x).symm.trans (congrArg (fun q=>Ordnode.findMin' q x) (dualTwiceTraverseCF t))

theorem minOptionDualPA (c:Cert) {α:Type u} (t:Ordnode α) : Ordnode.findMin (Ordnode.dual t)=Ordnode.findMax t := by
  cases t with
  | nil=>rfl
  | node s l x r=>exact congrArg some (minDualPA c r x)

theorem maxOptionDualPA (c:Cert) {α:Type u} (t:Ordnode α) : Ordnode.findMax (Ordnode.dual t)=Ordnode.findMin t :=
  (minOptionDualPA c (Ordnode.dual t)).symm.trans (congrArg Ordnode.findMin (dualTwiceTraverseCF t))

theorem headAllPA (c:Cert) {α:Type u} (p:α→Prop) (l:List α) (d:α) (hd:p d) (hall:∀ a,a∈l→p a) : p (headReadCF d l) := by
  cases l with
  | nil=>exact hd
  | cons a l=>exact hall a ((basicConsMemPA (trShift c) (trUnshift c) (trZero c) a a l).mpr (Or.inl rfl))

theorem lastAllPA (c:Cert) {α:Type u} (p:α→Prop) (l:List α) (d:α) (hd:p d) (hall:∀ a,a∈l→p a) : p (lastReadCF d l) := by
  induction l generalizing d with
  | nil=>exact hd
  | cons a l ih=>exact ih a (hall a ((basicConsMemPA (trShift c) (trUnshift c) (trZero c) a a l).mpr (Or.inl rfl))) (fun b hb=>hall b ((basicConsMemPA (trShift c) (trUnshift c) (trZero c) b a l).mpr (Or.inr hb)))

theorem findMinAllPA (c:Cert) {α:Type u} (p:α→Prop) (t:Ordnode α) (x:α) (h:t.All p) (hx:p x) : p (Ordnode.findMin' t x) :=
  (minReadPA c t x).symm ▸ headAllPA c p t.toList x hx ((allTraversePA c p t).mp h)

theorem findMaxAllPA (c:Cert) {α:Type u} (p:α→Prop) (t:Ordnode α) (x:α) (h:t.All p) (hx:p x) : p (Ordnode.findMax' x t) :=
  (maxReadPA c t x).symm ▸ lastAllPA c p t.toList x hx ((allTraversePA c p t).mp h)
end Peanlib.OrdnodeTraverse
