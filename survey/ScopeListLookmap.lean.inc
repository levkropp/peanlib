-- Clean native Array fold and accumulator scan from prior Peanlib finite-structural LookmapClean proof.
namespace Peanlib.LookmapClean
theorem appNil {α:Type u} (l:List α) : l++[]=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
theorem appAssoc {α:Type u} (a b c:List α) : (a++b)++c=a++(b++c) := by induction a with | nil=>rfl | cons x a ih=>exact congrArg (List.cons x) ih
theorem concatAppend {α:Type u} (l:List α) (a:α) : l.concat a=l++[a] := by induction l with | nil=>rfl | cons b l ih=>exact congrArg (List.cons b) ih
theorem pushList {α:Type u} (xs:Array α) (a:α) : (xs.push a).toList=xs.toList++[a] := by cases xs with | mk l=>exact concatAppend l a
theorem takeStep {α:Type u} (l:List α) (i:Nat) (h:i<l.length) : l.take (i+1)=l.take i++[l[i]] := by
  induction l generalizing i with
  | nil=>exact False.elim (Nat.not_lt_zero _ h)
  | cons a l ih=>cases i with
    | zero=>rfl
    | succ i=>exact congrArg (List.cons a) (ih i (Nat.lt_of_succ_lt_succ h))
theorem takeFull {α:Type u} (l:List α) : l.take l.length=l := by induction l with | nil=>rfl | cons a l ih=>exact congrArg (List.cons a) ih
-- Actual native foldrM has explicit index; all accumulator steps remain native, with no quotient axioms.
theorem foldNative {α:Type u} (xs:Array α) (i:Nat) (h:i≤xs.size) (l:List α) :
    Array.foldrM.fold (m:=Id) (fun a b=>a::b) xs 0 i h l=xs.toList.take i++l := by
  induction i generalizing l with
  | zero=>rfl
  | succ i ih=>
    have hi:i<xs.size:=Nat.lt_of_lt_of_le (Nat.lt_succ_self i) h
    change Array.foldrM.fold (m:=Id) (fun a b=>a::b) xs 0 i (Nat.le_of_lt hi) (xs[i]::l)=_
    rw [ih (Nat.le_of_lt hi)]
    have et:=takeStep xs.toList i (show i<xs.toList.length from hi)
    rw [et,Array.getElem_toList]
    exact (appAssoc (xs.toList.take i) [xs[i]] l).symm
theorem appendArray {α:Type u} (xs:Array α) (l:List α) : xs.toListAppend l=xs.toList++l := by
  unfold Array.toListAppend Array.foldr
  change Array.foldrM (m:=Id) (fun a b=>a::b) l xs xs.size 0=_
  unfold Array.foldrM
  rw [dif_pos (Nat.le_refl xs.size)]
  by_cases h:0<xs.size
  · rw [if_pos h]
    exact (foldNative xs xs.size (Nat.le_refl _) l).trans (congrArg (fun a=>a++l) (takeFull xs.toList))
  · rw [if_neg h]
    have e:xs.toList=[]:=by
      cases xs with
      | mk t=>cases t with | nil=>rfl | cons a t=>exact False.elim (h (Nat.succ_pos _))
    rw [e];rfl
def scan {α:Type u} (f:α→Option α) : List α→List α
  | []=>[]
  | a::l=>match f a with | none=>a::scan f l | some b=>b::l
theorem goScan {α:Type u} (f:α→Option α) (l:List α) (acc:Array α) : List.lookmap.go f l acc=acc.toList++scan f l := by
  induction l generalizing acc with
  | nil=>exact (appNil _).symm
  | cons a l ih=>
    rw [List.lookmap.go,scan]
    cases f a with
    | some b=>exact appendArray acc (b::l)
    | none=>
      change List.lookmap.go f l (acc.push a)=acc.toList++a::scan f l
      exact (ih (acc.push a)).trans ((congrArg (fun x=>x++scan f l) (pushList acc a)).trans (appAssoc acc.toList [a] (scan f l)))
theorem scanEq {α:Type u} (f:α→Option α) (l:List α) : l.lookmap f=scan f l := goScan f l #[]
theorem consSome {α:Type u} (f:α→Option α) (a b:α) (l:List α) (h:f a=some b) : (a::l).lookmap f=b::l := by
  rw [scanEq,scan,h]
theorem consNone {α:Type u} (f:α→Option α) (a:α) (l:List α) (h:f a=none) : (a::l).lookmap f=a::l.lookmap f := by
  rw [scanEq,scan,h];exact congrArg (List.cons a) (scanEq f l).symm
end Peanlib.LookmapClean

namespace Peanlib.ScopeListSum
open Peanlib.LookmapClean
universe u v
theorem lookmapArrayFoldPA {α:Type u} (unshift:VecUnshift) (xs:Array α) (i:Nat) (h:i≤xs.size) (l:List α) :
    Array.foldrM.fold (m:=Id) (fun a b=>a::b) xs 0 i h l=xs.toList.take i++l := by
  induction i generalizing l with
  | zero=>rfl
  | succ i ih=>
    have hi:i<xs.size:=Nat.lt_of_lt_of_le (Nat.lt_succ_self i) h
    change Array.foldrM.fold (m:=Id) (fun a b=>a::b) xs 0 i (Nat.le_of_lt hi) (xs[i]::l)=_
    rw [ih (Nat.le_of_lt hi)]
    have et:=basicTakeStepPA unshift xs.toList i (show i<xs.toList.length from hi)
    rw [et]
    have e:xs.toList.get ⟨i,hi⟩=xs[i]:=Array.getElem_toList hi
    rw [e]
    exact (rotAppendAssoc (xs.toList.take i) [xs[i]] l).symm
theorem lookmapAppendArrayPA {α:Type u} (unshift:VecUnshift) (xs:Array α) (l:List α) : xs.toListAppend l=xs.toList++l := by
  unfold Array.toListAppend Array.foldr
  change Array.foldrM (m:=Id) (fun a b=>a::b) l xs xs.size 0=_
  unfold Array.foldrM
  rw [dif_pos (Nat.le_refl xs.size)]
  by_cases h:0<xs.size
  · rw [if_pos h]
    exact (lookmapArrayFoldPA unshift xs xs.size (Nat.le_refl _) l).trans (congrArg (fun a=>a++l) (basicTakeAllCF xs.toList))
  · rw [if_neg h]
    have e:xs.toList=[]:=by cases xs with | mk t=>cases t with | nil=>rfl | cons a t=>exact False.elim (h (Nat.succ_pos _))
    rw [e];rfl
theorem lookmapGoScanPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→Option α) (l:List α) (acc:Array α) :
    List.lookmap.go f l acc=acc.toList++scan f l := by
  induction l generalizing acc with
  | nil=>exact (basicAppendNilRightPA shift zero _).symm
  | cons a l ih=>
    rw [List.lookmap.go,scan]
    cases f a with
    | some b=>exact lookmapAppendArrayPA unshift acc (b::l)
    | none=>
      change List.lookmap.go f l (acc.push a)=acc.toList++a::scan f l
      exact (ih (acc.push a)).trans ((congrArg (fun x=>x++scan f l) (pushList acc a)).trans (basicAppendAssocPA shift zero acc.toList [a] (scan f l)))
theorem lookmapEqScanPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→Option α) (l:List α) :
    l.lookmap f=scan f l := lookmapGoScanPA shift unshift zero f l #[]
theorem lookmapGoAppendPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→Option α) (l:List α) (acc:Array α) :
    List.lookmap.go f l acc=acc.toListAppend (l.lookmap f) :=
  (lookmapGoScanPA shift unshift zero f l acc).trans ((congrArg (fun x=>acc.toList++x) (lookmapEqScanPA shift unshift zero f l).symm).trans (lookmapAppendArrayPA unshift acc (l.lookmap f)).symm)
theorem lookmapConsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→Option α) (a:α) (l:List α) :
    (a::l).lookmap f=match f a with | none=>a::l.lookmap f | some b=>b::l := by
  rw [lookmapEqScanPA shift unshift zero,scan]
  cases f a with
  | none=>exact congrArg (List.cons a) (lookmapEqScanPA shift unshift zero f l).symm
  | some b=>rfl
theorem lookmapMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→Option α) (g:α→β) (h:∀ a,∀ b∈f a,g a=g b) (l:List α) :
    (l.lookmap f).map g=l.map g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [lookmapConsPA shift unshift zero]
    cases e:f a
    case none=>exact congrArg (List.cons (g a)) ih
    case some b=>exact congrArg (fun x=>x::l.map g) (h a b e).symm
theorem lookmapCongrPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f g:α→Option α) (l:List α) (h:∀ a∈l,f a=g a) :
    l.lookmap f=l.lookmap g := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [lookmapConsPA shift unshift zero,lookmapConsPA shift unshift zero,h a ((basicConsMemPA shift unshift zero a a l).mpr (Or.inl rfl))]
    cases g a with
    | some b=>rfl
    | none=>exact congrArg (List.cons a) (ih (fun x hx=>h x ((basicConsMemPA shift unshift zero x a l).mpr (Or.inr hx))))
theorem lookmapIdPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→Option α) (h:∀ a,∀ b∈f a,a=b) (l:List α) :
    l.lookmap f=l := by
  have e:=lookmapMapPA shift unshift zero f id h l
  rw [permMapIdCF,permMapIdCF] at e
  exact e
theorem lookmapLengthPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→Option α) (l:List α) : (l.lookmap f).length=l.length :=
  (basicMapLengthCF (fun _:α=>()) _).symm.trans ((congrArg List.length (lookmapMapPA shift unshift zero f (fun _=>()) (fun _ _ _=>rfl) l)).trans (basicMapLengthCF (fun _:α=>()) l))
theorem lookmapPairTransportPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {R:α→α→Prop} (sym:∀ a b,R a b→R b a) {l r:List α} (p:l.Perm r) (h:l.Pairwise R) :
    r.Pairwise R := by
  induction p with
  | nil=>exact h
  | cons a p ih=>
    cases h with
    | cons hn hs=>exact List.Pairwise.cons (fun b hb=>hn b (permMemPA shift unshift zero p.symm b hb)) (ih hs)
  | swap a b l=>
    cases h with
    | cons hn hs=>
      cases hs with
      | cons hn2 hs2=>
        apply List.Pairwise.cons
        · intro x hx
          cases (basicConsMemPA shift unshift zero x b l).mp hx with
          | inl he=>exact he.symm ▸ sym b a (hn a (List.Mem.head _))
          | inr hm=>exact hn2 x hm
        · exact List.Pairwise.cons (fun x hx=>hn x (List.Mem.tail _ hx)) hs2
  | trans p q ih1 ih2=>exact ih2 (ih1 h)
theorem lookmapPermPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→Option α) {l r:List α}
    (h:l.Pairwise (fun a b=>∀ c∈f a,∀ d∈f b,a=b∧c=d)) (p:l.Perm r) : (l.lookmap f).Perm (r.lookmap f) := by
  induction p with
  | nil=>exact List.Perm.nil
  | cons a p ih=>
    cases h with
    | cons hn hs=>
      rw [lookmapConsPA shift unshift zero,lookmapConsPA shift unshift zero]
      cases f a with
      | none=>exact (ih hs).cons a
      | some b=>exact p.cons b
  | swap a b l=>
    rw [lookmapConsPA shift unshift zero f b (a::l),lookmapConsPA shift unshift zero f a (b::l)]
    cases ea:f a <;> cases eb:f b
    case none.none=>
      change (b::(a::l).lookmap f).Perm (a::(b::l).lookmap f)
      rw [lookmapConsPA shift unshift zero f a l,ea,lookmapConsPA shift unshift zero f b l,eb]
      exact List.Perm.swap _ _ _
    case none.some d=>
      change (d::a::l).Perm (a::(b::l).lookmap f)
      rw [lookmapConsPA shift unshift zero f b l,eb]
      exact List.Perm.swap _ _ _
    case some.none c=>
      change (b::(a::l).lookmap f).Perm (c::b::l)
      rw [lookmapConsPA shift unshift zero f a l,ea]
      exact List.Perm.swap _ _ _
    case some.some c d=>
      change (d::a::l).Perm (c::b::l)
      cases h with
      | cons hn hs=>
        obtain ⟨he,hv⟩:=hn a (List.Mem.head _) d eb c ea
        subst b
        subst d
        exact List.Perm.refl _
  | trans p q ih1 ih2=>
    exact (ih1 h).trans (ih2 (lookmapPairTransportPA shift unshift zero (fun a b hab c hc d hd=>let e:=hab d hd c hc;⟨e.1.symm,e.2.symm⟩) p h))
end Peanlib.ScopeListSum
