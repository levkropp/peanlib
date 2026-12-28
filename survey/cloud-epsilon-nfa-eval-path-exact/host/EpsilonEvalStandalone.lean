import CastMapPrimePort
import Mathlib.Computability.EpsilonNFA
namespace Peanlib.EpsilonWitnessPA
universe u v
private theorem propRun (P:Nat→Prop) (z:P 0) (s:∀ i,P i→P (i+1)) (n:Nat) : P n :=
  Peanlib.CloudNatCastMapPrime.propagate P z s n

theorem pathsAppend {α:Type u} {σ:Type v} (M:εNFA α σ)
    {s u':σ} {x y:List (Option α)} :
    M.IsPath s u' (x++y) ↔ ∃ t,M.IsPath s t x∧M.IsPath t u' y := by
  refine propRun (fun n=>∀ (x:List (Option α)) (s u':σ),x.length=n→
    (M.IsPath s u' (x++y) ↔ ∃ t,M.IsPath s t x∧M.IsPath t u' y)) ?_ ?_ x.length x s u' rfl
  · intro x s u' h;cases x with
    | cons a l=>nomatch h
    | nil =>
      exact ⟨fun p=>⟨s,.nil s,p⟩,fun ⟨t,p,q⟩=>by cases p;exact q⟩
  · intro n ih x s u' len;cases x with
    | nil=>nomatch len
    | cons a l =>
      constructor
      · intro p
        cases p with
        | cons t _ _ _ _ h p =>
          obtain ⟨m,hm,hu⟩:=(ih l t u' (Nat.succ.inj len)).mp p
          exact ⟨m,.cons t s m a l h hm,hu⟩
      · intro ⟨t,p,q⟩
        cases p with
        | cons m _ _ _ _ step p =>
          exact .cons m s u' a (l++y) step ((ih l m u' (Nat.succ.inj len)).mpr ⟨t,p,q⟩)
theorem repSucc {α:Type u} (n:Nat) (a:α) : List.replicate (n+1) a=List.replicate n a++[a] := by
  refine propRun (fun i=>List.replicate (i+1) a=List.replicate i a++[a]) rfl ?_ n
  intro i hi;exact congrArg (List.cons a) hi
theorem closurePath {α:Type u} {σ:Type v} (M:εNFA α σ) {s t:σ} :
    t∈M.εClosure {s} ↔ ∃ n,M.IsPath s t (List.replicate n none) := by
  constructor
  · intro h
    induction h with
    | base t ht =>
      have e:t=s:=ht
      exact ⟨0,e.symm ▸ εNFA.IsPath.nil s⟩
    | step t r hr _ ih =>
      obtain ⟨n,p⟩:=ih
      have q:M.IsPath t r [none]:=.cons r t r none [] hr (.nil r)
      exact ⟨n+1,(repSucc n none).symm ▸ (pathsAppend M).mpr ⟨t,p,q⟩⟩
  · intro ⟨n,p⟩
    refine propRun (fun n=>∀ t:σ,M.IsPath s t (List.replicate n none)→t∈M.εClosure {s}) ?_ ?_ n t p
    · intro t p;cases p;exact .base s rfl
    · intro n ih t p
      have q:=repSucc n (none:Option α) ▸ p
      obtain ⟨m,hm,hr⟩:=(pathsAppend M).mp q
      cases hr with
      | cons _ _ _ _ _ he pr =>cases pr;exact εNFA.εClosure.step m t he (ih m hm)
theorem closureLift {α:Type u} {σ:Type v} (M:εNFA α σ) (S:Set σ) {s t:σ}
    (hs:s∈S) (h:t∈M.εClosure {s}) : t∈M.εClosure S := by
  induction h with
  | base t ht=>have e:t=s:=ht;exact .base t (e.symm ▸ hs)
  | step t r h _ ih=>exact εNFA.εClosure.step t r h ih
theorem closureOriginLen {α:Type u} {σ:Type v} (M:εNFA α σ) {S:Set σ} {t:σ} :
    t∈M.εClosure S ↔ ∃ s∈S,∃ n,M.IsPath s t (List.replicate n none) := by
  constructor
  · intro h;induction h with
    | base t ht=>exact ⟨t,ht,0,.nil t⟩
    | step t r hr _ ih=>
      obtain ⟨s,hs,n,p⟩:=ih
      have q:M.IsPath t r [none]:=.cons r t r none [] hr (.nil r)
      exact ⟨s,hs,n+1,(repSucc n none).symm ▸ (pathsAppend M).mpr ⟨t,p,q⟩⟩
  · intro ⟨s,hs,n,p⟩;exact closureLift M S hs ((closurePath M).mpr ⟨n,p⟩)
theorem closureOrigin {α:Type u} {σ:Type v} (M:εNFA α σ) {S:Set σ} {t:σ} :
    t∈M.εClosure S ↔ ∃ s∈S,t∈M.εClosure {s} :=
  (closureOriginLen M).trans ⟨fun ⟨s,hs,n,p⟩=>⟨s,hs,(closurePath M).mpr ⟨n,p⟩⟩,
    fun ⟨s,hs,h⟩=>let ⟨n,p⟩:=(closurePath M).mp h;⟨s,hs,n,p⟩⟩
end Peanlib.EpsilonWitnessPA
namespace Peanlib.EpsilonEvalPath
open Peanlib.EpsilonWitnessPA
universe u v
private theorem propRun (P:Nat→Prop) (z:P 0) (s:∀ i,P i→P (i+1)) (n:Nat) : P n :=
  Peanlib.CloudNatCastMapPrime.propagate P z s n
theorem appAssoc {α:Type u} (l m r:List α) : (l++m)++r=l++(m++r) := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) ih
theorem appNil {α:Type u} (l:List α) : l++[]=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons a) ih
theorem revAuxAppend {α:Type u} (l r t:List α) :
    (l++r).reverseAux t=r.reverseAux (l.reverseAux t) := by
  induction l generalizing t with
  | nil=>rfl
  | cons a l ih=>exact ih (a::t)
theorem revAuxShift {α:Type u} (l r t:List α) :
    l.reverseAux (r++t)=l.reverseAux r++t := by
  induction l generalizing r with
  | nil=>rfl
  | cons a l ih=>exact ih (a::r)
theorem revCons {α:Type u} (a:α) (l:List α) : (a::l).reverse=l.reverse++[a] :=
  revAuxShift l [] [a]
theorem revTwice {α:Type u} (l:List α) : l.reverse.reverse=l := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    rw [revCons];change (l.reverse++[a]).reverseAux []=a::l
    rw [revAuxAppend];exact congrArg (List.cons a) ih
theorem revInd {α:Type u} (P:List α→Prop) (hn:P []) (hs:∀ l a,P l→P (l++[a])) (x:List α) : P x := by
  have h:∀ n:Nat,∀ l:List α,l.length=n→P l.reverse := by
    intro n
    refine propRun (fun n=>∀ l:List α,l.length=n→P l.reverse) ?_ ?_ n
    · intro l e;cases l with
      | nil=>exact hn
      | cons a l=>nomatch e
    · intro n ih l e;cases l with
      | nil=>nomatch e
      | cons a l=>exact (revCons a l).symm ▸ hs l.reverse a (ih l (Nat.succ.inj e))
  exact revTwice x ▸ h x.reverse.length x.reverse rfl
theorem foldSnoc {α:Type u} {β:Type v} (f:β→α→β) (s:β) (l:List α) (a:α) :
    (l++[a]).foldl f s=f (l.foldl f s) a := by
  refine propRun (fun n=>∀ (s:β) (l:List α),l.length=n→
      (l++[a]).foldl f s=f (l.foldl f s) a) ?_ ?_ l.length s l rfl
  · intro s l h;cases l with
    | nil=>rfl
    | cons a l=>nomatch h
  · intro n ih s l h;cases l with
    | nil=>nomatch h
    | cons b l=>exact ih (f s b) l (Nat.succ.inj h)
theorem evalConcat {α:Type u} {σ:Type v} (M:εNFA α σ) (S:Set σ) (x:List α) (a:α) :
    M.evalFrom S (x++[a])=M.stepSet (M.evalFrom S x) a :=
  foldSnoc M.stepSet (M.εClosure S) x a
theorem stepRead {α:Type u} {σ:Type v} (M:εNFA α σ) (S:Set σ) (a:α) (s:σ) :
    s∈M.stepSet S a ↔ ∃ t∈S,s∈M.εClosure (M.step t a) := by
  change s∈(⋃ t∈S, M.εClosure (M.step t a)) ↔ ∃ t∈S,s∈M.εClosure (M.step t a)
  exact ⟨fun h=>let ⟨t,e⟩:=Set.mem_iUnion.mp h;let ⟨ht,k⟩:=Set.mem_iUnion.mp e;⟨t,ht,k⟩,
    fun ⟨t,h,k⟩=>Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨h,k⟩⟩⟩
theorem reduceAppend {α:Type u} (l r:List (Option α)) : (l++r).reduceOption=l.reduceOption++r.reduceOption := by
  induction l with
  | nil=>rfl
  | cons a l ih=>cases a with
    | none=>exact ih
    | some a=>exact congrArg (List.cons a) ih
theorem reduceRepNone {α:Type u} (n:Nat) : (List.replicate n (none:Option α)).reduceOption=[] := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact ih
theorem evalToPath {α:Type u} {σ:Type v} (M:εNFA α σ) (S:Set σ) (x:List α) :
    ∀ t∈M.evalFrom S x,∃ s∈S,∃ w:List (Option α),w.reduceOption=x∧M.IsPath s t w := by
  refine revInd (fun x=>∀ t∈M.evalFrom S x,∃ s∈S,∃ w:List (Option α),w.reduceOption=x∧M.IsPath s t w) ?_ ?_ x
  · intro t h
    obtain ⟨s,hs,n,p⟩:=(closureOriginLen M).mp h
    exact ⟨s,hs,List.replicate n none,reduceRepNone n,p⟩
  · intro x a ih t h
    rw [evalConcat M S] at h
    obtain ⟨m,hm,ht⟩:=(stepRead M _ _ t).mp h
    obtain ⟨s,hs,w,ew,p⟩:=ih m hm
    obtain ⟨r,hr,n,q⟩:=(closureOriginLen M).mp ht
    refine ⟨s,hs,w++some a::List.replicate n none,?_,(pathsAppend M).mpr ⟨m,p,.cons r m t (some a) (List.replicate n none) hr q⟩⟩
    rw [reduceAppend,ew]
    change x++a::(List.replicate n (none:Option α)).reduceOption=x++[a]
    rw [reduceRepNone]
theorem evalClosed {α:Type u} {σ:Type v} (M:εNFA α σ) (S:Set σ) (x:List α)
    {s t:σ} (hs:s∈M.evalFrom S x) (ht:t∈M.step s none) : t∈M.evalFrom S x := by
  revert s t
  refine revInd (fun x=>∀ {s t:σ},s∈M.evalFrom S x→t∈M.step s none→t∈M.evalFrom S x) ?_ ?_ x
  · intro s t hs ht;exact εNFA.εClosure.step s t ht hs
  · intro x a _ s t hs ht
    rw [evalConcat M S] at hs ⊢
    obtain ⟨r,hr,h⟩:=(stepRead M _ _ s).mp hs
    exact (stepRead M _ _ t).mpr ⟨r,hr,εNFA.εClosure.step s t ht h⟩
theorem pathEval {α:Type u} {σ:Type v} (M:εNFA α σ) {s t:σ} {w:List (Option α)}
    (p:M.IsPath s t w) (S:Set σ) (x:List α) (h:s∈M.evalFrom S x) :
    t∈M.evalFrom S (x++w.reduceOption) := by
  induction p generalizing x with
  | nil=>rw [show ([]:List (Option α)).reduceOption=[] from rfl,appNil];exact h
  | cons m s t a w he p ih =>
    cases a with
    | none=>exact ih x (evalClosed M S x h he)
    | some a =>
      have g:m∈M.evalFrom S (x++[a]) := by
        rw [evalConcat M S]
        exact (stepRead M _ _ m).mpr ⟨s,h,.base m he⟩
      have h':t∈M.evalFrom S ((x++[a])++w.reduceOption):=ih (x++[a]) g
      rw [appAssoc] at h';exact h'
theorem evalPathIff {α:Type u} {σ:Type v} (M:εNFA α σ) {s t:σ} {x:List α} :
    t∈M.evalFrom {s} x ↔ ∃ w:List (Option α),w.reduceOption=x∧M.IsPath s t w := by
  constructor
  · intro h
    obtain ⟨q,hq,w,e,p⟩:=evalToPath M {s} x t h
    have eq:q=s:=hq
    exact ⟨w,e,eq ▸ p⟩
  · intro ⟨w,e,p⟩
    have h:=pathEval M p {s} [] (εNFA.εClosure.base s rfl)
    exact e ▸ h
theorem acceptedPathIff {α:Type u} {σ:Type v} (M:εNFA α σ) {x:List α} :
    x∈M.accepts ↔ ∃ s t w,s∈M.start∧t∈M.accept∧w.reduceOption=x∧M.IsPath s t w := by
  constructor
  · intro ⟨t,ht,h⟩
    obtain ⟨s,hs,w,e,p⟩:=evalToPath M M.start x t h
    exact ⟨s,t,w,hs,ht,e,p⟩
  · intro ⟨s,t,w,hs,ht,e,p⟩
    have h:=pathEval M p M.start [] (εNFA.εClosure.base s hs)
    exact ⟨t,ht,e ▸ h⟩
end Peanlib.EpsilonEvalPath
