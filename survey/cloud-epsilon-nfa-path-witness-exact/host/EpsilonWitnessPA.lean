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
