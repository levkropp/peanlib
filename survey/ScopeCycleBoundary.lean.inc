namespace Peanlib.CycleBoundary
open Peanlib.CycleNextExact Peanlib.CycleModExact Peanlib.NatRangeExact Peanlib.LastBoundaryExact
universe u
abbrev Cert := Peanlib.CycleModExact.Cert

theorem defaultNilPA (c:Cert) {α:Type u} [DecidableEq α] (x d:α) : List.nextOr [] x d=d :=
  nextOrDefault (rangeCert c) x d [] (fun h=>nomatch h)

theorem defaultSinglePA (c:Cert) {α:Type u} [DecidableEq α] (x y d:α) : List.nextOr [y] x d=d :=
  nextOrDefault (rangeCert c) x d [y] (fun h=>nomatch h)

theorem firstPairPA (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (x y d:α) :
    List.nextOr (x::y::l) x d=y := by
  have h:x∈(x::y::l).dropLast:=List.Mem.head _
  have eq:=nextOrAt (rangeCert c) x d (x::y::l) h
  have pos:(x::y::l).idxOf x+1=1:=congrArg Nat.succ (idxHead x (y::l))
  exact eq.trans (getEqIndex (x::y::l) _ (Nat.succ_lt_succ (Nat.zero_lt_succ _)) pos)

theorem nextOrConsNePA (c:Cert) {α:Type u} [DecidableEq α] (l:List α) (y x d:α) (h:x≠y) :
    List.nextOr (y::l) x d=List.nextOr l x d := by
  cases l with
  | nil=>exact (defaultSinglePA c x y d).trans (defaultNilPA c x d).symm
  | cons z l=>
    let s:=z::l
    letI := memDec x s.dropLast
    by_cases hm:x∈s.dropLast
    · have hs:x∈(y::s).dropLast:=List.Mem.tail y hm
      have e1:=nextOrAt (rangeCert c) x d (y::s) hs
      have e2:=nextOrAt (rangeCert c) x d s hm
      have e:(y::s).idxOf x+1=(s.idxOf x+1)+1:=congrArg Nat.succ (idxTail x y s h)
      exact e1.trans ((getEqIndex (y::s) _ (Nat.succ_lt_succ (dropLastBound (rangeCert c) x s hm)) e).trans e2.symm)
    · have hs:x∉(y::s).dropLast:=fun h'=>hm (memTailOfNe h' h)
      exact (nextOrDefault (rangeCert c) x d (y::s) hs).trans (nextOrDefault (rangeCert c) x d s hm).symm

theorem nextSinglePA (c:Cert) {α:Type u} [DecidableEq α] (x y:α) (h:x∈[y]) : List.next [y] x h=y := by
  have eq:x=y:=singleMemEq h
  subst x
  have e:=nextIndex c y [y] h
  have ie:(([y]:List α).idxOf y+1)%([y]:List α).length=0:=by
    rw [idxHead]
    exact modSelf c 1 (Nat.zero_lt_succ _)
  exact e.trans (getEqIndex [y] _ (Nat.zero_lt_succ _) ie)

theorem prevSinglePA (c:Cert) {α:Type u} [DecidableEq α] (x y:α) (h:x∈[y]) : prevCF [y] x h=y := by
  have eq:x=y:=singleMemEq h
  subst x
  have e:=prevIndex c y [y] h
  have ie:(([y]:List α).idxOf y+(([y]:List α).length-1))%([y]:List α).length=0:=by
    rw [idxHead]
    exact modSmall c 0 1 (Nat.zero_lt_succ _)
  exact e.trans (getEqIndex [y] _ (Nat.zero_lt_succ _) ie)

end Peanlib.CycleBoundary
