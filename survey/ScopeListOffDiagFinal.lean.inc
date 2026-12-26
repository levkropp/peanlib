
namespace Peanlib.ScopeListSum
universe u v
theorem offZipShiftCF {α:Type u} (l:List α) (k:Nat) : l.zipIdx (k+1)=(l.zipIdx k).map (fun p=>(p.1,p.2+1)) := by
  induction l generalizing k with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons (a,k+1)) (ih (k+1))
theorem offZipSecondCF {α:Type u} (l:List α) (k:Nat) (a:α) : (l.zipIdx k).map (fun p=>(p.1,a))=l.map (fun x=>(x,a)) := by
  induction l generalizing k with
  | nil=>rfl
  | cons b l ih=>exact congrArg (List.cons (b,a)) (ih (k+1))
theorem offShiftRowsPA {α:Type u} (shift:VecShift) (zero:VecZero) (l:List α) (a:α) (xs:List (α×Nat)) :
    (xs.flatMap (fun p=>((a::l).eraseIdx (p.2+1)).map (Prod.mk p.1))).Perm
    ((xs.map (fun p=>(p.1,a)))++xs.flatMap (fun p=>(l.eraseIdx p.2).map (Prod.mk p.1))) := by
  induction xs with
  | nil=>exact .nil
  | cons p xs ih=>
    change ((p.1,a)::((l.eraseIdx p.2).map (Prod.mk p.1)++xs.flatMap (fun p=>((a::l).eraseIdx (p.2+1)).map (Prod.mk p.1)))).Perm
      ((p.1,a)::((xs.map (fun p=>(p.1,a)))++((l.eraseIdx p.2).map (Prod.mk p.1)++xs.flatMap (fun p=>(l.eraseIdx p.2).map (Prod.mk p.1)))))
    apply List.Perm.cons
    let row:=(l.eraseIdx p.2).map (Prod.mk p.1)
    let col:=xs.map (fun p=>(p.1,a))
    let rest:=xs.flatMap (fun p=>(l.eraseIdx p.2).map (Prod.mk p.1))
    exact (List.Perm.append_left row ih).trans (by
      rw [← basicAppendAssocPA shift zero row col rest,← basicAppendAssocPA shift zero col row rest]
      exact List.Perm.append_right rest (permAppendCommCF row col))
theorem offDiagConsPA {α:Type u} (shift:VecShift) (_unshift:VecUnshift) (zero:VecZero) (a:α) (l:List α) :
    (a::l).offDiag.Perm (l.map (fun x=>(a,x))++l.map (fun x=>(x,a))++l.offDiag) := by
  change (l.map (Prod.mk a)++(l.zipIdx 1).flatMap (fun p=>((a::l).eraseIdx p.2).map (Prod.mk p.1))).Perm _
  rw [offZipShiftCF l 0,permFlatMapMapCF]
  have h:=offShiftRowsPA shift zero l a (l.zipIdx 0)
  rw [offZipSecondCF l 0 a] at h
  rw [basicAppendAssocPA shift zero]
  exact List.Perm.append_left _ h
theorem offZipMapCF {α:Type u} {β:Type v} (f:α→β) (l:List α) (k:Nat) :
    (l.map f).zipIdx k=(l.zipIdx k).map (fun p=>(f p.1,p.2)) := by
  induction l generalizing k with
  | nil=>rfl
  | cons a l ih=>exact congrArg (List.cons (f a,k)) (ih (k+1))
theorem offDiagMapPA {α:Type u} {β:Type v} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (f:α→β) (l:List α) :
    l.offDiag.map (Prod.map f f)=(l.map f).offDiag := by
  change ((l.zipIdx 0).flatMap (fun p=>(l.eraseIdx p.2).map (Prod.mk p.1))).map (Prod.map f f)=
    ((l.map f).zipIdx 0).flatMap (fun p=>((l.map f).eraseIdx p.2).map (Prod.mk p.1))
  rw [permMapFlatMapCF,offZipMapCF,permFlatMapMapCF]
  apply permFlatMapCongrCF
  intro p
  change ((l.eraseIdx p.2).map (Prod.mk p.1)).map (Prod.map f f)=((l.map f).eraseIdx p.2).map (Prod.mk (f p.1))
  rw [eraseIdxMapCF f l p.2,← basicMapComposePA shift unshift zero,← basicMapComposePA shift unshift zero]
  rfl
end Peanlib.ScopeListSum
