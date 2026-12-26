
namespace Peanlib.ScopeListSum
universe u
theorem offDiagRowsPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) (a b:α) (l:List α) :
    (a::b::l).offDiag.Perm ((a,b)::(b,a)::((l.map (fun x=>(a,x))++l.map (fun x=>(x,a)))++
      ((l.map (fun x=>(b,x))++l.map (fun x=>(x,b)))++l.offDiag))) := by
  let A:=l.map (fun x=>(a,x))
  let B:=l.map (fun x=>(x,a))
  let C:=l.map (fun x=>(b,x))
  let D:=l.map (fun x=>(x,b))
  have h:=offDiagConsPA shift unshift zero a (b::l)
  change (a::b::l).offDiag.Perm (((a,b)::A)++((b,a)::B)++(b::l).offDiag) at h
  rw [basicAppendAssocPA shift zero] at h
  change (a::b::l).offDiag.Perm ((a,b)::(A++((b,a)::(B++(b::l).offDiag)))) at h
  apply h.trans
  apply List.Perm.cons
  have mid:(A++(b,a)::(B++(b::l).offDiag)).Perm ((b,a)::(A++(B++(b::l).offDiag))):=List.perm_middle
  apply mid.trans
  apply List.Perm.cons
  have q:=offDiagConsPA shift unshift zero b l
  change (b::l).offDiag.Perm ((C++D)++l.offDiag) at q
  have e:=List.Perm.append_left (A++B) q
  rw [basicAppendAssocPA shift zero A B (b::l).offDiag] at e
  exact e

theorem offDiagPermPA {α:Type u} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero) {l r:List α} (p:l.Perm r) :
    l.offDiag.Perm r.offDiag := by
  induction p with
  | nil=>exact .nil
  | cons a p ih =>
    apply (offDiagConsPA shift unshift zero a _).trans
    apply List.Perm.trans _ (offDiagConsPA shift unshift zero a _).symm
    exact List.Perm.append (List.Perm.append (subpermMapPermCF (fun x=>(a,x)) p) (subpermMapPermCF (fun x=>(x,a)) p)) ih
  | swap a b l=>
    apply (offDiagRowsPA shift unshift zero b a l).trans
    apply List.Perm.trans _ (offDiagRowsPA shift unshift zero a b l).symm
    apply (List.Perm.swap (a,b) (b,a) _).trans
    apply List.Perm.cons
    apply List.Perm.cons
    let A:=l.map (fun x=>(a,x))++l.map (fun x=>(x,a))
    let B:=l.map (fun x=>(b,x))++l.map (fun x=>(x,b))
    change (B++(A++l.offDiag)).Perm (A++(B++l.offDiag))
    rw [← basicAppendAssocPA shift zero B A l.offDiag,← basicAppendAssocPA shift zero A B l.offDiag]
    exact List.Perm.append_right _ (permAppendCommCF _ _)
  | trans p q hp hq=>exact hp.trans hq
end Peanlib.ScopeListSum
