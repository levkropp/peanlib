namespace Peanlib.OrdnodeTraverse
open Ordnode
universe u

theorem splitMinTracePA (c:Cert) {α:Type u} (s:Nat) (l:Ordnode α) (x:α) (r:Ordnode α) :
    Ordnode.splitMin' l x r=(headReadCF x l.toList,Ordnode.eraseMin (Ordnode.node s l x r)) := by
  induction l generalizing s x r with
  | nil=>rfl
  | node ls ll lx lr ihl _=>
    change (let p:=Ordnode.splitMin' ll lx lr; (p.1,Ordnode.balanceR p.2 x r)) =
      (headReadCF x (Ordnode.node ls ll lx lr).toList,Ordnode.balanceR (Ordnode.eraseMin (Ordnode.node ls ll lx lr)) x r)
    rw [ihl ls lx lr,toListNodePA c]
    exact congrArg (fun a=>(a,Ordnode.balanceR (Ordnode.eraseMin (Ordnode.node ls ll lx lr)) x r)) (headAppendCF x ll.toList lx lr.toList).symm

theorem splitMaxTracePA (c:Cert) {α:Type u} (s:Nat) (l:Ordnode α) (x:α) (r:Ordnode α) :
    Ordnode.splitMax' l x r=(Ordnode.eraseMax (Ordnode.node s l x r),lastReadCF x r.toList) := by
  induction r generalizing s l x with
  | nil=>rfl
  | node rs rl rx rr _ ihr=>
    change (let p:=Ordnode.splitMax' rl rx rr; (Ordnode.balanceL l x p.1,p.2)) =
      (Ordnode.balanceL l x (Ordnode.eraseMax (Ordnode.node rs rl rx rr)),lastReadCF x (Ordnode.node rs rl rx rr).toList)
    rw [ihr rs rl rx,toListNodePA c]
    exact congrArg (fun a=>(Ordnode.balanceL l x (Ordnode.eraseMax (Ordnode.node rs rl rx rr)),a)) (lastAppendCF x rl.toList rx rr.toList).symm

theorem splitMinPA (c:Cert) {α:Type u} (s:Nat) (l:Ordnode α) (x:α) (r:Ordnode α) : Ordnode.splitMin' l x r=(Ordnode.findMin' l x,Ordnode.eraseMin (Ordnode.node s l x r)) :=
  (splitMinTracePA c s l x r).trans (congrArg (fun a=>(a,Ordnode.eraseMin (Ordnode.node s l x r))) (minReadPA c l x).symm)

theorem splitMaxPA (c:Cert) {α:Type u} (s:Nat) (l:Ordnode α) (x:α) (r:Ordnode α) : Ordnode.splitMax' l x r=(Ordnode.eraseMax (Ordnode.node s l x r),Ordnode.findMax' x r) :=
  (splitMaxTracePA c s l x r).trans (congrArg (fun a=>(Ordnode.eraseMax (Ordnode.node s l x r),a)) (maxReadPA c r x).symm)
end Peanlib.OrdnodeTraverse
