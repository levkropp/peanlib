namespace Peanlib.OrdnodePA
open Ordnode
universe u

theorem sizeBinaryTreePA (c:Cert) {α:Type u} (t:BinaryTree α) : t.toOrdNode.size=t.numNodes := by
  induction t with
  | nil=>rfl
  | node x l r ihl ihr=>
    exact cacheTransport c (l.toOrdNode.size+r.toOrdNode.size+1) l.toOrdNode.size r.toOrdNode.size l.numNodes r.numNodes rfl ihl ihr

theorem sizedCachePA (c:Cert) {α:Type u} {s:Nat} {l r:Ordnode α} {x:α} (h:(Ordnode.node s l x r).Sized) : (Ordnode.node s l x r).size=l.size+r.size+1 :=
  cacheTransport c s l.size r.size l.size r.size h.1 rfl rfl

theorem sizedNodeEqPA (c:Cert) {α:Type u} {s:Nat} {l r:Ordnode α} {x:α} (h:(Ordnode.node s l x r).Sized) : Ordnode.node s l x r=Ordnode.node' l x r :=
  congrArg (fun n=>Ordnode.node n l x r) (sizedCachePA c h)

theorem sizedInductionPA (c:Cert) {α:Type u} (t:Ordnode α) (h:t.Sized) (P:Ordnode α→Prop) (base:P Ordnode.nil)
    (step:∀ l x r,P l→P r→P (Ordnode.node' l x r)) : P t := by
  induction t with
  | nil=>exact base
  | node s l x r ihl ihr=>exact (sizedNodeEqPA c h).symm ▸ step l x r (ihl h.2.1) (ihr h.2.2)

theorem sizedPositiveMemPA (c:Cert) {α:Type u} [LE α] [DecidableLE α] (x:α) (t:Ordnode α) (h:t.Sized) (hm:x∈t) : 0<t.size := by
  cases t with
  | nil=>nomatch hm
  | node s l x r=>exact sizedPosPA c h
end Peanlib.OrdnodePA
