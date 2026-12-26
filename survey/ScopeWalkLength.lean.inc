namespace Peanlib.WalkLength
open SimpleGraph SimpleGraph.Walk Peanlib.FunctionIterate
universe u
abbrev Cert := type_of% Replay.exportedNegative
theorem addLeftStepPA (c:Cert) (a b:Nat) : a.succ+b=(a+b).succ :=
  (addComm c a.succ b).trans ((addSucc c b a).trans (congrArg Nat.succ (addComm c b a)))
theorem addLeftZeroPA (c:Cert) (a:Nat) : 0+a=a :=
  (addComm c 0 a).trans (addZero c a)
theorem walkAppendLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v w:V} (p:G.Walk u v) (q:G.Walk v w) :
    (p.append q).length=p.length+q.length := by
  induction p with
  | nil=>exact (addLeftZeroPA c q.length).symm
  | cons h p ih=>
    change (p.append q).length.succ=p.length.succ+q.length
    exact (congrArg Nat.succ (ih q)).trans (addLeftStepPA c p.length q.length).symm
theorem walkReverseAuxLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v w:V} (p:G.Walk u v) (q:G.Walk u w) :
    (p.reverseAux q).length=p.length+q.length := by
  induction p with
  | nil=>exact (addLeftZeroPA c q.length).symm
  | cons h p ih=>
    change (p.reverseAux (Walk.cons h.symm q)).length=p.length.succ+q.length
    exact (ih (Walk.cons h.symm q)).trans ((addSucc c p.length q.length).trans (addLeftStepPA c p.length q.length).symm)
theorem walkReverseLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.reverse.length=p.length :=
  (walkReverseAuxLengthPA c p Walk.nil).trans (addZero c p.length)
theorem walkSupportLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.support.length=p.length+1 := by
  induction p with
  | nil=>rfl
  | cons h p ih=>
    change p.support.length.succ=p.length.succ+1
    exact (congrArg Nat.succ ih).trans (addLeftStepPA c p.length 1).symm
theorem walkDartsLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.darts.length=p.length := by
  induction p with
  | nil=>rfl
  | cons h p ih=>
    change p.darts.length.succ=p.length.succ
    exact (addSucc c p.darts.length 0).symm.trans ((congrArg (fun n=>n+1) ih).trans (addSucc c p.length 0))
theorem listMapLengthPA (c:Cert) {α β:Type u} (f:α→β) (l:List α) : (l.map f).length=l.length := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    exact (addSucc c (l.map f).length 0).symm.trans ((congrArg (fun n=>n+1) ih).trans (addSucc c l.length 0))
theorem walkEdgesLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} {u v:V} (p:G.Walk u v) :
    p.edges.length=p.length :=
  (listMapLengthPA c SimpleGraph.Dart.edge p.darts).trans (walkDartsLengthPA c p)
end Peanlib.WalkLength
