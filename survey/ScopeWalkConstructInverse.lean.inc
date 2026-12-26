namespace Peanlib.WalkConstructInverse
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkConstruct Peanlib.WalkConstructIndex Peanlib.WalkSupport Peanlib.WalkDecompose Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem supportNonNilCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : p.support≠[] := by
  cases p <;> intro e <;> cases e
theorem supportChainCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : List.IsChain G.Adj p.support := by
  induction p with
  | nil=>exact List.IsChain.singleton _
  | cons h p ih=>
    cases p with
    | nil=>exact List.IsChain.cons_cons h (List.IsChain.singleton _)
    | cons h' p=>exact List.IsChain.cons_cons h ih
theorem supportHeadCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.support.head (supportNonNilCF p)=a := by cases p <;> rfl
theorem supportLastCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    p.support.getLast (supportNonNilCF p)=b := by
  induction p with
  | nil=>rfl
  | cons h p ih=>cases p <;> exact ih
def fromSupportCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :=
  ofSupportCF p.support (supportNonNilCF p) (supportChainCF p)
def supportCopyCF' {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :=
  p.copy (supportHeadCF p).symm (supportLastCF p).symm
theorem supportRoundtripPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) :
    fromSupportCF p=supportCopyCF' p :=
  walkExtSupportPA c _ _ ((supportConstructExactPA c p.support (supportNonNilCF p) (supportChainCF p)).trans
    (supportCopyCF p (supportHeadCF p).symm (supportLastCF p).symm).symm)
theorem dartsNonNilCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (hp:¬p.Nil) :
    p.darts≠[] := by
  cases p with
  | nil=>exact False.elim (hp Walk.Nil.nil)
  | cons h p=>intro e;cases e
theorem dartsChainCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) : List.IsChain G.DartAdj p.darts := by
  induction p with
  | nil=>exact List.IsChain.nil
  | cons h p ih=>
    cases p with
    | nil=>exact List.IsChain.singleton _
    | cons h' p=>exact List.IsChain.cons_cons rfl ih
theorem dartsHeadCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (hp:¬p.Nil) :
    (p.darts.head (dartsNonNilCF p hp)).fst=a := by
  cases p with
  | nil=>exact False.elim (hp Walk.Nil.nil)
  | cons h p=>rfl
theorem dartsLastCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (hp:¬p.Nil) :
    (p.darts.getLast (dartsNonNilCF p hp)).snd=b := by
  induction p with
  | nil=>exact False.elim (hp Walk.Nil.nil)
  | cons h p ih=>
    cases p with
    | nil=>rfl
    | cons h' p=>exact ih (fun h=>by cases h)
def fromDartsCF {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (hp:¬p.Nil) :=
  ofDartsCF p.darts (dartsNonNilCF p hp) (dartsChainCF p)
def dartsCopyCF' {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (hp:¬p.Nil) :=
  p.copy (dartsHeadCF p hp).symm (dartsLastCF p hp).symm
theorem copyDartsCF {V:Type u} {G:SimpleGraph V} {a b d e:V} (p:G.Walk a b) (ha:a=d) (hb:b=e) :
    (p.copy ha hb).darts=p.darts := by cases ha;cases hb;rfl
theorem walkExtDartsPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p q:G.Walk a b) (e:p.darts=q.darts) : p=q := by
  have len:p.length=q.length:=(walkDartsLengthPA (arithC c) p).symm.trans ((congrArg List.length e).trans (walkDartsLengthPA (arithC c) q))
  induction p with
  | nil=>cases q with | nil=>rfl | cons h q=>nomatch len
  | cons h p ih=>
    cases q with
    | nil=>nomatch len
    | cons h' q=>
      have ep: p.darts=q.darts := (List.cons.inj e).2
      have he:=congrArg (fun (d:G.Dart)=>d.toProd.2) (List.cons.inj e).1
      cases he
      have eq:=ih q ep (Nat.succ.inj len)
      cases eq
      rfl
theorem dartsRoundtripPA (c:Cert) {V:Type u} {G:SimpleGraph V} {a b:V} (p:G.Walk a b) (hp:¬p.Nil) :
    fromDartsCF p hp=dartsCopyCF' p hp :=
  walkExtDartsPA c _ _ ((dartsConstructExactPA c p.darts (dartsNonNilCF p hp) (dartsChainCF p)).trans
    (copyDartsCF p (dartsHeadCF p hp).symm (dartsLastCF p hp).symm).symm)
end Peanlib.WalkConstructInverse
