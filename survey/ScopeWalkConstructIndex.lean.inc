namespace Peanlib.WalkConstructIndex
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkConstruct Peanlib.WalkSupport Peanlib.WalkSupportTake Peanlib.WalkDartTake Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem supportConstructTallyPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List V) (hne:l≠[]) (hc:List.IsChain G.Adj l) :
    (ofSupportCF (G:=G) l hne hc).length+1=l.length := by
  induction l with
  | nil=>exact False.elim (hne rfl)
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>
      exact congrArg Nat.succ (ih (List.cons_ne_nil b l) (chainTailCF hc))
theorem supportConstructReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List V) (hne:l≠[]) (hc:List.IsChain G.Adj l)
    (i:Nat) (h:i<(ofSupportCF (G:=G) l hne hc).support.length) (h':i<l.length) :
    (ofSupportCF (G:=G) l hne hc).support.get ⟨i,h⟩=l.get ⟨i,h'⟩ := by
  induction l generalizing i with
  | nil=>exact False.elim (hne rfl)
  | cons a l ih=>
    cases l with
    | nil=>
      cases i with
      | zero=>rfl
      | succ i=>exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h'))
    | cons b l=>
      cases i with
      | zero=>rfl
      | succ i=>exact ih (List.cons_ne_nil b l) (chainTailCF hc) i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
theorem supportConstructExactPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List V) (hne:l≠[]) (hc:List.IsChain G.Adj l) :
    (ofSupportCF (G:=G) l hne hc).support=l :=
  listExtGetCF _ _ ((walkSupportLengthPA (arithC c) _).trans (supportConstructTallyPA c l hne hc)) (supportConstructReadPA c l hne hc)
theorem dartsConstructTallyPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List G.Dart) (hne:l≠[]) (hc:List.IsChain G.DartAdj l) :
    (ofDartsCF (G:=G) l hne hc).length=l.length := by
  induction l with
  | nil=>exact False.elim (hne rfl)
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>exact congrArg Nat.succ (ih (List.cons_ne_nil b l) (chainTailCF hc))
theorem dartsConstructReadPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List G.Dart) (hne:l≠[]) (hc:List.IsChain G.DartAdj l)
    (i:Nat) (h:i<(ofDartsCF (G:=G) l hne hc).darts.length) (h':i<l.length) :
    (ofDartsCF (G:=G) l hne hc).darts.get ⟨i,h⟩=l.get ⟨i,h'⟩ := by
  induction l generalizing i with
  | nil=>exact False.elim (hne rfl)
  | cons a l ih=>
    cases l with
    | nil=>
      cases i with
      | zero=>exact dartEqCF _ _ rfl rfl
      | succ i=>exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ h'))
    | cons b l=>
      cases i with
      | zero=>exact dartEqCF _ _ rfl hc.rel.symm
      | succ i=>exact ih (List.cons_ne_nil b l) (chainTailCF hc) i (Nat.lt_of_succ_lt_succ h) (Nat.lt_of_succ_lt_succ h')
theorem dartsConstructExactPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List G.Dart) (hne:l≠[]) (hc:List.IsChain G.DartAdj l) :
    (ofDartsCF (G:=G) l hne hc).darts=l :=
  listExtGetCF _ _ ((walkDartsLengthPA (arithC c) _).trans (dartsConstructTallyPA c l hne hc)) (dartsConstructReadPA c l hne hc)
theorem edgesConstructExactPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List G.Dart) (hne:l≠[]) (hc:List.IsChain G.DartAdj l) :
    (ofDartsCF (G:=G) l hne hc).edges=l.map Dart.edge :=
  congrArg (List.map Dart.edge) (dartsConstructExactPA c l hne hc)
end Peanlib.WalkConstructIndex
