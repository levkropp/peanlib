set_option linter.auxLemma false
namespace Peanlib.WalkConstruct
open SimpleGraph SimpleGraph.Walk Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.WalkDartIndex Peanlib.WalkDartTake Peanlib.WalkAppendLists Peanlib.WalkDecompose Peanlib.WalkDropLists Peanlib.FunctionIterate
universe u
abbrev Cert := Peanlib.WalkIndex.Cert
theorem chainTailCF {α:Type u} {R:α→α→Prop} {a b:α} {l:List α} (h:List.IsChain R (a::b::l)) :
    List.IsChain R (b::l) := by cases h;assumption
def supportM {V:Type u} {G:SimpleGraph V} (l:List V) :=
  ∀ (hne:l≠[]) (hchain:List.IsChain G.Adj l),G.Walk (l.head hne) (l.getLast hne)
def supportStep {V:Type u} {G:SimpleGraph V} (l:List V) :
    List.below (motive:=@supportM V G) l→supportM (G:=G) l :=
  fun f hne hc=>
    SimpleGraph.Walk.ofSupport.match_1 (motive:=fun l hne hc=>List.below (motive:=@supportM V G) l→G.Walk (l.head hne) (l.getLast hne)) l hne hc
      (fun a _ _ _=>Walk.nil)
      (fun a b l _ hchain f=>Walk.cons hchain.rel (f.1 (List.cons_ne_nil b l) (chainTailCF hchain))) f
def ofSupportCF {V:Type u} {G:SimpleGraph V} (l:List V) (hne:l≠[]) (hchain:List.IsChain G.Adj l) :
    G.Walk (l.head hne) (l.getLast hne) :=
  List.brecOn (motive:=@supportM V G) l supportStep hne hchain
def dartsM {V:Type u} {G:SimpleGraph V} (l:List G.Dart) :=
  ∀ (hne:l≠[]) (hchain:List.IsChain G.DartAdj l),G.Walk (l.head hne).fst (l.getLast hne).snd
def dartsStep {V:Type u} {G:SimpleGraph V} (l:List G.Dart) :
    List.below (motive:=@dartsM V G) l→dartsM (G:=G) l :=
  fun f hne hc=>
    SimpleGraph.Walk.ofDarts.match_1 (motive:=fun l hne hc=>List.below (motive:=@dartsM V G) l→G.Walk (l.head hne).fst (l.getLast hne).snd) l hne hc
      (fun a _ _ _=>Walk.cons a.adj Walk.nil)
      (fun a b l _ hchain f=>Walk.cons (hchain.rel ▸ a.adj) (f.1 (List.cons_ne_nil b l) (chainTailCF hchain))) f
def ofDartsCF {V:Type u} {G:SimpleGraph V} (l:List G.Dart) (hne:l≠[]) (hchain:List.IsChain G.DartAdj l) :
    G.Walk (l.head hne).fst (l.getLast hne).snd :=
  List.brecOn (motive:=@dartsM V G) l dartsStep hne hchain
theorem constructSupportPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List V) (hne:l≠[]) (hc:List.IsChain G.Adj l) :
    (ofSupportCF (G:=G) l hne hc).support=l := by
  induction l with
  | nil=>exact False.elim (hne rfl)
  | cons a l ih=>
    cases l with
    | nil=>rfl
    | cons b l=>exact congrArg (List.cons a) (ih (List.cons_ne_nil b l) (chainTailCF hc))
theorem constructSupportLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List V) (hne:l≠[]) (hc:List.IsChain G.Adj l) :
    (ofSupportCF (G:=G) l hne hc).length=l.length-1 := by
  let p:=ofSupportCF (G:=G) l hne hc
  have e:p.length+1=l.length:=(walkSupportLengthPA (arithC c) p).symm.trans (congrArg List.length (constructSupportPA c l hne hc))
  have e':1+p.length=l.length:=(addComm (arithC c) 1 p.length).trans e
  exact (subBySumPA c l.length 1 p.length e').symm
theorem constructDartsPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List G.Dart) (hne:l≠[]) (hc:List.IsChain G.DartAdj l) :
    (ofDartsCF (G:=G) l hne hc).darts=l := by
  induction l with
  | nil=>exact False.elim (hne rfl)
  | cons a l ih=>
    cases l with
    | nil=>cases a with | mk ab adj=>cases ab; rfl
    | cons b l=>
      have eq:a.snd=b.fst:=hc.rel
      have e: (⟨(a.fst,b.fst),eq▸a.adj⟩:G.Dart)=a:=by
        exact dartEqCF _ _ rfl eq.symm
      change _::(ofDartsCF (b::l) (List.cons_ne_nil b l) (chainTailCF hc)).darts=a::b::l
      exact (congrArg (fun d=>d::(ofDartsCF (b::l) (List.cons_ne_nil b l) (chainTailCF hc)).darts) e).trans (congrArg (List.cons a) (ih (List.cons_ne_nil b l) (chainTailCF hc)))
theorem constructDartsLengthPA (c:Cert) {V:Type u} {G:SimpleGraph V} (l:List G.Dart) (hne:l≠[]) (hc:List.IsChain G.DartAdj l) :
    (ofDartsCF (G:=G) l hne hc).length=l.length :=
  (walkDartsLengthPA (arithC c) _).symm.trans (congrArg List.length (constructDartsPA c l hne hc))
end Peanlib.WalkConstruct
