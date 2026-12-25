import EvalMachine
import RawTermInvariant
open Lean4Lean CompactDependent NativeEval EvalMachine RawTermInvariant
namespace EvalBinding

structure Ids where
  terms : Array Nat
  values : Array Nat
  subs : Array Nat
  events : Array Nat

structure RawEvent where
  id : Nat
  expr : Nat
  env : Nat
  sub : Nat
  value : Nat
  cache : Bool
  priors : List Nat

def key : Event→CacheKey
  | .miss k _ _=>k
  | .hit k _ _=>k
def valueId : Event→Nat
  | .miss _ v _=>v
  | .hit _ v _=>v
def refs : Event→List Nat
  | .miss _ _ cs=>cs
  | .hit _ _ p=>[p]
def isCache : Event→Bool
  | .miss ..=>false
  | .hit ..=>true

def keys (events:Array Event) (refs:List Nat) : Option (List Nat) :=
  refs.mapM fun i=>(events[i]?).map fun e=>(key e).expr

def idMatch (maps:Ids) (i:Nat) (e:Event) (r:RawEvent) : Bool :=
  decide (maps.events[i]?=some r.id ∧ maps.terms[(key e).expr]?=some r.expr ∧
    maps.subs[(key e).sub]?=some r.sub ∧ maps.values[valueId e]?=some r.value ∧
    (key e).env=r.env ∧ isCache e=r.cache ∧
    (refs e).mapM (fun j=>maps.events[j]?)=some r.priors) &&
  (refs e).all fun j=>decide (j<i)

theorem idMatch_exact (maps:Ids) (i:Nat) (e:Event) (r:RawEvent)
    (h:idMatch maps i e r=true) :
    maps.events[i]?=some r.id ∧ maps.terms[(key e).expr]?=some r.expr ∧
    maps.subs[(key e).sub]?=some r.sub ∧ maps.values[valueId e]?=some r.value ∧
    (key e).env=r.env ∧ isCache e=r.cache ∧
    (refs e).mapM (fun j=>maps.events[j]?)=some r.priors ∧ ∀ j∈refs e,j<i := by
  simp [idMatch,List.all_eq_true] at h
  exact ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2.1,h.1.2.2.2.2.1,h.1.2.2.2.2.2.1,h.1.2.2.2.2.2.2,h.2⟩

/-- Exact actual ExprId operand order checked independently of structural
expression equality. Prior event refs must already exist. The raw source
head/arguments come from verified source-shaped checked arena traversal. -/
def walkMatch (s:State) (events:Array Event) (e:Event) : Bool :=
  match e with
  | .hit ..=>true
  | .miss k _ cs=>
    match s.nodes[k.expr]? with
    | none=>false
    | some (.app ..)=>
      match RawTerm.walkIds (fun i=>s.nodes[i]?) s.nodes.size k.expr [],keys events cs with
      | some (h,as),some ks=>decide (ks=h::as)
      | _,_=>false
    | some _=>decide (cs=[])

theorem walkMatch_app_exact (s:State) (events:Array Event) (k:CacheKey) (v:Nat)
    (cs:List Nat) (f a:Nat) (hn:s.nodes[k.expr]?=some (.app f a))
    (h:walkMatch s events (.miss k v cs)=true) :
    ∃ head args,RawTerm.walkIds (fun i=>s.nodes[i]?) s.nodes.size k.expr []=some (head,args) ∧
      keys events cs=some (head::args) := by
  unfold walkMatch at h
  simp only [hn] at h
  cases hw:RawTerm.walkIds (fun i=>s.nodes[i]?) s.nodes.size k.expr [] with
  | none=>simp [hw] at h
  | some p=>
    rcases p with ⟨head,args⟩
    cases hk:keys events cs with
    | none=>simp [hw,hk] at h
    | some ks=>
      simp [hw,hk] at h
      subst ks
      exact ⟨head,args,rfl,rfl⟩

theorem walkMatch_semantic (rows:List RawTerm.Row) (s:State)
    (hs:RawTermInvariant.run empty rows=some s) (events:Array Event) (k:CacheKey) (v:Nat)
    (cs:List Nat) (f a:Nat) (hn:s.nodes[k.expr]?=some (.app f a))
    (he:s.terms[k.expr]?=some e)
    (h:walkMatch s events (.miss k v cs)=true) :
    ∃ head args he' as',
      keys events cs=some (head::args) ∧
      s.terms[head]?=some he' ∧
      args.mapM (fun i=>s.terms[i]?)=some as' ∧ walk e []=(he',as') := by
  obtain ⟨head,args,hw,hk⟩:=walkMatch_app_exact s events k v cs f a hn h
  obtain ⟨hE,aE,hhe,hae,hwalk⟩:=admitted_walk_exact rows s hs s.nodes.size k.expr [] e [] he rfl (head,args) hw
  exact ⟨head,args,hE,aE,hk,hhe,hae,hwalk⟩

def checkAll (maps:Ids) (s:State) (ev:Array Event) (rs:Array RawEvent) : Bool :=
  decide (ev.size=rs.size ∧ ev.size=maps.events.size) &&
    (List.range ev.size).all fun i=>
      match ev[i]?,rs[i]? with
      | some e,some r=>idMatch maps i e r && walkMatch s ev e
      | _,_=>false

theorem checkAll_exact (maps:Ids) (s:State) (ev:Array Event) (rs:Array RawEvent)
    (h:checkAll maps s ev rs=true) (i:Nat) (hi:i<ev.size)
    (he:ev[i]?=some e) (hr:rs[i]?=some r) :
    idMatch maps i e r=true ∧ walkMatch s ev e=true := by
  simp only [checkAll,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have hp:=h.2 i (List.mem_range.mpr hi)
  simpa [he,hr,Bool.and_eq_true] using hp

#print axioms idMatch_exact
#print axioms walkMatch_app_exact
#print axioms walkMatch_semantic
#print axioms checkAll_exact
end EvalBinding