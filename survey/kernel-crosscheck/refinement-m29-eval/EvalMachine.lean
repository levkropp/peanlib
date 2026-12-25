import RawReadback
open Lean4Lean CompactDependent NativeEval
namespace EvalMachine

structure Checked (o:Obs) where
  entry : CacheEntry
  valid : CacheValid o entry

structure Witness (o:Obs) (e:Expr) (ls:List VLevel) where
  id : Nat
  val : RExpr
  valueRead : o.values id=some val
  semantic : val=instL ls (toR e)

def child (o:Obs) (prior:Array (Checked o)) (subId:Nat) (ls:List VLevel)
    (hs:o.levels subId=some ls) (e:Expr) (ix:Nat) : Option (Witness o e ls) := do
  let p ← prior[ix]?
  if h:p.entry.key.sub=subId ∧ o.terms p.entry.key.expr=some e then
    match hv:o.values p.entry.val with
    | none=>none
    | some v =>
      return ⟨p.entry.val,v,hv,by
        obtain ⟨e',ls',he,hl,_,hv'⟩:=p.valid
        rw [h.1,hs] at hl
        rw [h.2] at he
        simp at hl he
        subst e';subst ls'
        rw [hv] at hv'
        exact Option.some.inj hv'⟩
  else none

structure Witnesses (o:Obs) (es:List Expr) (ls:List VLevel) where
  ids : List Nat
  vals : List RExpr
  reads : List.Forall₂ (fun i v=>o.values i=some v) ids vals
  semantic : vals=es.map fun e=>instL ls (toR e)

def children (o:Obs) (p:Array (Checked o)) (subId:Nat) (ls:List VLevel)
    (hs:o.levels subId=some ls) : (es:List Expr)→List Nat→Option (Witnesses o es ls)
  | [],[]=>some ⟨[],[],.nil,rfl⟩
  | e::es,i::is=>do
    let h←child o p subId ls hs e i
    let t←children o p subId ls hs es is
    return ⟨h.id::t.ids,h.val::t.vals,.cons h.valueRead t.reads,by simp [h.semantic,t.semantic]⟩
  | _,_=>none

def observed (o:Obs) (k:CacheKey) (out:Nat) (e:Expr) (ls:List VLevel)
    (he:o.terms k.expr=some e) (hs:o.levels k.sub=some ls)
    (henv:k.env=NativeSource.emptyEnv)
    (val:RExpr) (hv:o.values out=some val) (hsem:val=instL ls (toR e)) : Checked o :=
  ⟨⟨k,out⟩,⟨e,ls,he,hs,henv,hsem ▸ hv⟩⟩

/-- A cache miss witness can only admit the exact observed native output. For
App it composes already admitted child results in source walk order:
every argument is separately matched to the exact source operand and sub ID. -/
def miss (o:Obs) (prior:Array (Checked o)) (k:CacheKey) (out:Nat)
    (args:List Nat) : Option (Checked o) := do
  if henv:k.env=NativeSource.emptyEnv then
    match he:o.terms k.expr, hs:o.levels k.sub, hv:o.values out with
    | some e,some ls,some v =>
      match hk:e with
      | .app f a =>
        let w:=walk (.app f a) []
        match args with
        | i::is=>do
          let h←child o prior k.sub ls hs w.1 i
          let t←children o prior k.sub ls hs w.2 is
          if hval:v=applyArgs h.val t.vals then
            return observed o k out (.app f a) ls (by simpa [hk] using he) hs henv v hv (by
              rw [hval,h.semantic,t.semantic]
              exact native_spine_exact (.app f a) ls)
          else none
        | []=>none
      | .sort l=>
        if hh:args=[] ∧ v=.sort (l.inst ls) then
          return observed o k out (.sort l) ls (by simpa [hk] using he) hs henv v hv hh.2
        else none
      | .const n us=>
        if hh:args=[] ∧ v=.const n (us.map (VLevel.inst ls)) then
          return observed o k out (.const n us) ls (by simpa [hk] using he) hs henv v hv hh.2
        else none
      | .nat n=>
        if hh:args=[] ∧ v=.nat n then
          return observed o k out (.nat n) ls (by simpa [hk] using he) hs henv v hv hh.2
        else none
    | _,_,_=>none
  else none

/-- Actual closed-cache key consistency, including universe substitution.
Never trust a bare hash slot, raw value ID, or guessed equal expression. -/
def cached (o:Obs) (prior:Array (Checked o)) (k:CacheKey) (out:Nat) (idx:Nat) :
    Option (Checked o) := do
  let p←prior[idx]?
  if h:p.entry=⟨k,out⟩ then
    return ⟨⟨k,out⟩,h ▸ p.valid⟩
  else none

inductive Event where
  | miss (k:CacheKey) (out:Nat) (children:List Nat)
  | hit (k:CacheKey) (out:Nat) (prior:Nat)

def event (o:Obs) (p:Array (Checked o)) : Event→Option (Checked o)
  | .miss k out cs=>miss o p k out cs
  | .hit k out ix=>cached o p k out ix

def run (o:Obs) : List Event→Array (Checked o)→Option (Array (Checked o))
  | [],p=>some p
  | x::xs,p=>do run o xs (p.push (← event o p x))

theorem checked_sound (o:Obs) (p:Checked o)
    (he:o.terms p.entry.key.expr=some e)
    (hs:o.levels p.entry.key.sub=some ls)
    (hv:o.values p.entry.val=some v) :
    erase v=(erase (toR e)).instL ls := by
  obtain ⟨e',ls',he',hs',_,hv'⟩:=p.valid
  rw [he] at he'
  rw [hs] at hs'
  simp at he' hs'
  subst e';subst ls'
  rw [hv] at hv'
  rw [Option.some.inj hv',erase_instL]

theorem typed_transport (o:Obs) (p:Checked o) (env:VEnv) (U:Nat) (G:List VExpr)
    (he:o.terms p.entry.key.expr=some e)
    (hs:o.levels p.entry.key.sub=some ls)
    (hv:o.values p.entry.val=some v)
    (ht:env.HasType U G (erase v) ty) :
    env.HasType U G ((erase (toR e)).instL ls) ty := by
  rw [←checked_sound o p he hs hv]
  exact ht

theorem conversion_transport (o:Obs) (p q:Checked o) (env:VEnv) (U:Nat) (G:List VExpr)
    (he:o.terms p.entry.key.expr=some e)
    (hs:o.levels p.entry.key.sub=some ls)
    (hv:o.values p.entry.val=some v)
    (hf:o.terms q.entry.key.expr=some f)
    (ht:o.levels q.entry.key.sub=some ms)
    (hw:o.values q.entry.val=some w)
    (hc:env.IsDefEq U G (erase v) (erase w) ty) :
    env.IsDefEq U G ((erase (toR e)).instL ls) ((erase (toR f)).instL ms) ty := by
  rw [←checked_sound o p he hs hv,←checked_sound o q hf ht hw]
  exact hc

#print axioms child
#print axioms children
#print axioms miss
#print axioms cached
#print axioms run
#print axioms checked_sound
#print axioms typed_transport
#print axioms conversion_transport
end EvalMachine