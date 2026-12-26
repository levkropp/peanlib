import EnvArena
import Lean
open Lean

namespace StockSource
/-- Original raw frozen expression table, independently authenticated by
exact stock export bytes. Preserve binder mode/names and primitive proj. -/
inductive Node where
 | bvar (i:Nat)
 | sort (l:Level)
 | const (n:Name) (ls:List Level)
 | nat (n:Nat)
 | app (f a:Nat)
 | lam (n:Name) (A b:Nat) (bi:BinderInfo)
 | pi (n:Name) (A b:Nat) (bi:BinderInfo)
 | proj (s:Name) (i v:Nat)
 | letE (n:Name) (A v b:Nat) (nondep:Bool)

structure ExprRow where
 id : Nat
 node : Node

abbrev Table := List (Nat×Expr)
def read (p:Table) (id:Nat) : Option Expr := (p.find? (fun q=>q.1==id)).map Prod.snd

def node (p:Table) : Node → Option Expr
 | .bvar i=>some (.bvar i)
 | .sort l=>some (.sort l)
 | .const n ls=>some (.const n ls)
 | .nat n=>some (.lit (.natVal n))
 | .app f a=>return .app (←read p f) (←read p a)
 | .lam n A b bi=>return .lam n (←read p A) (←read p b) bi
 | .pi n A b bi=>return .forallE n (←read p A) (←read p b) bi
 | .proj s i v=>return .proj s i (←read p v)
 | .letE n A v b nd=>return .letE n (←read p A) (←read p v) (←read p b) nd

def decodeSource (p:Table) : List ExprRow→Option Table
 | []=>some p
 | r::rs=>do
   if (read p r.id).isSome then none else decodeSource ((r.id,←node p r.node)::p) rs

/-- Restricted closed runtime values: no free local, replacement expansion,
PiTyped or unknown constructor. No hidden substitution for an unread slot.
Projection is explicit Lean.Expr syntax, not fabricated opaque constant. -/
inductive Value where
 | sort (l:Level)
 | const (n:Name) (ls:List Level)
 | nat (n:Nat)
 | app (head:Nat) (args:List Nat)
 | closure (isPi:Bool) (source env sub:Nat)
 | proj (s:Name) (i v:Nat)

structure ValueRow where
 raw : Nat
 node : Value

abbrev Subs := List (Nat×(List Name×List Level))
def getSub (ss:Subs) (id:Nat) : Option (List Name×List Level) := (ss.find? (fun q=>q.1==id)).map Prod.snd

def readEnv (ids:List Nat) (p:Array RawEnv.RawSlots) (id:Nat) : Option RawEnv.RawSlots := do
 let i←ids.findIdx? (·==id)
 p[i]?

/-- Stock expression substitution with precisely checked source loose
indices: arbitrary fillers allowed only for actual unread nonreferenced
slots. The resulting target of closed readback must be closed. -/
def closeSource (term:Expr) (p:Table) (ss:RawEnv.RawSlots) (sub:List Name×List Level) : Option Expr := do
 if sub.1.length=sub.2.length ∧ sub.1.Nodup then
   let term:=term.instantiateLevelParams sub.1 sub.2
   let used:=List.range term.looseBVarRange |>.filter term.hasLooseBVar
   if used.all (fun i=>(ss[i]?.join.bind (read p)).isSome) then
     let args:=ss.map fun i=>((i.bind (read p)).getD (.sort .zero))
     let out:=term.instantiate args.toArray
     if !out.hasLooseBVars && !out.hasFVar && !out.hasMVar && !out.hasLevelParam then some out else none
   else none
 else none

def val (ts:Table) (ids:List Nat) (envs:Array RawEnv.RawSlots) (subs:Subs) (p:Table) : Value→Option Expr
 | .sort l=>some (.sort l)
 | .const n ls=>some (.const n ls)
 | .nat n=>some (.lit (.natVal n))
 | .app h as=>return mkAppN (←read p h) (←as.mapM (read p)).toArray
 | .proj s i v=>return .proj s i (←read p v)
 | .closure isPi e env sub=>do
   let t←read ts e
   if (if isPi then t.isForall else t.isLambda) then
     closeSource t p (←readEnv ids envs env) (←getSub subs sub)
   else none

def decodeValues (ts:Table) (ids:List Nat) (envs:Array RawEnv.RawSlots) (subs:Subs)
    (p:Table) : List ValueRow→Option Table
 | []=>some p
 | r::rs=>do
   if (read p r.raw).isSome then none else
     let v←val ts ids envs subs p r.node
     if !v.hasLooseBVars && !v.hasFVar && !v.hasMVar && !v.hasLevelParam then
       decodeValues ts ids envs subs ((r.raw,v)::p) rs
     else none

structure DU where
 frame : Nat
 before : Nat
 unfolded : Nat
 after : Nat
 name : Name
 body : Nat
 params : List Name
 levels : List Level
 args : List Nat

structure IR where
 frame : Nat
 before : Nat
 rawMajor : Nat
 major : Nat
 recName : Name
 ctor : Name
 ordinal : Nat
 rhsSource : Nat
 rhsValue : Nat
 out : Nat
 params : List Name
 levels : List Level
 head : Nat
 majorIndex : Nat
 args : List Nat
 assembled : List Nat

/-- Native unfold_with result must correspond to exact original stock
definition body and actual spine, or a difference must be separately
certified by stock conversion. No assumed semantic equality. -/
def expectedUnfold (ts vs:Table) (u:DU) : Option Expr := do
 let d←read ts u.body
 let args←u.args.mapM (read vs)
 if u.params.length=u.levels.length then
   return mkAppN (d.instantiateLevelParams u.params u.levels) args.toArray
 else none

def expectedIota (ts vs:Table) (i:IR) : Option (Expr×Expr×Expr) := do
 let raw←read ts i.rhsSource
 let head←read vs i.head
 let args←i.args.mapM (read vs)
 let all←i.assembled.mapM (read vs)
 if i.params.length=i.levels.length && head==.const i.recName i.levels then
   let f:=raw.instantiateLevelParams i.params i.levels
   return (mkAppN head args.toArray,f,mkAppN f all.toArray)
 else none
end StockSource