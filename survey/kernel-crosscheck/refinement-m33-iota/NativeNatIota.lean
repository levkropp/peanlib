import NatIotaAuthority
open Lean4Lean CompactDependent RestrictedDependent TypedConversion TypedIota
namespace NativeNatIota
structure Obs where
  contexts : Nat → Option (List RExpr)
  values : Nat → Nat → Option RExpr
  terms : Nat → Option RExpr
  spines : Nat → Option (Nat×List Nat)
  ruleRawId : Name → Nat → Option Nat

inductive MajorKind where | ctor | zero | succ deriving DecidableEq

structure Event where
  ctx : Nat
  before : Nat
  rawMajor : Nat
  major : Nat
  recName : Name
  ctorName : Name
  ordinal : Nat
  rhsExpr : Nat
  rhsVal : Nat
  out : Nat
  params : Nat
  motives : Nat
  minors : Nat
  indices : Nat
  nfields : Nat
  k : Bool
  eta : Bool
  string : Bool
  kind : MajorKind
  levels : List VLevel
  args : List Nat
  assembled : List Nat

/-- Exact logical constructor fields for the ordinary native Nat branch.
Literal predecessor is matched to its denotation, not inferred from an
untrusted number or a native success flag. No K, eta or string conversion. -/
def checkMajor (o:Obs) (e:Event) (rule:Nat) : Option (List Nat) := do
  let a ← o.values e.ctx e.rawMajor
  let m ← o.values e.ctx e.major
  if compact a=compact m then
    if rule=0 then
      if e.kind=.zero ∧ m=.nat 0 then some []
      else if e.kind=.ctor ∧ m=.const `Nat.zero [] then some []
      else none
    else if rule=1 then
      match e.kind,m with
      | .succ,.nat (n+1) =>
        let p ← e.assembled[3]?
        let q ← o.values e.ctx p
        if compact q=.nat n then some [p] else none
      | .ctor,.app (.const c []) n =>
        if c=`Nat.succ then
          let (h,fs) ← o.spines e.major
          let hd ← o.values e.ctx h
          let p ← fs[0]?
          let q ← o.values e.ctx p
          if hd=.const `Nat.succ [] ∧ fs.length=1 ∧ q=n then some [p] else none
        else none
      | _,_=>none
    else none
  else none

structure Checked (o:Obs) (e:Event) (A:RExpr) where
  g : List RExpr
  input : RExpr
  output : RExpr
  contextRead : o.contexts e.ctx=some g
  inputRead : o.values e.ctx e.before=some input
  outputRead : o.values e.ctx e.out=some output
  proof : EqR NatIotaAuthority.C NatIotaAuthority.rules 0 g input output A

/-- Actual reduce_ind_rec ordinary Nat subpath. The authenticated raw rule
identity, complete raw lhs/spine, exact normalized major, suffix assembled
arguments, instantiated closed RHS and exact returned raw application are
checked before invoking the proof-producing typed iota scheme. -/
def check (o:Obs) (e:Event) (A:RExpr) : Option (Checked o e A) := do
  if e.recName=`Nat.rec ∧ e.params=0 ∧ e.motives=1 ∧ e.minors=2 ∧ e.indices=0 ∧
      !e.k && !e.eta && !e.string && e.levels.length==1 && e.args.length>=4 then
    if e.ordinal<2 ∧ e.nfields=e.ordinal ∧
      e.ctorName=(if e.ordinal=0 then `Nat.zero else `Nat.succ) ∧
      o.ruleRawId e.recName e.ordinal=some e.rhsExpr ∧ e.args[3]?=some e.rawMajor then
      let r := if e.ordinal=0 then NatIotaAuthority.rz else NatIotaAuthority.rs
      have hr : r ∈ NatIotaAuthority.rules := by dsimp [r,NatIotaAuthority.rules]; split <;> simp
      let rawRhs ← o.terms e.rhsExpr
      let rVal ← o.values e.ctx e.rhsVal
      let (head,as) ← o.spines e.before
      let hd ← o.values e.ctx head
      let args ← e.args.mapM (o.values e.ctx)
      let fields ← checkMajor o e e.ordinal
      let all ← e.assembled.mapM (o.values e.ctx)
      if rawRhs=r.rhs ∧ rVal=instL e.levels r.rhs ∧
        as=e.args ∧ hd=.const `Nat.rec e.levels ∧
        e.assembled=e.args.take 3 ++ fields ++ e.args.drop 4 then
        match hg:o.contexts e.ctx,hi:o.values e.ctx e.before,ho:o.values e.ctx e.out with
        | some g,some input,some output =>
          if input=SleanIota.apps hd args ∧ output=SleanIota.apps rVal all then
            let p ← SleanIota.actualIota NatIotaAuthority.C NatIotaAuthority.rules 0 g r hr e.levels all input output A
            return ⟨g,input,output,hg,hi,ho,p.down⟩
          else none
        | _,_,_=>none
      else none
    else none
  else none

theorem sound {o:Obs} {e:Event} {A:RExpr} {x:Checked o e A}
    (_h:check o e A=some x) : EqR NatIotaAuthority.C NatIotaAuthority.rules 0 x.g x.input x.output A := x.proof
#print axioms checkMajor
#print axioms check
#print axioms sound

/-- Continue from an actual raw iota return value to the exact terminal
native WHNF readback. Every beta/delta/iota step is typed by the prior
independent model; a bounded failure never grants a conversion. -/
structure Terminal (o:Obs) (e:Event) (A:RExpr) (target:Nat) where
  g : List RExpr
  input : RExpr
  result : RExpr
  contextRead : o.contexts e.ctx=some g
  inputRead : o.values e.ctx e.before=some input
  resultRead : o.values e.ctx target=some result
  proof : EqR NatIotaAuthority.C NatIotaAuthority.rules 0 g input result A

def post (o:Obs) (e:Event) (A:RExpr) (target fuel:Nat) :
    Option (Terminal o e A target) := do
  let q ← check o e A
  match hr:o.values e.ctx target with
  | none=>none
  | some result =>
    let h ← SleanIota.seek NatIotaAuthority.C NatIotaAuthority.rules 0 q.g result A fuel q.output (.trans (.symm q.proof) q.proof)
    return ⟨q.g,q.input,result,q.contextRead,q.inputRead,hr,.trans q.proof h.down⟩

/-- Compose the M15/M33 RExpr iota witnesses into M31's actual typed frame
relation. The same raw contextual identities and independently established
gamma must agree. Equality of environments is explicit, never inferred
from names or native checker success. -/
def toFrame (o:Obs) (t:NativeTyping.Obs) (hEnv:t.env=NatIotaAuthority.env) (hU:t.U=0)
    (e:Event) (A:RExpr) (target:Nat) (q:Terminal o e A target) :
    Option (NativeTyping.Checked t) := do
  let g ← NativeTyping.readCtx t e.ctx
  if h:g.gamma=q.g.map erase then
    have pr : t.env.IsDefEq t.U g.gamma (erase q.input) (erase q.result) (erase A) :=
      hEnv.symm ▸ hU.symm ▸ h.symm ▸ q.proof
    NativeTyping.emit t (.C e.ctx e.before target (erase A))
      (.eq g (erase q.input) (erase q.result) (erase A)) pr
  else none

def sameRead (o:NativeTyping.Obs) (c l r:Nat) (A:VExpr) : Option (NativeTyping.Checked o) := do
  let g ← NativeTyping.readCtx o c
  let x ← o.values c l
  let y ← o.values c r
  if h:x=y then
    let t ← TypedLazy.typed o.env o.U g.gamma x A
    NativeTyping.emit o (.C c l r A) (.eq g x y A) (h ▸ t.down)
  else none

def completeLeft (o:NativeTyping.Obs) (p:Array (NativeTyping.Checked o)) (c l r mid i j:Nat) (A:VExpr) : Option (NativeTyping.Checked o) := do
  let g ← NativeTyping.readCtx o c
  let x ← o.values c l
  let y ← o.values c r
  let z ← o.values c mid
  let a ← NativeTyping.take o p i (.C c l mid A) (.eq g x z A)
  let b ← NativeTyping.take o p j (.C c mid r A) (.eq g z y A)
  NativeTyping.emit o (.C c l r A) (.eq g x y A) (.trans a.down b.down)

#print axioms post
#print axioms toFrame
#print axioms sameRead
#print axioms completeLeft

end NativeNatIota