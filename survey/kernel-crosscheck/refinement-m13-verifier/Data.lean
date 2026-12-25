import Replay
import Lean
open Peanis Lean
def Option.toResult (o : Option α) (msg : String) : Except String α :=
  match o with | some x => .ok x | none => .error msg

namespace PAData
def targetName := Name.str (Name.str .anonymous "Replay") "target"
def certName := Name.str (Name.str .anonymous "Replay") "certificate"
inductive Tag where
  | termVar | termZero | termSucc | termAdd | termMul
  | formBot | formEq | formMem | formImp | formAllN | formAllS
  | lawRefl | lawInjective | lawNonzero | lawAddZero | lawAddSucc | lawMulZero | lawMulSucc
  | proofHole | proofHyp | proofLaw | proofIntro | proofApp | proofDne | proofGenN | proofGenS
  | proofSpecN | proofSpecS | proofSubst | proofInd | proofComp
  deriving DecidableEq, Repr
def tagOf (n : Name) : Option Tag :=
  [(``Term.var,.termVar),(``Term.zero,.termZero),(``Term.succ,.termSucc),(``Term.add,.termAdd),(``Term.mul,.termMul),
    (``Form.bot,.formBot),(``Form.eq,.formEq),(``Form.mem,.formMem),(``Form.imp,.formImp),(``Form.allN,.formAllN),(``Form.allS,.formAllS),
    (``Law.refl,.lawRefl),(``Law.injective,.lawInjective),(``Law.nonzero,.lawNonzero),(``Law.addZero,.lawAddZero),(``Law.addSucc,.lawAddSucc),(``Law.mulZero,.lawMulZero),(``Law.mulSucc,.lawMulSucc),
    (``Proof.hole,.proofHole),(``Proof.hyp,.proofHyp),(``Proof.law,.proofLaw),(``Proof.intro,.proofIntro),(``Proof.app,.proofApp),(``Proof.dne,.proofDne),(``Proof.genN,.proofGenN),(``Proof.genS,.proofGenS),(``Proof.specN,.proofSpecN),(``Proof.specS,.proofSpecS),(``Proof.subst,.proofSubst),(``Proof.ind,.proofInd),(``Proof.comp,.proofComp)]
    |>.findSome? fun (k,t) => if k == n then some t else none

def arity : Tag → Nat
  | .termZero | .formBot | .proofHole | .proofHyp => 0
  | .termVar | .termSucc | .formAllN | .formAllS | .lawRefl | .lawNonzero
  | .lawAddZero | .lawMulZero | .proofLaw | .proofIntro | .proofDne | .proofGenN
  | .proofGenS | .proofInd | .proofComp => 1
  | .termAdd | .termMul | .formEq | .formMem | .formImp | .lawInjective
  | .lawAddSucc | .lawMulSucc => 2
  | .proofApp | .proofSpecN | .proofSpecS => 3
  | .proofSubst => 5

inductive Value where
  | nat (n : Nat)
  | term (t : Peanis.Term)
  | form (p : Form)
  | law (l : Law)
  | proof (d : Proof)
  | pending (t : Tag) (args : List Value)

def construct : Tag → List Value → Option Value
  | .termVar,[.nat n] => some (.term (.var n))
  | .termZero,[] => some (.term .zero)
  | .termSucc,[.term a] => some (.term (.succ a))
  | .termAdd,[.term a,.term b] => some (.term (.add a b))
  | .termMul,[.term a,.term b] => some (.term (.mul a b))
  | .formBot,[] => some (.form .bot)
  | .formEq,[.term a,.term b] => some (.form (.eq a b))
  | .formMem,[.term a,.nat i] => some (.form (.mem a i))
  | .formImp,[.form a,.form b] => some (.form (.imp a b))
  | .formAllN,[.form p] => some (.form (.allN p))
  | .formAllS,[.form p] => some (.form (.allS p))
  | .lawRefl,[.term a] => some (.law (.refl a))
  | .lawInjective,[.term a,.term b] => some (.law (.injective a b))
  | .lawNonzero,[.term a] => some (.law (.nonzero a))
  | .lawAddZero,[.term a] => some (.law (.addZero a))
  | .lawAddSucc,[.term a,.term b] => some (.law (.addSucc a b))
  | .lawMulZero,[.term a] => some (.law (.mulZero a))
  | .lawMulSucc,[.term a,.term b] => some (.law (.mulSucc a b))
  | .proofHole,[] => some (.proof .hole)
  | .proofHyp,[] => some (.proof .hyp)
  | .proofLaw,[.law l] => some (.proof (.law l))
  | .proofIntro,[.proof d] => some (.proof (.intro d))
  | .proofApp,[.form a,.proof f,.proof x] => some (.proof (.app a f x))
  | .proofDne,[.proof d] => some (.proof (.dne d))
  | .proofGenN,[.proof d] => some (.proof (.genN d))
  | .proofGenS,[.proof d] => some (.proof (.genS d))
  | .proofSpecN,[.form p,.term t,.proof d] => some (.proof (.specN p t d))
  | .proofSpecS,[.form p,.nat i,.proof d] => some (.proof (.specS p i d))
  | .proofSubst,[.form p,.term a,.term b,.proof e,.proof d] => some (.proof (.subst p a b e d))
  | .proofInd,[.form p] => some (.proof (.ind p))
  | .proofComp,[.form p] => some (.proof (.comp p))
  | _,_ => none

def makeConst (t : Tag) : Option Value :=
  if arity t == 0 then construct t [] else some (.pending t [])

def apply : Value → Value → Option Value
  | .pending t as,a =>
    let args := as ++ [a]
    if args.length < arity t then some (.pending t args)
    else if args.length == arity t then construct t args else none
  | _,_ => none

def field (j : Json) (k : String) : Option Json := (j.getObjVal? k).toOption
def natField (j : Json) (k : String) : Option Nat := (field j k).bind (·.getNat?.toOption)
def strField (j : Json) (k : String) : Option String := (field j k).bind (·.getStr?.toOption)

inductive DataNode where
  | constant (t : Tag)
  | app (f a : Nat)
  | nat (n : Nat)
  | unsupported
  deriving Repr

def projectExpr (names : Array Name) (j : Json) : DataNode :=
  (if let some c := field j "const" then do
    let id ← natField c "name"
    let n ← names[id]?
    let us ← (field c "us").bind (·.getArr?.toOption)
    if !us.isEmpty then none else
      let t ← tagOf n
      some (DataNode.constant t)
  else if let some a := field j "app" then do
    let f ← natField a "fn"
    let x ← natField a "arg"
    some (DataNode.app f x)
  else if let some n := strField j "natVal" then
    n.toNat?.map DataNode.nat
  else none).getD .unsupported

def step (values : Array (Option Value)) : DataNode → Option Value
  | .constant t => makeConst t
  | .app f a => do
    let fv ← values[f]?.join
    let av ← values[a]?.join
    apply fv av
  | .nat n => some (.nat n)
  | .unsupported => none

def decodeExpr (names : Array Name) (values : Array (Option Value)) (j : Json) : Option Value :=
  step values (projectExpr names j)

structure Result where
  target : Form
  certificate : Proof
  targetId : Nat
  certId : Nat
  exprCount : Nat
  dataCount : Nat

def decodeFile (input : String) : Except String Result := do
  let mut names : Array Name := #[Name.anonymous]
  let mut values : Array (Option Value) := #[]
  let mut dataCount := 0
  let mut target : Option (Form × Nat) := none
  let mut cert : Option (Proof × Nat) := none
  for line in input.splitOn "
" do
    if line.trimAscii.isEmpty then continue
    let j ← Json.parse line
    if let some i := natField j "in" then
      if i != names.size then throw "name ID not dense"
      let node ← (field j "str").orElse (fun _ => field j "num") |>.toResult "bad name"
      let pre ← (natField node "pre").toResult "bad prefix"
      let p ← names[pre]?.toResult "prefix missing"
      let n ← match strField node "str",natField node "i" with
        | some s,none => pure (Name.str p s)
        | none,some k => pure (Name.num p k)
        | _,_ => throw "invalid name component"
      names := names.push n
    else if let some i := natField j "ie" then
      if i != values.size then throw "expression ID not dense"
      let v := decodeExpr names values j
      if v.isSome then dataCount := dataCount+1
      values := values.push v
    else if let some d := field j "def" then
      let some id := natField d "name" | continue
      let some n := names[id]? | throw "bad def name"
      if n == targetName || n == certName then
        let v ← (natField d "value").toResult "missing target value"
        let lp ← (field d "levelParams").bind (·.getArr?.toOption) |>.toResult "missing levels"
        if !lp.isEmpty then throw "data definition has universes"
        let data ← values[v]?.join.toResult "unsupported data definition"
        match n == targetName, data with
        | true,.form p =>
          if target.isSome then throw "duplicate target" else target := some (p,v)
        | false,.proof d =>
          if cert.isSome then throw "duplicate certificate" else cert := some (d,v)
        | _,_ => throw "wrong data type"
  let (p,pi) ← target.toResult "target absent"
  let (d,di) ← cert.toResult "certificate absent"
  return ⟨p,d,pi,di,values.size,dataCount⟩
end PAData