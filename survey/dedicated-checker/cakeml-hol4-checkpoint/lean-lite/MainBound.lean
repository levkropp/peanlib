import Peanis.Kernel
open Peanis
def Option.toResult (o : Option α) (msg : String) : Except String α :=
  match o with | some x => .ok x | none => .error msg

namespace PAData
inductive Tag where
  | termVar | termZero | termSucc | termAdd | termMul
  | formBot | formEq | formMem | formImp | formAllN | formAllS
  | lawRefl | lawInjective | lawNonzero | lawAddZero | lawAddSucc | lawMulZero | lawMulSucc
  | proofHole | proofHyp | proofLaw | proofIntro | proofApp | proofDne | proofGenN | proofGenS
  | proofSpecN | proofSpecS | proofSubst | proofInd | proofComp
  deriving DecidableEq, Repr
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

inductive DataNode where
  | constant (t : Tag)
  | app (f a : Nat)
  | nat (n : Nat)
  | unsupported
  deriving Repr

def step (values : Array (Option Value)) : DataNode → Option Value
  | .constant t => makeConst t
  | .app f a => do
    let fv ← values[f]?.join
    let av ← values[a]?.join
    apply fv av
  | .nat n => some (.nat n)
  | .unsupported => none

def runData (nodes : List DataNode) (values : Array (Option Value)) :
    Array (Option Value) :=
  nodes.foldl (fun vs n => vs.push (step vs n)) values
structure RootData where
  target : Form
  certificate : Proof

def selectRoots (nodes : List DataNode) (t p : Nat) : Option RootData := do
  let vals := runData nodes #[]
  let .form goal ← vals[t]?.join | none
  let .proof cert ← vals[p]?.join | none
  return ⟨goal,cert⟩

def tags : Array Tag := #[.termVar,.termZero,.termSucc,.termAdd,.termMul,
  .formBot,.formEq,.formMem,.formImp,.formAllN,.formAllS,
  .lawRefl,.lawInjective,.lawNonzero,.lawAddZero,.lawAddSucc,.lawMulZero,.lawMulSucc,
  .proofHole,.proofHyp,.proofLaw,.proofIntro,.proofApp,.proofDne,.proofGenN,.proofGenS,
  .proofSpecN,.proofSpecS,.proofSubst,.proofInd,.proofComp]

def decimal (s : String) : Except String Nat := do
  let n ← s.toNat?.toResult "nondecimal integer"
  if toString n != s then throw "noncanonical decimal"
  return n

def parseNode (line : String) (i : Nat) : Except String DataNode := do
  match line.splitOn " " with
  | ["N",n] => return .nat (← decimal n)
  | ["C",n] =>
    let t ← decimal n
    let tag ← tags[t]?.toResult "unknown tag"
    return .constant tag
  | ["A",f,a] =>
    let fi ← decimal f
    let ai ← decimal a
    if fi >= i || ai >= i then throw "not prior row IDs"
    return .app fi ai
  | _ => throw "bad data row"

structure ParsedStream where
  nodes : List DataNode
  targetId : Nat
  certId : Nat

def parseStream (input : String) : Except String ParsedStream := do
  match input.splitOn "
" with
  | header :: lines =>
    let ["M12-CONSTRUCTOR-1",sz] := header.splitOn " " | throw "bad stream header"
    let n ← decimal sz
    if lines.length != n+3 then throw "wrong row count or trailing content"
    let nodes ← (lines.take n).zipIdx.mapM fun (line,i) => parseNode line i
    let [t,p,""] := lines.drop n | throw "missing final LF or roots"
    let ["T",tg] := t.splitOn " " | throw "missing target root"
    let ["P",pf] := p.splitOn " " | throw "missing certificate root"
    let ti ← decimal tg
    let pi ← decimal pf
    if ti >= n || pi >= n then throw "root out of range"
    return ⟨nodes,ti,pi⟩
  | [] => throw "empty stream"


end PAData
open Peanis PAData
def authorizedTarget : Form := (Peanis.Form.allN (Peanis.Form.allN (Peanis.Form.allN (Peanis.Form.allN (Peanis.Form.allN (Peanis.Form.allN (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.succ Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 7)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.var 6) (Peanis.Term.var 0)) (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 5) (Peanis.Term.var 4)))) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.var 6) Peanis.Term.zero) (Peanis.Form.eq (Peanis.Term.var 2) Peanis.Term.zero)) (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.succ Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 7)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0)) (Peanis.Term.var 8)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.mul (Peanis.Term.var 7) (Peanis.Term.var 3)) (Peanis.Term.var 0)) (Peanis.Term.var 5)) Peanis.Form.bot)) Peanis.Form.bot) Peanis.Form.bot)) Peanis.Form.bot)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.var 6) Peanis.Term.zero) (Peanis.Form.eq (Peanis.Term.var 1) Peanis.Term.zero)) (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.succ Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 7)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0)) (Peanis.Term.var 8)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.mul (Peanis.Term.var 7) (Peanis.Term.var 2)) (Peanis.Term.var 0)) (Peanis.Term.var 4)) Peanis.Form.bot)) Peanis.Form.bot) Peanis.Form.bot)) Peanis.Form.bot)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.var 6) Peanis.Term.zero) (Peanis.Form.eq (Peanis.Term.var 0) Peanis.Term.zero)) (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.succ Peanis.Term.zero) (Peanis.Term.var 0)) (Peanis.Term.var 7)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.succ (Peanis.Term.var 1)) (Peanis.Term.var 0)) (Peanis.Term.var 8)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.mul (Peanis.Term.var 7) (Peanis.Term.var 1)) (Peanis.Term.var 0)) (Peanis.Term.var 6)) Peanis.Form.bot)) Peanis.Form.bot) Peanis.Form.bot)) Peanis.Form.bot)) Peanis.Form.bot)) Peanis.Form.bot) (Peanis.Form.imp (Peanis.Form.allN (Peanis.Form.imp (Peanis.Form.eq (Peanis.Term.add (Peanis.Term.var 1) (Peanis.Term.var 0)) (Peanis.Term.succ (Peanis.Term.add (Peanis.Term.var 3) (Peanis.Term.var 2)))) Peanis.Form.bot)) Peanis.Form.bot)))))))))))))

def main (args : List String) : IO UInt32 := do
  let [path] := args | return 2
  let txt ← IO.FS.readFile path
  let result := do
    let parsed ← (parseStream txt).toOption
    let r ← selectRoots parsed.nodes parsed.targetId parsed.certId
    if r.target == authorizedTarget && accept .pa r.target r.certificate then some () else none
  IO.println (if result.isSome then "ACCEPT" else "REJECT")
  return 0
