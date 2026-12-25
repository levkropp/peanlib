namespace CoreTyping

/-- Independent, intentionally nondependent fragment of Lean's term syntax.
Pi body cannot mention the bound argument. Natural universe numerals only. -/
inductive Expr where
  | sort (u : Nat)
  | fvar (x : Nat)
  | const (c : Nat)
  | pi (domain codomain : Expr)
  | lam (x : Nat) (domain body : Expr)
  | app (f a : Expr)
  deriving DecidableEq, Repr

abbrev Signature := List (Nat × Expr)
abbrev Context := List (Nat × Expr)
def lookup (i : Nat) : List (Nat × Expr) → Option Expr
  | [] => none
  | (j,t)::rest => if i=j then some t else lookup i rest

/-- Impredicative Prop, ordinary max elsewhere. -/
def piLevel (u v : Nat) : Nat := if v=0 then 0 else max u v

/-- Named bound variables have session-unique slot identities. -/
def mentions (x : Nat) : Expr → Bool
  | .sort _ | .const _ => false
  | .fvar y => x == y
  | .pi a b | .app a b => mentions x a || mentions x b
  | .lam y a b => mentions x a || (x != y && mentions x b)

/-- Declarative typing, independent of the implementation. In this no-reduction
fragment conversion is literal equality of the represented normal terms.
The signature supplies types; legitimacy of declarations is separate. -/
inductive Typing (S : Signature) : Context → Expr → Expr → Prop
  | sort : Typing S G (.sort u) (.sort (u+1))
  | fvar : lookup x G = some t → Typing S G (.fvar x) t
  | const : lookup c S = some t → Typing S G (.const c) t
  | pi : Typing S G a (.sort u) → Typing S G b (.sort v) →
      Typing S G (.pi a b) (.sort (piLevel u v))
  | lam : lookup x G = none → Typing S G a (.sort u) →
      Typing S ((x,a)::G) body b → mentions x b = false →
      Typing S G (.lam x a body) (.pi a b)
  | app : Typing S G f (.pi a b) → Typing S G x a →
      Typing S G (.app f x) b

/-- A context/signature may only name earlier, well-typed types and fresh identifiers.
A signature is a typing signature, not evidence of axiom-freedom or inhabitance. -/
inductive WFSignature : Signature → Prop
  | nil : WFSignature []
  | cons : WFSignature S → lookup c S = none → Typing S [] t (.sort u) →
      WFSignature ((c,t)::S)

inductive WFContext (S : Signature) : Context → Prop
  | nil : WFContext S []
  | cons : WFContext S G → lookup x G = none → Typing S G t (.sort u) →
      WFContext S ((x,t)::G)

/-- Left-associated application spine. -/
def apps : Expr → List Expr → Expr
  | h, [] => h
  | h, a::rest => apps (.app h a) rest
abbrev V := Nat

/-- Values and operations of the Rust checker, restricted to represented
first-order normal terms. State/memory effects are abstracted into these results;
every success premise below must eventually be proved for actual state. -/
structure API where
  rep : V → Expr
  checkV : V → Option V
  ensurePi : V → Option V
  dom : V → Option V
  inst : V → V → Option V
  eagerArg : V → Bool
  eagerMode : Bool
  defEq : Bool → V → V → Option Bool

end CoreTyping