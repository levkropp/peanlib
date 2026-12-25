import AuthorizedTarget
import Lean
open Lean Peanis
namespace DirectPA

def c (n : Name) (us : List Lean.Level := []) : Expr := .const n us
def a (n : Name) (xs : Array Expr) (us : List Lean.Level := []) : Expr :=
  mkAppN (c n us) xs
def nat (n : Nat) : Expr := .lit (.natVal n)

def qTerm : Peanis.Term → Expr
  | .var n => a ``Peanis.Term.var #[nat n]
  | .zero => c ``Peanis.Term.zero
  | .succ x => a ``Peanis.Term.succ #[qTerm x]
  | .add x y => a ``Peanis.Term.add #[qTerm x,qTerm y]
  | .mul x y => a ``Peanis.Term.mul #[qTerm x,qTerm y]
def qForm : Form → Expr
  | .bot => c ``Form.bot
  | .eq x y => a ``Form.eq #[qTerm x,qTerm y]
  | .mem x i => a ``Form.mem #[qTerm x,nat i]
  | .imp p q => a ``Form.imp #[qForm p,qForm q]
  | .allN p => a ``Form.allN #[qForm p]
  | .allS p => a ``Form.allS #[qForm p]
def qLaw : Law → Expr
  | .refl t => a ``Law.refl #[qTerm t]
  | .injective x y => a ``Law.injective #[qTerm x,qTerm y]
  | .nonzero t => a ``Law.nonzero #[qTerm t]
  | .addZero t => a ``Law.addZero #[qTerm t]
  | .addSucc x y => a ``Law.addSucc #[qTerm x,qTerm y]
  | .mulZero t => a ``Law.mulZero #[qTerm t]
  | .mulSucc x y => a ``Law.mulSucc #[qTerm x,qTerm y]
def qNil : Expr := a ``List.nil #[c ``Form] [.zero]
def qCons (x xs : Expr) : Expr := a ``List.cons #[c ``Form,x,xs] [.zero]
def qCtx : List Form → Expr
  | [] => qNil
  | p::ps => qCons (qForm p) (qCtx ps)
def pa : Expr := c ``Theory.pa
def reflTrue : Expr := a ``Eq.refl #[c ``Bool,c ``Bool.true] [.succ .zero]

def deriveType (g p : Expr) : Expr := a ``Derives #[pa,g,p]

def member (p : Form) (pe : Expr) : List Form → Option Expr
  | [] => none
  | q::qs =>
    if p == q then
      some (a ``List.Mem.head #[c ``Form,pe,qCtx qs] [.zero])
    else do
      let e ← member p pe qs
      return a ``List.Mem.tail #[c ``Form,pe,qForm q,qCtx qs,e] [.zero]

/-- Untrusted proof-term emitter. The expression is checked by the official
Lean kernel below; no correctness assumption on compiled emitter is required
to trust the resulting stock theorem. No proof terms supplied by candidate. -/
def emit (g : List Form) (ge : Expr) (p : Form) (pe : Expr) :
    Proof → Option Expr
  | .hole => none
  | .hyp => do
    let h ← member p pe g
    return a ``Derives.hyp #[pa,ge,pe,h]
  | .law l =>
    if p == l.claim then some (a ``Derives.law #[pa,ge,qLaw l]) else none
  | .intro d => do
    let .imp q r := p | none
    if !(Theory.pa.permits q) then none else do
      let qe := qForm q
      let re := qForm r
      let h ← emit (q::g) (qCons qe ge) r re d
      return a ``Derives.intro #[pa,qe,ge,re,reflTrue,h]
  | .app q f x => do
    if !(Theory.pa.permits q) then none else do
      let qe := qForm q
      let hf ← emit g ge (.imp q p) (a ``Form.imp #[qe,pe]) f
      let hx ← emit g ge q qe x
      return a ``Derives.app #[pa,qe,ge,pe,reflTrue,hf,hx]
  | .dne d => do
    let q := p.neg.neg
    let h ← emit g ge q (qForm q) d
    return a ``Derives.dne #[pa,ge,pe,h]
  | .genN d => do
    let .allN q := p | none
    let qg := g.map Form.upN
    let qe := qForm q
    let h ← emit qg (qCtx qg) q qe d
    return a ``Derives.genN #[pa,qe,ge,h]
  | .genS _ => none
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then none else do
      let qe := qForm q
      let h ← emit g ge (.allN q) (a ``Form.allN #[qe]) d
      return a ``Derives.specN #[pa,qe,ge,qTerm t,reflTrue,h]
  | .specS .. => none
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then none else do
      let eq := Form.eq x y
      let src := q.atN x
      let h₁ ← emit g ge eq (a ``Form.eq #[qTerm x,qTerm y]) e
      let h₂ ← emit g ge src (qForm src) d
      return a ``Derives.subst #[pa,ge,qTerm x,qTerm y,qForm q,reflTrue,h₁,h₂]
  | .ind q =>
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      some (a ``Derives.ind #[pa,ge,qForm q,reflTrue,reflTrue])
    else none
  | .comp _ => none
end DirectPA