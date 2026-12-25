import Memo
import Std.Data.HashMap
namespace TypedArenaMemo
open Lean4Lean RestrictedDependent CompactDependent TypedConversion

/-- A semantic view of independently bound decoder/arena IDs. Runtime must
bind this exact immutable view to actual readback. It is not an assumption
that any unverified ID denotes an expression. -/
structure Arena where
  expr : Nat → Option RExpr
  ctx : Nat → Option (List RExpr)

structure Key where
  universeScope : Nat
  contextId : Nat
  expressionId : Nat
  deriving DecidableEq, BEq, Hashable

structure Entry (C : CheckEnv) (A : Arena) where
  key : Key
  context : List RExpr
  expression : RExpr
  contextBound : A.ctx key.contextId = some context
  expressionBound : A.expr key.expressionId = some expression
  type : RExpr
  checked : Typing C key.universeScope context expression type

abbrev Cache (C : CheckEnv) (A : Arena) := Std.HashMap Key (Entry C A)

/-- The bucket contents need not be trusted. Recheck exact key and use
immutable view uniqueness to recover the expected dependent proof type. -/
def checkEntry (C : CheckEnv) (A : Arena) (k : Key) (g : List RExpr) (e : RExpr)
    (hg : A.ctx k.contextId = some g) (he : A.expr k.expressionId = some e)
    (x : Entry C A) : Option (InferResult C k.universeScope g e) :=
  if h : x.key = k then
    have hc : x.context = g := Option.some.inj (x.contextBound.symm.trans (by rw [h]; exact hg))
    have ht : x.expression = e := Option.some.inj (x.expressionBound.symm.trans (by rw [h]; exact he))
    some ⟨x.type,by rw [← h,← hc,← ht]; exact x.checked⟩
  else none

theorem rejectWrongKey (C : CheckEnv) (A : Arena) (k : Key) (g : List RExpr) (e : RExpr)
    (hg : A.ctx k.contextId = some g) (he : A.expr k.expressionId = some e)
    (x : Entry C A) (h : x.key ≠ k) : checkEntry C A k g e hg he x = none := by
  simp [checkEntry,h]

def get (C : CheckEnv) (A : Arena) (k : Key) (g : List RExpr) (e : RExpr)
    (hg : A.ctx k.contextId = some g) (he : A.expr k.expressionId = some e)
    (s : Cache C A) : Option (InferResult C k.universeScope g e) := do
  let x ← s[k]?
  checkEntry C A k g e hg he x

def put (C : CheckEnv) (A : Arena) (k : Key) (g : List RExpr) (e : RExpr)
    (hg : A.ctx k.contextId = some g) (he : A.expr k.expressionId = some e)
    (p : InferResult C k.universeScope g e) (s : Cache C A) : Cache C A :=
  s.insert k ⟨k,g,e,hg,he,p.type,p.proof⟩

/-- A different arena or environment gives a different indexed cache.
Safe extension can migrate entries only with original ID meaning and
semantic environment inclusion proof; cached failures are never lifted. -/
def liftEntry (C C' : CheckEnv) (A A' : Arena)
    (h : semantics C ≤ semantics C')
    (he : ∀ i e, A.expr i = some e → A'.expr i = some e)
    (hc : ∀ i g, A.ctx i = some g → A'.ctx i = some g)
    (x : Entry C A) : Entry C' A' :=
  ⟨x.key,x.context,x.expression,hc _ _ x.contextBound,he _ _ x.expressionBound,
     x.type,x.checked.mono h⟩

#print axioms rejectWrongKey
#print axioms get
#print axioms put
#print axioms liftEntry
end TypedArenaMemo