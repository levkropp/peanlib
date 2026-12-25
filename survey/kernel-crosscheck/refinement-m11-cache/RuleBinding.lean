import ArenaMemo
import Iota
namespace TypedRuleBinding
open Lean4Lean RestrictedDependent CompactDependent TypedConversion TypedIota

/-- Structured IDs from the fixed immutable RuleSource, not candidate names.
The external source/session identity is bound by the decoder; this model
checks exact readback and shape for each authorized ticket. -/
structure Ticket where
  source : Nat
  decl : Nat
  uvars : Nat
  typeId : Nat
  proofId : Nat
  lhsId : Nat
  rhsId : Nat
  deriving DecidableEq

/-- Raw level parameters are named. Their positional RExpr translation is
  scoped by exact source and declaration; the same wire ExprId can require
  a different projection in a different universe-parameter context. -/
structure RuleArena where
  expr : Nat → Nat → Nat → Option RExpr

structure RuleRead (A : RuleArena) (t : Ticket) where
  rule : Rule
  levels : List VLevel
  head : Name
  witness : RExpr
  uvarsBound : rule.uvars = t.uvars
  typeBound : A.expr t.source t.decl t.typeId = some (.app (.app (.app (.const ``Eq levels) rule.type) rule.lhs) rule.rhs)
  lhsBound : A.expr t.source t.decl t.lhsId = some rule.lhs
  rhsBound : A.expr t.source t.decl t.rhsId = some rule.rhs
  proofBound : A.expr t.source t.decl t.proofId = some (.app (.app (.const head levels) rule.type) witness)
  headAllowed : head = ``rfl ∨ head = ``Eq.refl
  witnessAllowed : witness = rule.lhs ∨ witness = rule.rhs

/-- Build the reusable equation from actual immutable typed row IDs only,
after binding both sides and proof head, exact universe/type and witness. -/
def read (A : RuleArena) (t : Ticket) : Option (RuleRead A t) :=
  match hty : A.expr t.source t.decl t.typeId with
  | some (.app (.app (.app (.const n ls) ty) lhs) rhs) =>
    if hn : n = ``Eq then
      if hl : A.expr t.source t.decl t.lhsId = some lhs then
        if hr : A.expr t.source t.decl t.rhsId = some rhs then
          match hp : A.expr t.source t.decl t.proofId with
          | some (.app (.app (.const n' ls') ty') w) =>
            if hh : n' = ``rfl ∨ n' = ``Eq.refl then
              if hs : ls' = ls then
                if ht : ty' = ty then
                  if hw : w = lhs ∨ w = rhs then
                    some ⟨⟨t.uvars,ty,lhs,rhs⟩,ls,n',w,rfl,by simpa [hn] using hty,
                          hl,hr,by simpa [hs,ht] using hp,hh,hw⟩
                  else none
                else none
              else none
            else none
          | _ => none
        else none
      else none
    else none
  | _ => none

/-- The authority set is fixed by the authenticated baseline session.
One malformed row rejects the entire rule set, not just that rule. -/
def fixedRules (A : RuleArena) (authority : List Ticket) : Option (List Rule) :=
  authority.mapM fun t => (read A t).map RuleRead.rule

theorem read_rule_identity {A : RuleArena} {t : Ticket} {r : RuleRead A t}
    (_ : read A t = some r) :
    A.expr t.source t.decl t.lhsId = some r.rule.lhs ∧ A.expr t.source t.decl t.rhsId = some r.rule.rhs ∧
    r.rule.uvars = t.uvars :=
  ⟨r.lhsBound,r.rhsBound,r.uvarsBound⟩

#print axioms read
#print axioms fixedRules
#print axioms read_rule_identity
end TypedRuleBinding