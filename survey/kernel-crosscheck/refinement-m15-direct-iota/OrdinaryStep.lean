import CoreEval
namespace SleanIota
open Lean4Lean RestrictedDependent CompactDependent TypedConversion TypedIota

/-- An independently fixed recursor metadata row paired with the exact
stock-validated generic equation. The loader/source projection, not the
candidate, must supply this relation. -/
structure AuthRow (rules : List TypedIota.Rule) where
  raw : SleanIota.Rule
  eqn : TypedIota.Rule
  authorized : eqn ∈ rules

/-- End-to-end proof-producing ordinary iota step in the abstract model:
perform the source-extracted index/field assembly with exact raw metadata,
then use only the selected authenticated equation, with exact raw RHS
readback and typed candidate test. -/
def sourceIota (C : CheckEnv) (rs : List TypedIota.Rule) (u : Nat) (g : List RExpr)
    (rec : RecMeta) (table : List (AuthRow rs))
    (args : List RExpr) (major : MajorView RExpr) (ls : List VLevel) (natEnabled : Bool)
    (candidate sourceResult t : RExpr) :
    Option (PLift (EqR C rs u g candidate sourceResult t)) := do
  let chosen ← reduceArgs rec (table.map AuthRow.raw) args major ls.length natEnabled
  let row ← table[chosen.ruleIndex]?
  if row.raw.rhsId != chosen.rhsId then none else
    actualIota C rs u g row.eqn row.authorized ls chosen.arguments candidate sourceResult t

theorem sourceIota_sound {C : CheckEnv} {rs : List TypedIota.Rule} {u g rec table args major ls natEnabled candidate sourceResult t p}
    (_ : sourceIota C rs u g rec table args major ls natEnabled candidate sourceResult t = some p) :
    EqR C rs u g candidate sourceResult t := p.down

/-- Typed congruence for source major-premise normalization. This is the
separate contract when actual major_for_its_rule (or a future K/eta proof)
changes the original major before ordinary iota matching. Apply every
surplus argument with the same dependent application proof. -/
def majorCong (C : CheckEnv) (rs : List TypedIota.Rule) (u : Nat) (g : List RExpr)
    (f major before : RExpr) (A B : RExpr)
    (hf : Typing C u g f (.pi A B)) (hm : EqR C rs u g major before A)
    (extra : List RExpr) :
    Option (RawApps C rs u g (.app f major) (.app f before) extra) := do
  have hp : EqR C rs u g (.app f major) (.app f before) (inst major B 0) := by
    simp only [EqR,erase,erase_inst]
    exact .appDF (hf.mono (includeRules C rs)) hm
  let q : AppliedRule C rs u g := ⟨.app f major,.app f before,inst major B 0,hp⟩
  rawApps C rs u g q extra

theorem composeMajorIota {C : CheckEnv} {rs : List TypedIota.Rule} {u g original normalized result t}
    (before : EqR C rs u g original normalized t)
    (after : EqR C rs u g normalized result t) :
    EqR C rs u g original result t := .trans before after

#print axioms sourceIota
#print axioms sourceIota_sound
#print axioms majorCong
#print axioms composeMajorIota
end SleanIota