import AuthorizedStatement
open Lean Peanis
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option Elab.async false
def decodeName (s : String) : Name := (s.splitOn ".").foldl Name.str .anonymous
def decodeRows (txt : String) : Except String (Expr × Expr) := do
  let mut rows : Array Expr := #[]
  let mut ty : Option Expr := none
  let mut proof : Option Expr := none
  for raw in txt.splitOn "\n" do
    let line := raw.trimAscii.toString
    if line.isEmpty then continue
    match line.splitOn " " with
    | ["C",n,u] =>
      let ls ← match u with
        | "none" => pure []
        | "0" => pure [.zero]
        | "1" => pure [.succ .zero]
        | _ => throw "invalid universe"
      rows := rows.push (.const (decodeName n) ls)
    | ["N",n] =>
      let .some k := n.toNat? | throw "bad natural"
      rows := rows.push (.lit (.natVal k))
    | ["A",f,a] =>
      let .some fi := f.toNat? | throw "bad fn"
      let .some ai := a.toNat? | throw "bad arg"
      let .some fv := rows[fi]? | throw "bad fn index"
      let .some av := rows[ai]? | throw "bad arg index"
      rows := rows.push (.app fv av)
    | ["T",i] =>
      let .some n := i.toNat? | throw "bad target"
      let .some t := rows[n]? | throw "bad target index"
      if ty.isSome then throw "duplicate target"
      ty:=some t
    | ["P",i] =>
      let .some n := i.toNat? | throw "bad proof"
      let .some p := rows[n]? | throw "bad proof index"
      if proof.isSome then throw "duplicate proof"
      proof:=some p
    | _ => throw "bad row"
  let .some tyFinal := ty | throw "missing type"
  let .some proofFinal := proof | throw "missing proof"
  return (tyFinal,proofFinal)
run_cmd do
  let s ← IO.FS.readFile "WireProofRows.txt"
  let (ty,proof) ← match decodeRows s with
    | .ok p => pure p
    | .error e => throwError e
  let t ← IO.monoMsNow
  Lean.Elab.Command.liftCoreM <| addDecl (.thmDecl {name := `PAFresh.directProofFresh,levelParams:=[],type:=ty,value:=proof})
  let t1 ← IO.monoMsNow
  IO.println s!"independent stock kernel checked exact serialized fresh declaration in {t1 - t}ms"
namespace PAFresh
theorem exactAuthorized : AuthorizedPAFresh.statement := directProofFresh
theorem sourceExact : Derives .pa [] AuthorizedCarryTarget.authorizedFormula := directProofFresh
def target : Form := AuthorizedCarryTarget.authorizedFormula
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  ⟨rfl,rfl,sourceExact⟩
theorem paSound (ρ : Env) : Holds ρ target := sound sourceExact ρ (fun _ mem => nomatch mem)
theorem exportedNegative (ρ : Env) : (negative target).denote ρ :=
  (negative_iff target ρ).mp (paSound ρ)
theorem exported (em : ∀ P : Prop, P ∨ ¬P) : (translate target).denote emptyEnv :=
  (translation_iff em target emptyEnv).mp (paSound emptyEnv)
#print axioms directProofFresh
#print axioms exactAuthorized
#print axioms sourceExact
#print axioms paProof
#print axioms paSound
#print axioms exportedNegative
#print axioms exported
end PAFresh



