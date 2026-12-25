from pathlib import Path
rows=[]
aud=[]
def rule(group,name,rec,ctor,universes,prefix,fields,lhs,rhs):
 binders=prefix+" "+fields if fields else prefix
 rows.append(f"theorem {name}.{universes} :\n  (fun {binders} => {lhs}) =\n  (fun {binders} => {rhs}) := rfl")
 aud.append((rec,ctor,name))
tp="(m : Term → Sort u) (v : (i : Nat) → m (.var i)) (z : m .zero) (s : (x : Term) → m x → m (.succ x)) (a : (x y : Term) → m x → m y → m (.add x y)) (b : (x y : Term) → m x → m y → m (.mul x y))"
tr="@Term.rec m v z s a b"
term=[
 ("termVar","var","(i : Nat)","(.var i)","v i"),
 ("termZero","zero","","Term.zero","z"),
 ("termSucc","succ","(x : Term)","(.succ x)",f"s x ({tr} x)"),
 ("termAdd","add","(x y : Term)","(.add x y)",f"a x y ({tr} x) ({tr} y)"),
 ("termMul","mul","(x y : Term)","(.mul x y)",f"b x y ({tr} x) ({tr} y)")]
for name,ctor,fields,maj,rhs in term:rule("Term",name,"Peanis.Term.rec",f"Peanis.Term.{ctor}","{u}",tp,fields,f"{tr} {maj}",rhs)
fp="(m : Form → Sort u) (bot : m .bot) (eq : (a b : Term) → m (.eq a b)) (mem : (a : Term) → (i : Nat) → m (.mem a i)) (imp : (a b : Form) → m a → m b → m (.imp a b)) (allN : (p : Form) → m p → m (.allN p)) (allS : (p : Form) → m p → m (.allS p))"
fr="@Form.rec m bot eq mem imp allN allS"
form=[
 ("formBot","bot","","Form.bot","bot"),
 ("formEq","eq","(a b : Term)","(.eq a b)","eq a b"),
 ("formMem","mem","(a : Term) (i : Nat)","(.mem a i)","mem a i"),
 ("formImp","imp","(a b : Form)","(.imp a b)",f"imp a b ({fr} a) ({fr} b)"),
 ("formAllN","allN","(p : Form)","(.allN p)",f"allN p ({fr} p)"),
 ("formAllS","allS","(p : Form)","(.allS p)",f"allS p ({fr} p)")]
for name,ctor,fields,maj,rhs in form:rule("Form",name,"Peanis.Form.rec",f"Peanis.Form.{ctor}","{u}",fp,fields,f"{fr} {maj}",rhs)
lp="(α : Type u) (m : List α → Sort v) (z : m []) (c : (x : α) → (xs : List α) → m xs → m (x::xs))"
lr="@List.rec α m z c"
rule("List","listNil","List.rec","List.nil","{v,u}",lp,"",f"{lr} []","z")
rule("List","listCons","List.rec","List.cons","{v,u}",lp,"(x : α) (xs : List α)",f"{lr} (x::xs)",f"c x xs ({lr} xs)")
np="(m : Nat → Sort u) (z : m Nat.zero) (s : (n : Nat) → m n → m n.succ)"
nr="@Nat.rec m z s"
rule("Nat","natZero","Nat.rec","Nat.zero","{u}",np,"",f"{nr} Nat.zero","z")
rule("Nat","natSucc","Nat.rec","Nat.succ","{u}",np,"(n : Nat)",f"{nr} n.succ",f"s n ({nr} n)")
header="import Replay\nopen Peanis\nnamespace ActualRules\n"
tail="\n"+"\n".join("#print axioms "+n for _,_,n in aud)+"\nend ActualRules\n"
Path("RecursorRules.lean").write_text(header+"\n\n".join(rows)+tail,encoding="utf-8")
entries=",".join(f"(``{r},``{c},``ActualRules.{n})" for r,c,n in aud)
audit="""import RecursorRules
open Lean
set_option maxHeartbeats 0
set_option maxRecDepth 100000
run_cmd do
  let env ← getEnv
  for (r,c,n) in [ENTRIES] do
    let some (.recInfo rec) := env.find? r | throwError "recursor missing"
    let some rule := rec.rules.find? (·.ctor == c) | throwError "rule missing"
    let some ci := env.find? n | throwError "closed rfl rule missing"
    if rec.k || rec.isUnsafe then throwError "not ordinary safe recursor"
    unless rec.toConstantVal.levelParams.length == ci.levelParams.length do throwError "parameter mismatch"
    let #[ty,lhs,rhs] := ci.type.getAppArgs | throwError "expected Eq rule"
    let body := rule.rhs.instantiateLevelParams rec.toConstantVal.levelParams (ci.levelParams.map Level.param)
    let .ok inf := Kernel.check env {} body | throwError "raw RHS rejected"
    let .ok true := Kernel.isDefEq env {} inf ty | throwError "raw RHS type mismatch {r}/{c}"
    let .ok true := Kernel.isDefEq env {} body rhs | throwError "raw RHS equality failed {r}/{c}"
    unless (← collectAxioms n).isEmpty do throwError "rule has axioms"
    logInfo m!"{r}/{c}: params={rec.numParams}, motives={rec.numMotives}, minors={rec.numMinors}, indices={rec.numIndices}, fields={rule.nfields}; exact raw RHS and type matched stock rfl rule"
"""
Path("ActualRuleRhs.lean").write_text(audit.replace("ENTRIES",entries),encoding="utf-8")