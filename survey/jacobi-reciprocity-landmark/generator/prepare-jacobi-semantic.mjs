// Run in the root of the integrated repo after canonical Jacobi formal packet.
// Recompile the normalized linked source bytes before any new evidence is stored.
import fs from 'node:fs'
import path from 'node:path'
import crypto from 'node:crypto'
import assert from 'node:assert/strict'
const base='survey/jacobi-reciprocity-landmark/evidence/'
const leaf=base+'components/terminal/'
const read=p=>fs.readFileSync(p,'utf8')
const sha=p=>crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const write=(p,s)=>fs.writeFileSync(p,s)
const index=JSON.parse(read(base+'component-index.json'))
for(const d of Object.values(index)){
 assert.equal(sha(d.replay_path),d.replay_sha256)
 if(d.replay_path===d.linked_path)continue
 const raw=read(d.replay_path),off=raw.indexOf('namespace Replay')
 const body=raw.slice(off).replace(/\bReplay\b/g,path.basename(d.linked_path,'.lean'))
 const expected='import Replay\n\n'+body
 const actual=read(d.linked_path)
 assert.ok(actual===expected||actual==='import Replay\n'+body,'unexpected link bytes '+d.linked_path)
 if(actual!==expected)write(d.linked_path,expected)
 d.linked_sha256=sha(d.linked_path)
}
write(base+'component-index.json',JSON.stringify(index,null,2)+'\n')
write(leaf+'FreshSemantic.lean',read(base+'JacobiFreshSemantic.lean'))
write(leaf+'RawTypeAudit.lean',`import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := \`jacobiSym.quadratic_reciprocity
  let some (.thmInfo raw) := env.find? source | throwError "missing source"
  IO.println s!"@{source} : {← Meta.ppExpr raw.type}"
  let mut deps : Array Name := #[]
  for n in raw.type.getUsedConstants do
    for a in ← collectAxioms n do unless deps.contains a do deps := deps.push a
  IO.println ((toJson (deps.map Name.toString)).compress)
`)
write(leaf+'README.md',`# Jacobi reciprocity in Peano arithmetic

This is a closed first-order PA certificate over arbitrary finite prime-factor
arrays, including noncoprime inputs. Each Legendre sign is a natural residue
0, 1 or 2 (encoding 0, +1, -1). Jacobi signs are explicit β-coded finite
products, compared mod 3. The proof first derives prime-to-list reciprocity,
then inducts over a second arbitrary prime-factor list, using exact PA
multiplicativity and sign parity. It formally discharges all antecedents
through the 14 stock-checked PA components in ../../component-index.json.

The computational target uses the actual clean prime-factor list, independently
constructed table witnesses, and two earlier checked native factor-property
receipts whose exact linked proof bodies are separately recorded. The fresh
audit checks the complete original Mathlib Jacobi statement, its whole
bidirectional equivalence, opaque-inclusive original source exclusion, and
actual PA provenance. Host dependencies of the semantic bridge remain
explicit. The original source theorem earns no indexed exact-port credit.
`)
console.log('Prepared original-source semantic gate; run actual stock RawTypeAudit and FreshSemantic, concatenate stdout validation.log')
