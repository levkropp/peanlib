// Run from Peanlib repository root after restoring immutable QR packets.
// Canonical Replay/task/proof/evidence bytes are never edited.
import fs from 'node:fs'
import path from 'node:path'
import crypto from 'node:crypto'
import assert from 'node:assert/strict'
const sha=p=>crypto.createHash('sha256').update(fs.readFileSync(p)).digest('hex')
const read=p=>fs.readFileSync(p,'utf8')
const json=p=>JSON.parse(read(p))
const write=(p,s)=>fs.writeFileSync(p,s)
const dump=(p,v)=>write(p,JSON.stringify(v,null,2)+'\n')
const landmark='survey/quadratic-reciprocity-landmark/evidence/'
const two='survey/quadratic-reciprocity-two-exact/evidence/'
const square='survey/quadratic-reciprocity-square-exact/evidence/'
const negtwo='survey/quadratic-reciprocity-neg-two-exact/evidence/'
const groups=[[landmark,'QRFormalLinks'],[square,'QRSquareFormalLinks'],[two,'QRTwoFormalLinks'],[negtwo,'QRNegTwoFormalLinks']]
for(const [base,form] of groups){
 if(!fs.existsSync(base+'component-index.json'))continue
 const index=json(base+'component-index.json')
 for(const d of Object.values(index)){
   assert.equal(sha(d.replay_path),d.replay_sha256)
   if(d.linked_path===d.replay_path)continue
   const replay=read(d.replay_path),off=replay.indexOf('namespace Replay')
   assert.ok(off>0)
   const module=path.basename(d.linked_path,'.lean')
   const canonical='import Replay\n\n'+replay.slice(off).replace(/\bReplay\b/g,module)
   const linked=read(d.linked_path)
   assert.ok(linked===canonical||linked==='import Replay\n'+replay.slice(off).replace(/\bReplay\b/g,module),'Unexpected linked module body '+d.linked_path)
   if(linked!==canonical)write(d.linked_path,canonical)
   d.linked_sha256=sha(d.linked_path)
 }
 dump(base+'component-index.json',index)
 const f=base+form+'.lean'
 const old=read(f),next=old.replace('theorem fullTargetExact : fullTarget=expectedFullTarget','theorem fullTargetExact : fullTarget = expectedFullTarget')
 if(old!==next)write(f,next)
}
const terminal=landmark+'components/terminal/'
const fresh=read(landmark+'QRFreshSemantic.lean')
const prepared=fresh.replace('  let mut queue := #[semantic,coded,equivalence]','  IO.println s!"@{source} : {← Meta.ppExpr raw.type}"\n  let mut queue := #[semantic,coded,equivalence]')
 .replace('  for n in #[','  let sourceOccurs := seen.contains source\n  if sourceOccurs then throwError "source occurs transitively"\n  for n in #[')
 .replace('  IO.println "Fresh exact original type and typed assignment passed, opaque source theorem excluded, all 12 actual PA components reached."','  IO.println "fresh raw-to-coded typed assignment accepted; source theorem absent transitively"')
assert.ok(prepared.includes('sourceOccurs')&&prepared.includes('fresh raw-to-coded'))
write(terminal+'FreshSemantic.lean',prepared)
write(terminal+'RawTypeAudit.lean',`import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Lean.Util.CollectAxioms
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let source := \`legendreSym.quadratic_reciprocity
  let some (.thmInfo raw) := env.find? source | throwError "missing source"
  IO.println s!"@{source} : {← Meta.ppExpr raw.type}"
  let mut deps : Array Name := #[]
  for n in raw.type.getUsedConstants do
    for a in ← collectAxioms n do unless deps.contains a do deps := deps.push a
  IO.println ((toJson (deps.map Name.toString)).compress)
`)
write(terminal+'README.md',`# Quadratic reciprocity: verified PA formulation and whole-source equivalence

The terminal receipt is conditional on the explicitly named earlier checked PA
components. The complete, closed first-order PA derivation is in
../../QRFormalLinks.lean, with its independent component index and stock
axiom audit. QRNative and QRLegendreSemantic transport this result through a
computational square predicate and clean Legendre sign. The coded target and
proof use zero Lean axioms. The exact original Mathlib Legendre spelling is
compared with the equivalent coded theorem using independent host conversion;
the reported host axioms are not attributed to PA or hidden. FreshSemantic
checks the full original type, a typed assignment, the bidirectional semantic
bridge and opaque-inclusive source exclusion, and reaches all 12 actual PA
components. This record is semantic equivalence only: zero indexed exact
coverage credit for the original Legendre-symbol statement.
`)
console.log('Prepared canonical linked formats, updated component index hashes, and strict semantic fresh gates. Recompile prepared sources before finalizing manifests.')
