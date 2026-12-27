import {readFileSync,writeFileSync} from 'node:fs';
import {bridge} from '../peanlib-release-cloud/survey/bridges.mjs';
import {targets,mappings} from '../peanlib-release-cloud/survey/targets.mjs';
const name='Nat.choose_eq_descFactorial_div_factorial', all=targets(),id=mappings(all).get(name), row=bridge(all.get(name),id);
writeFileSync('FastChoosePort.lean','import PeanlibShared\n'+row.cert+'\n'+row.code);
const src=readFileSync('../peanlib-release-cloud/replays/'+id+'.lean','utf8').replaceAll('\r\n','\n');
const negative=src.match(/^theorem exportedNegative :\n    (.+) :=$/m)[1];
const ns='Peanlib.Checked.'+id;
writeFileSync('FastChooseSemantic.lean',`import Mathlib.Data.Nat.Choose.Basic
import FastChoosePort
import Lean.Util.CollectAxioms
namespace Peanlib.FastChooseSemantic
open Peanlib.Compare
abbrev Raw : Prop := Nat.choose = Nat.fast_choose
abbrev Coded : Prop := ${negative}
theorem codedTarget : Coded := ${ns}.exportedNegative
theorem rawToCoded : Raw → Coded := by
  intro h
  apply ${ns}.equivalent.mpr
  intro n k
  exact congrArg (fun f : Nat→Nat→Nat => f n k) h
theorem codedToRaw : Coded → Raw := by
  intro h
  have point := ${ns}.equivalent.mp h
  exact funext (fun n=>funext (fun k=>point n k))
theorem closedSemanticEquivalence : Raw ↔ Coded := ⟨rawToCoded,codedToRaw⟩
end Peanlib.FastChooseSemantic
#print axioms Peanlib.FastChooseSemantic.codedTarget
#print axioms Peanlib.FastChooseSemantic.rawToCoded
#print axioms Peanlib.FastChooseSemantic.codedToRaw
#print axioms Peanlib.FastChooseSemantic.closedSemanticEquivalence
`);
const template=readFileSync('../peanlib-release-cloud/survey/finite-data/multinomial-multiset-closed-cons-semantic/FreshSemantic.lean','utf8');
const audit=template.replace('import MultinomialSemantic','import FastChooseSemantic').replaceAll('Multiset.multinomial_cons','Nat.choose_eq_fast_choose').replaceAll('Peanlib.ScopeListSum','Peanlib.FastChooseSemantic').replaceAll('RawMultiCons','Raw').replaceAll('ClosedMultiCons','Coded').replace('if sourceOccurs env src eq.value.getUsedConstants.toList','if sourceOccurs env src (eq.type.getUsedConstants.toList ++ eq.value.getUsedConstants.toList)').replace('  unless codedDeps.isEmpty','  unless sourceOccurs env `'+ns+'.exportedNegative (eq.type.getUsedConstants.toList ++ eq.value.getUsedConstants.toList) do throwError "actual PA formula not reached through equivalence"\n  unless codedDeps.isEmpty');
writeFileSync('FreshFastChoose.lean',audit);
