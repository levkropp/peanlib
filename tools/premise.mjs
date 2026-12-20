import assert from 'node:assert/strict'

// Mirror the two exact declaration shapes of the released Lean emitter.
// Kernel replay and #print axioms are checked independently of this parse.
export function exportPremise(src){
  const negative=[...src.matchAll(/^theorem exportedNegative :\n    (.+) :=\n  Peanis\.export_negative verified Peanis\.emptyEnv$/gm)]
  const ordinary=[...src.matchAll(/^theorem exported\b(.*?) :\n    (.+) :=\n  (.+)$/gm)]
  assert.equal(negative.length,1,'Missing or duplicated negative export')
  assert.equal(ordinary.length,1,'Missing or duplicated ordinary export')
  const [,param,statement,proof]=ordinary[0]
  if(statement===negative[0][1]){
    assert.equal(param,'')
    assert.equal(proof,'exportedNegative')
    return null
  }
  assert.equal(param,' (em : ∀ P : Prop, P ∨ ¬P)')
  assert.equal(proof,'Peanis.export_correct verified Peanis.emptyEnv em')
  return '∀ P : Prop, P ∨ ¬P'
}
