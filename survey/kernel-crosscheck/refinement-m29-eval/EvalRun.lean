import EvalBinding
open Lean4Lean CompactDependent NativeEval EvalMachine EvalBinding RawTermInvariant
namespace EvalRun

def expected (e:Event) : CacheEntry := ⟨key e,valueId e⟩

structure Tail (o:Obs) (es:List Event) where
  witnesses : List (Checked o)
  entries : witnesses.map Checked.entry=es.map expected

/-- End-to-end source-bound event checker. It independently checks the exact
key/value identity of every produced witness before publishing it, and carries
checked output order as a proof. This is a fail-closed semantic trace verifier,
not the claim that every successful native execution passes this mode. -/
def runBound (o:Obs) (p:Array (Checked o)) : (es:List Event)→Option (Tail o es)
  | []=>some ⟨[],rfl⟩
  | e::es=>do
    let q←EvalMachine.event o p e
    if h:q.entry=expected e then
      let t←runBound o (p.push q) es
      return ⟨q::t.witnesses,by simp [h,t.entries]⟩
    else none

theorem tail_exact (o:Obs) (es:List Event) (t:Tail o es) (i:Nat) (e:Event)
    (he:es[i]?=some e) : ∃ q,t.witnesses[i]?=some q ∧ q.entry=expected e := by
  have h:=congrArg (fun xs:List CacheEntry=>xs[i]?) t.entries
  simp only [List.getElem?_map,he,Option.map_some] at h
  cases hq:t.witnesses[i]? with
  | none=>simp [hq] at h
  | some q=>
    simp [hq] at h
    exact ⟨q,rfl,h⟩

theorem tail_length (o:Obs) (es:List Event) (t:Tail o es) :
    t.witnesses.length=es.length := by
  simpa using congrArg List.length t.entries

/-- For any admitted actual event in a checked source-bound stream, the witness
is aligned to the exact raw event, source expression, native value and sub ID.
The actual closed evaluator result denotes the exact substituted independent
metatheory syntax. No type correctness is assumed or concluded by evaluation. -/
theorem source_target_semantics (maps:Ids) (s:State) (o:Obs) (es:List Event) (rs:Array RawEvent)
    (t:Tail o es) (hall:checkAll maps s es.toArray rs=true)
    (i:Nat) (e:Event) (r:RawEvent) (he:es[i]?=some e) (hr:rs[i]?=some r)
    (hterm:o.terms (key e).expr=some term)
    (hsub:o.levels (key e).sub=some ls)
    (hval:o.values (valueId e)=some val) :
    ∃ q,t.witnesses[i]?=some q ∧ q.entry=expected e ∧
      maps.events[i]?=some r.id ∧ maps.terms[(key e).expr]?=some r.expr ∧
      maps.subs[(key e).sub]?=some r.sub ∧ maps.values[valueId e]?=some r.value ∧
      (key e).env=r.env ∧ isCache e=r.cache ∧
      (refs e).mapM (fun j=>maps.events[j]?)=some r.priors ∧ (∀ j∈refs e,j<i) ∧
      erase val=(erase (toR term)).instL ls := by
  obtain ⟨q,hq,hent⟩:=tail_exact o es t i e he
  have hi:i<es.toArray.size := by simpa using (List.getElem?_eq_some_iff.mp he).choose
  have hb:=checkAll_exact maps s es.toArray rs hall i hi (by simpa using he) hr
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩:=idMatch_exact maps i e r hb.1
  have ht:o.terms q.entry.key.expr=some term := by rw [hent]; exact hterm
  have hs:o.levels q.entry.key.sub=some ls := by rw [hent]; exact hsub
  have hv:o.values q.entry.val=some val := by rw [hent]; exact hval
  exact ⟨q,hq,hent,h1,h2,h3,h4,h5,h6,h7,h8,checked_sound o q ht hs hv⟩

/-- Typed conversion evidence comes from the independent declarative checker.
It may be transported across any two admitted closed evaluations with exact
native/readback source alignment, without an external uniqueness theorem. -/
theorem accepted_pair (o:Obs) (es:List Event) (t:Tail o es) (env:VEnv) (U:Nat) (G:List VExpr)
    (i j:Nat) (e f:Event) (he:es[i]?=some e) (hf:es[j]?=some f)
    (ht:o.terms (key e).expr=some a) (hs:o.levels (key e).sub=some ls)
    (hv:o.values (valueId e)=some v)
    (hu:o.terms (key f).expr=some b) (hm:o.levels (key f).sub=some ms)
    (hw:o.values (valueId f)=some w)
    (hc:env.IsDefEq U G (erase v) (erase w) ty) :
    env.IsDefEq U G ((erase (toR a)).instL ls) ((erase (toR b)).instL ms) ty := by
  obtain ⟨p,hp,pe⟩:=tail_exact o es t i e he
  obtain ⟨q,hq,qf⟩:=tail_exact o es t j f hf
  exact conversion_transport o p q env U G
    (by rw [pe]; exact ht) (by rw [pe]; exact hs) (by rw [pe]; exact hv)
    (by rw [qf]; exact hu) (by rw [qf]; exact hm) (by rw [qf]; exact hw) hc

#print axioms runBound
#print axioms tail_exact
#print axioms tail_length
#print axioms source_target_semantics
#print axioms accepted_pair
end EvalRun