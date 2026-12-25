from pathlib import Path
p=Path("ActualGate.lean")
s=p.read_text("utf-8-sig").replace("\\ndef trace","\ndef trace")
s=s.replace("by_cases hn : n = a.target <;> simp [step,hn,Good,hl,hv,ho]","by_cases hn : n = a.target <;> simpa [step,hn,Good] using And.intro hl (And.intro hv ho)")
s=s.replace("simp [step,ht,Good,hl,hv,ho]","simpa [step,ht,Good] using And.intro hl (And.intro hv ho)")
s=s.replace("simp [step,ht,hs,hp,Good,hl,hv,ho]","simpa [step,ht,hs,hp,Good] using And.intro hl (And.intro hv ho)")
s=s.replace("simp [step,hp,Good,hl,hv,ho]","simpa [step,hp,Good] using And.intro hl (And.intro hv ho)")
s=s.replace("simp only [step,ht,hs,hp,if_false,if_true]","simp only [step,ht,hs,hp,if_false]")
s=s.replace("simp only [step,hp,if_true]","simp only [step,hp]")
old="  cases e <;> simp only [step] <;> split <;> try split <;> try split <;> simp_all"
new="""  cases e with
  | probe => exact h
  | native => simp [step,h]
  | semanticMissing n => by_cases ht : n = a.target <;> simp [step,ht,h]
  | load n =>
    by_cases ht : n = a.target <;> by_cases hs : n ∈ a.stock <;>
      by_cases hp : s.probe = some n ∧ a.generated n = true <;> simp [step,ht,hs,hp,h]
  | value n => by_cases hp : n ∈ s.loaded ∧ a.hasValue n = true <;> simp [step,hp,h]"""
assert s.count(old)==2
s=s.replace(old,new)
p.write_text(s,"utf-8")

