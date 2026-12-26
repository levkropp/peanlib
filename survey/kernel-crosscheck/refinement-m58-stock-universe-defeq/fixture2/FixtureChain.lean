namespace TinyChain

theorem first (P : Prop) (h : P) : P := h

theorem second (P : Prop) (h : P) : P := first P h

#print axioms first
#print axioms second

end TinyChain
