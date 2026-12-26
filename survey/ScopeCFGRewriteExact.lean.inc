namespace Peanlib.CFGRewrite
universe u v
theorem appendAssoc {α:Type u} (a b c:List α) : (a++b)++c=a++(b++c) := by
  induction a with | nil=>rfl | cons x a ih=>exact congrArg (List.cons x) ih

theorem layoutOfRewrite {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} (h:r.Rewrites l s) : ∃ p q:Nat,Layout r l s p q := by
  induction h with
  | head s=>exact ⟨0,s.length,layoutOfParts r [] s⟩
  | @cons x l s h ih=>
    obtain ⟨p,q,hl,hs,hpre,hmid,hout,hpost⟩:=ih
    refine ⟨p+1,q,?_,?_,?_,hmid,?_,?_⟩
    · change l.length+1=(p+1)+1+q
      rw [hl]
      exact (Nat.succ_add (p+1) q).symm
    · change s.length+1=(p+1)+r.output.length+q
      rw [hs,Nat.succ_add,Nat.succ_add]
    · intro i hi
      cases i with
      | zero=>rfl
      | succ i=>exact hpre i (Nat.lt_of_succ_lt_succ hi)
    · intro j hj
      rw [Nat.succ_add]
      exact hout j hj
    · intro j hj
      rw [Nat.succ_add,Nat.succ_add,Nat.succ_add,Nat.succ_add]
      have hh:=hpost j hj
      rw [Nat.succ_add] at hh
      exact hh

theorem existsPartsPA (c:Cert) {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} (h:r.Rewrites l s) :
    ∃ p q:List (Symbol T N),l=p++[Symbol.nonterminal r.input]++q ∧ s=p++r.output++q := by
  obtain ⟨p,q,hl⟩:=layoutOfRewrite h
  obtain ⟨a,b,ha,hb⟩:=partsOfLayout c hl
  exact ⟨a,b,ha.trans (appendAssoc a [Symbol.nonterminal r.input] b).symm,hb.trans (appendAssoc a r.output b).symm⟩

theorem fromParts {T:Type u} {N:Type v} (r:ContextFreeRule T N)
    (a b:List (Symbol T N)) : r.Rewrites (a++[Symbol.nonterminal r.input]++b) (a++r.output++b) := by
  induction a with
  | nil=>exact ContextFreeRule.Rewrites.head b
  | cons x a ih=>exact ContextFreeRule.Rewrites.cons x ih

theorem rewritesIffPA (c:Cert) {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} :
    r.Rewrites l s ↔ ∃ p q:List (Symbol T N),l=p++[Symbol.nonterminal r.input]++q ∧ s=p++r.output++q := by
  constructor
  · exact existsPartsPA c
  · rintro ⟨a,b,rfl,rfl⟩
    exact fromParts r a b

theorem memAppendRight {α:Type u} (a b:List α) {x:α} (h:x∈b) : x∈a++b := by
  induction a with
  | nil=>exact h
  | cons y a ih=>exact List.Mem.tail y ih

theorem inputMemPA (c:Cert) {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} (h:r.Rewrites l s) : Symbol.nonterminal r.input∈l := by
  obtain ⟨a,b,rfl,_⟩:=existsPartsPA c h
  rw [appendAssoc]
  exact memAppendRight a _ (List.Mem.head b)

theorem appendLeftPA (c:Cert) {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} (h:r.Rewrites l s) (p:List (Symbol T N)) :
    r.Rewrites (p++l) (p++s) := by
  obtain ⟨a,b,rfl,rfl⟩:=existsPartsPA c h
  rw [←appendAssoc p (a++[Symbol.nonterminal r.input]) b,←appendAssoc p a [Symbol.nonterminal r.input],←appendAssoc p (a++r.output) b,←appendAssoc p a r.output]
  exact fromParts r (p++a) b

theorem appendRightPA (c:Cert) {T:Type u} {N:Type v} {r:ContextFreeRule T N}
    {l s:List (Symbol T N)} (h:r.Rewrites l s) (p:List (Symbol T N)) :
    r.Rewrites (l++p) (s++p) := by
  obtain ⟨a,b,rfl,rfl⟩:=existsPartsPA c h
  rw [appendAssoc (a++[Symbol.nonterminal r.input]) b p,appendAssoc (a++r.output) b p]
  exact fromParts r a (b++p)
end Peanlib.CFGRewrite
