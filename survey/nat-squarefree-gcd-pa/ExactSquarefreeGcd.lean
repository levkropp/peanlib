import ExactSquarefreeDecomp
import SquarefreeGcdArithmetic
namespace RootExtract.SquareDecomp
open RootExtract.Compare RootExtract.ScopeListSum
theorem squarefreeCoprimeGcdExact : ∀ {m n:Nat}, cleanSquarefree m → n≠0 → Nat.gcd (m/Nat.gcd m n) n=1 := by
  intro m n hm hn
  let g:=Nat.gcd m n
  let q:=m/g
  have hg:=gcdGreatest m n
  have hsf : ∀ d:Nat,(∃ k:Nat,(d*d)*k=m)→d=1 := fun d ⟨k,e⟩=>(factorUnitOne d).mp (hm d ⟨k,e.symm⟩)
  have graph : (∃ k:Nat,g*k=m) ∧ (∃ k:Nat,g*k=n) ∧
      ∀ d:Nat,(∃ k:Nat,d*k=m)→(∃ k:Nat,d*k=n)→∃ k:Nat,d*k=g := by
    obtain ⟨s,hs⟩:=hg.1
    obtain ⟨t,ht⟩:=hg.2.1
    refine ⟨⟨s,hs.symm⟩,⟨t,ht.symm⟩,?_⟩
    intro d da db
    obtain ⟨x,hx⟩:=da
    obtain ⟨y,hy⟩:=db
    obtain ⟨z,hz⟩:=hg.2.2 d ⟨x,hx.symm⟩ ⟨y,hy.symm⟩
    exact ⟨z,hz.symm⟩
  have H := SquarefreeGcdReplay.arithmetic m n g q hsf graph (mulQuot hg.1)
  have largest := gcdGreatest q n
  obtain ⟨u,hu⟩:=largest.1
  obtain ⟨v,hv⟩:=largest.2.1
  exact H (Nat.gcd q n) ⟨u,hu.symm⟩ ⟨v,hv.symm⟩
end RootExtract.SquareDecomp
#print axioms RootExtract.SquareDecomp.squarefreeCoprimeGcdExact
