namespace Peanlib.TupleSkip
universe u v
def initCodeCF (c:Cert) {n:Nat} {A:Fin (n+1)→Sort u} (q:∀ i,A i) : ∀ i:Fin n,A (castSuccCF c i) :=
  fun i=>q (castSuccCF c i)
theorem initDefPA (c:Cert) {n:Nat} {A:Fin (n+1)→Sort u} {q:∀ i,A i} :
    initCodeCF c (fun k=>q k)=(fun k:Fin n=>q k.castSucc) :=
  Eq.refl (initCodeCF c q)
theorem compTailPA (c:Cert) {n:Nat} {A:Sort u} {B:Sort v} (g:A→B) (q:Fin (n+1)→A) :
    g ∘ tailCF c q=tailCF c (g ∘ q) :=
  Eq.refl (fun i=>g (q (succCF c i)))
theorem compInitPA (c:Cert) {n:Nat} {A:Sort u} {B:Sort v} (g:A→B) (q:Fin (n+1)→A) :
    g ∘ initCodeCF c q=initCodeCF c (g ∘ q) :=
  Eq.refl (fun i=>g (q (castSuccCF c i)))
theorem tailInitPA (c:Cert) {n:Nat} {A:Sort u} (q:Fin (n+2)→A) :
    tailCF c (initCodeCF c q)=initCodeCF c (tailCF c q) :=
  Eq.refl (fun i=>q (castSuccCF c (succCF c i)))
end Peanlib.TupleSkip
