namespace Peanlib.ComputationBindCore
open Computation Peanlib.ComputationLength
universe u v
def emit {α:Type u} {β:Type v} (f:β→α⊕β) (o:α⊕β) := (Computation.Corec.f f o).1
def advance {α:Type u} {β:Type v} (f:β→α⊕β) (o:α⊕β) := (Computation.Corec.f f o).2
def trace {α:Type u} {β:Type v} (f:β→α⊕β) (o:α⊕β) (n:Nat) := emit f (Stream'.iterate (advance f) o n)
theorem iterShiftCF {α:Type u} (g:α→α) (x:α) (n:Nat) : Stream'.iterate g x (n+1)=Stream'.iterate g (g x) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg g ih
theorem traceShiftCF {α:Type u} {β:Type v} (f:β→α⊕β) (o:α⊕β) (n:Nat) :
    trace f o (n+1)=trace f (advance f o) n := congrArg (emit f) (iterShiftCF (advance f) o n)
theorem nextStableCF {α:Type u} {β:Type v} (f:β→α⊕β) (o:α⊕β) {a:α} (h:emit f o=some a) : emit f (advance f o)=some a := by
  cases o with
  | inl x=>exact h
  | inr b=>
    cases e:f b with
    | inl x=>
      have hx:some x=some a:=by simpa only [emit,Computation.Corec.f,e] using h
      have he:advance f (Sum.inr b)=Sum.inl x:=e
      rw [he]
      exact hx
    | inr t=>
      have hx:none=some a:=by simpa only [emit,Computation.Corec.f,e] using h
      nomatch hx
theorem traceStableCF {α:Type u} {β:Type v} (f:β→α⊕β) (o:α⊕β) (n:Nat) {a:α}
    (h:trace f o n=some a) : trace f o (n+1)=some a :=
  nextStableCF f (Stream'.iterate (advance f) o n) h
def corecCF {α:Type u} {β:Type v} (f:β→α⊕β) (b:β) : Computation α :=
  ⟨Stream'.corec' (Computation.Corec.f f) (Sum.inr b),fun n _a h=>traceStableCF f (Sum.inr b) n h⟩
def bindCF {α:Type u} {β:Type v} (s:Computation α) (f:α→Computation β) : Computation β :=
  corecCF (Computation.Bind.f f) (Sum.inl s)
theorem traceInlCF {α:Type u} {β:Type v} (f:β→α⊕β) (a:α) (n:Nat) : trace f (Sum.inl a) n=some a := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact (traceShiftCF f _ n).trans ih
theorem traceEqualCF {α:Type u} {β:Type v} (f:β→α⊕β) (x y:α⊕β) (h:Computation.Corec.f f x=Computation.Corec.f f y) (n:Nat) :
    trace f x n=trace f y n := by
  cases n with
  | zero=>exact congrArg Prod.fst h
  | succ n=>rw [traceShiftCF,traceShiftCF,show advance f x=advance f y from congrArg Prod.snd h]
theorem rightReadCF {α:Type u} {β:Type v} (f:α→Computation β) (s:Computation β) (n:Nat) :
    trace (Computation.Bind.f f) (Sum.inr (Sum.inr s)) n=s.val n := by
  induction n generalizing s with
  | zero=>
    change emit (Computation.Bind.f f) (Sum.inr (Sum.inr s))=s.val 0
    cases e:s.val 0 <;> simp only [emit,Computation.Corec.f,Computation.Bind.f,Computation.destruct,Computation.Bind.g,e,-eq_self] <;> rfl
  | succ n ih=>
    rw [traceShiftCF]
    cases e:s.val 0 with
    | none=>
      have he:advance (Computation.Bind.f f) (Sum.inr (Sum.inr s))=Sum.inr (Sum.inr s.tail) := by
        simp only [advance,Computation.Corec.f,Computation.Bind.f,Computation.destruct,Computation.Bind.g,e,-eq_self] <;> rfl
      rw [he,ih]
      rfl
    | some a=>
      have he:advance (Computation.Bind.f f) (Sum.inr (Sum.inr s))=Sum.inl a := by
        simp only [advance,Computation.Corec.f,Computation.Bind.f,Computation.destruct,Computation.Bind.g,e,-eq_self] <;> rfl
      rw [he,traceInlCF]
      exact (stableCF s (Nat.zero_le _) e).symm
theorem bindHeadNoneCF {α:Type u} {β:Type v} (f:α→Computation β) (s:Computation α) (h:s.val 0=none) :
    (bindCF s f).val 0=none := by
  change emit (Computation.Bind.f f) (Sum.inr (Sum.inl s))=none
  simp only [emit,Computation.Corec.f,Computation.Bind.f,Computation.destruct,h,-eq_self] <;> rfl
theorem bindStepNoneCF {α:Type u} {β:Type v} (f:α→Computation β) (s:Computation α) (h:s.val 0=none) (n:Nat) :
    (bindCF s f).val (n+1)=(bindCF s.tail f).val n := by
  change trace (Computation.Bind.f f) (Sum.inr (Sum.inl s)) (n+1)=trace (Computation.Bind.f f) (Sum.inr (Sum.inl s.tail)) n
  rw [traceShiftCF]
  have he:advance (Computation.Bind.f f) (Sum.inr (Sum.inl s))=Sum.inr (Sum.inl s.tail) := by
    simp only [advance,Computation.Corec.f,Computation.Bind.f,Computation.destruct,h,-eq_self] <;> rfl
  rw [he]
theorem bindSomeCF {α:Type u} {β:Type v} (f:α→Computation β) (s:Computation α) {a:α} (h:s.val 0=some a) (n:Nat) :
    (bindCF s f).val n=(f a).val n := by
  change trace (Computation.Bind.f f) (Sum.inr (Sum.inl s)) n=(f a).val n
  refine (traceEqualCF (Computation.Bind.f f) _ (Sum.inr (Sum.inr (f a))) ?_ n).trans (rightReadCF f (f a) n)
  simp only [Computation.Corec.f,Computation.Bind.f,Computation.destruct,Computation.Bind.g,h,-eq_self] <;> rfl
end Peanlib.ComputationBindCore
