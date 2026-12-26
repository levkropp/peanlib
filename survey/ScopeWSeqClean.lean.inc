namespace Peanlib.WSeqClean
open Stream' Stream'.WSeq Peanlib.ComputationBindCore
universe u v
def seqEmit {α:Type u} {β:Type v} (f:β→Option (α×β)) (o:Option β) := (Seq.Corec.f f o).1
def seqAdvance {α:Type u} {β:Type v} (f:β→Option (α×β)) (o:Option β) := (Seq.Corec.f f o).2
theorem seqNextStableCF {α:Type u} {β:Type v} (f:β→Option (α×β)) (o:Option β)
    (h:seqEmit f o=none) : seqEmit f (seqAdvance f o)=none := by
  cases o with
  | none=>rfl
  | some b=>
    cases e:f b with
    | none=>
      have he:seqAdvance f (some b)=none:=by simp only [seqAdvance,Seq.Corec.f,e,-eq_self] <;> rfl
      rw [he];rfl
    | some p=>
      obtain ⟨a,b'⟩:=p
      have he:some a=none:=by simpa only [seqEmit,Seq.Corec.f,e] using h
      nomatch he
def seqCorecCF {α:Type u} {β:Type v} (f:β→Option (α×β)) (b:β) : Seq α :=
  ⟨Stream'.corec' (Seq.Corec.f f) (some b),fun {n} h=>seqNextStableCF f (Stream'.iterate (seqAdvance f) (some b) n) h⟩
def destructStep {α:Type u} (s:WSeq α) : Option (α×WSeq α)⊕WSeq α :=
  match Seq.destruct s with
  | none=>Sum.inl none
  | some (none,s')=>Sum.inr s'
  | some (some a,s')=>Sum.inl (some (a,s'))
def destructCF {α:Type u} (s:WSeq α) : Computation (Option (α×WSeq α)) :=
  Peanlib.ComputationBindCore.corecCF destructStep s
def headCF {α:Type u} (s:WSeq α) : Computation (Option α) := Computation.map (fun o=>Option.map Prod.fst o) (destructCF s)
def flattenStep {α:Type u} (c:Computation (WSeq α)) : Option (Option α×Computation (WSeq α)) :=
  match Computation.destruct c with
  | Sum.inl s=>Seq.omap Computation.pure (Seq.destruct s)
  | Sum.inr c'=>some (none,c')
def flattenCF {α:Type u} (c:Computation (WSeq α)) : WSeq α := seqCorecCF flattenStep c
def tailCF {α:Type u} (s:WSeq α) : WSeq α :=
  flattenCF (Computation.map (fun o=>Option.recOn o WSeq.nil Prod.snd) (destructCF s))
def dropCF {α:Type u} (s:WSeq α) : Nat→WSeq α
  | 0=>s
  | n+1=>tailCF (dropCF s n)
def getCF {α:Type u} (s:WSeq α) (n:Nat) : Computation (Option α) := headCF (dropCF s n)
end Peanlib.WSeqClean
